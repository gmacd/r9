#![allow(clippy::too_long_first_doc_paragraph)]

use crate::mem::PhysRange;
use core::ffi::CStr;

#[derive(Debug)]
pub enum ParseError {
    InvalidHeader,
    InvalidMagic,
    BufferSizeMismatch,
    InvalidToken,
}

type Result<T> = core::result::Result<T, ParseError>;

/// Extract u32 from bytes
fn bytes_to_u32(bytes: &[u8]) -> Option<u32> {
    bytes_to_u32_offset(bytes, 0)
}

/// Extract u32 from bytes + offset
fn bytes_to_u32_offset(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_be_bytes(*bytes.get(offset..)?.first_chunk()?))
}

/// Extract u64 from bytes
fn bytes_to_u64(bytes: &[u8]) -> Option<u64> {
    Some(u64::from_be_bytes(*bytes.first_chunk()?))
}

/// Extract u32 from bytes, converted to u64
fn bytes_to_u32_as_u64(bytes: &[u8]) -> Option<u64> {
    bytes_to_u32(bytes).map(u64::from)
}

fn align4(n: usize) -> usize {
    n + (0usize.wrapping_sub(n) & 3)
}

/// DeviceTree is the class entrypoint to the Devicetree operations.
/// This code focuses only on parsing a Flattened Devicetree without using the heap.
/// The Devicetree specification can be found here:
/// https://www.devicetree.org/specifications/
#[derive(Debug)]
pub struct DeviceTree<'a> {
    data: &'a [u8],    // Reference to the underlying data in memory
    header: FdtHeader, // Parsed structure of the header
}

impl<'a> DeviceTree<'a> {
    /// Create new DeviceTree based on memory pointed to by data.
    /// Result is error if the header can't be parsed correctly.
    pub fn new(data: &'a [u8]) -> Result<Self> {
        FdtHeader::new(data, false).map(|header| Self { data, header })
    }

    pub fn size(&self) -> usize {
        self.header.totalsize as usize
    }

    /// Given a pointer to the dtb as a usize, return a DeviceTree struct.
    ///
    /// # Safety
    /// The caller must ensure that `ptr` is a valid virtual address, pointing to a mapped, readable, unchanging DTB.
    pub unsafe fn from_usize(ptr: usize) -> Result<Self> {
        let u8ptr = ptr as *const u8;

        // Extract the real length from the header
        let dtb_header_buf = unsafe { core::slice::from_raw_parts(u8ptr, size_of::<FdtHeader>()) };
        let len = FdtHeader::new(dtb_header_buf, true)?.totalsize as usize;

        Self::new(unsafe { core::slice::from_raw_parts(u8ptr, len) })
    }

    /// Return slice containing `structs` area in FDT
    fn structs(&self) -> &[u8] {
        let start = self.header.off_dt_struct as usize;
        let size: usize = self.header.size_dt_struct as usize;
        &self.data[start..(start + size)]
    }

    /// Return slice containing `strings` area in FDT (all null terminated)
    fn strings(&self) -> &'a [u8] {
        let start = self.header.off_dt_strings as usize;
        let size: usize = self.header.size_dt_strings as usize;
        &self.data[start..(start + size)]
    }

    pub fn root(&self) -> Option<Node> {
        self.node_from_index(0, 0)
    }

    pub fn children<'b>(&'b self, parent: &'b Node) -> impl Iterator<Item = Node> + 'b {
        // Start searching linearly after node.start (which points to the start of the parent)
        let mut i = parent.next_token_start;
        let child_depth = parent.depth + 1;

        core::iter::from_fn(move || {
            let child = self.node_from_index(i, child_depth)?;
            if parent.encloses(&child) {
                i = child.start + child.total_len;
                Some(child)
            } else {
                None
            }
        })
    }

    /// Find the parent of child.
    pub fn parent(&self, child: &Node) -> Option<Node> {
        // Search from the root of the tree down using the depth and the bounds of the nodes
        // to find the parent.
        fn find_parent(dt: &DeviceTree, node: Node, child: &Node) -> Option<Node> {
            if !node.encloses(child) || node.depth >= child.depth {
                return None;
            }
            // At this point, we enclose the child, and we're higher up
            if node.depth + 1 < child.depth {
                // Descend into children
                for c in dt.children(&node) {
                    if let Some(found_parent) = find_parent(dt, c, child) {
                        return Some(found_parent);
                    }
                }
            }
            // Must be the parent
            Some(node)
        }

        let root = self.root();
        root.and_then(|n| find_parent(self, n, child))
    }

    pub fn node_name(&self, node: &Node) -> Option<&str> {
        Self::inline_str(self.structs(), node.name_start)
    }

    pub fn property(&self, node: &Node, prop_name: &str) -> Option<Property> {
        self.properties(node).find(|p| self.property_name(p) == Some(prop_name))
    }

    pub fn property_name(&self, prop: &Property) -> Option<&str> {
        Self::inline_str(self.strings(), prop.name_start)
    }

    pub fn property_value_bytes(&self, prop: &Property) -> Option<&[u8]> {
        let value_end = prop.value_start + prop.value_len;
        self.structs().get(prop.value_start..value_end)
    }

    pub fn property_value_as_u32(&self, prop: &Property) -> Option<u32> {
        let value_end = prop.value_start + prop.value_len;
        self.structs().get(prop.value_start..value_end).and_then(bytes_to_u32)
    }

    pub fn property_value_as_u32_iter(&self, prop: &Property) -> impl Iterator<Item = u32> + '_ {
        let mut value_i = prop.value_start;
        let value_end = prop.value_start + prop.value_len;
        core::iter::from_fn(move || {
            if value_i >= value_end {
                return None;
            }
            let (start, end) = (value_i, value_i + 4);
            value_i = end;
            self.structs().get(start..end).and_then(bytes_to_u32)
        })
    }

    /// Return the node's #address-cells and #size-cells values as a tuple
    fn node_address_size_cells(&self, node: Option<Node>) -> (usize, usize) {
        let address_cells = node
            .and_then(|n| self.property(&n, "#address-cells"))
            .and_then(|p| self.property_value_as_u32(&p))
            .unwrap_or(2) as usize;
        let size_cells = node
            .and_then(|n| self.property(&n, "#size-cells"))
            .and_then(|p| self.property_value_as_u32(&p))
            .unwrap_or(1) as usize;
        (address_cells, size_cells)
    }

    fn consume_cells(&self, value_i: usize, num_cells: usize) -> Option<u64> {
        let bytes_fn = if num_cells == 1 { bytes_to_u32_as_u64 } else { bytes_to_u64 };
        let start = value_i;
        let end = value_i + (num_cells * 4);
        self.structs().get(start..end).and_then(bytes_fn)
    }

    /// Read a bus address of `num_cells` cells.  Three cells are a PCI
    /// address: a cell of flags, whose bits 25:24 are the address space, then
    /// a two-cell address.
    fn consume_address(&self, value_i: usize, num_cells: usize) -> Option<(BusSpace, u64)> {
        if num_cells < PCI_ADDRESS_CELLS {
            return Some((BusSpace(0), self.consume_cells(value_i, num_cells)?));
        }
        let flags = self.structs().get(value_i..).and_then(bytes_to_u32)?;
        let addr = self.consume_cells(value_i + 4, 2)?;
        Some((BusSpace((flags >> 24) & 3), addr))
    }

    /// Return the reg values as u64, for addresses of up to 3 cells and
    /// lengths of up to 2.  The flags cell of a 3-cell address is dropped.
    pub fn property_reg_iter(&self, node: Node) -> impl Iterator<Item = RegBlock> + '_ {
        self.bus_reg_iter(node).map(|(_, reg)| reg)
    }

    /// The reg values, each with the space of the parent bus it is in.
    fn bus_reg_iter(&self, node: Node) -> impl Iterator<Item = (BusSpace, RegBlock)> + '_ {
        // Get the address-cells and size-cells from the parent
        let parent = self.parent(&node);
        let (address_cells, size_cells) = self.node_address_size_cells(parent);

        // If reg doesn't exist, start and len will be zero and None will be returned from the iter
        let prop = self.property(&node, "reg");
        let (value_start, value_len) = prop.map_or((0, 0), |p| (p.value_start, p.value_len));
        let mut value_i = value_start;
        let value_end = value_start + value_len;

        core::iter::from_fn(move || {
            // size_cells may be 0 for reg (implies no len)
            if address_cells == 0 || address_cells > PCI_ADDRESS_CELLS || size_cells > 2 {
                return None;
            }

            let address_size = address_cells * 4;
            let len_size = size_cells * 4;

            // End if not enough bytes to parse address and len
            let remaining = value_end - value_i;
            if (address_size + len_size) > remaining {
                return None;
            }

            let (space, addr) = self.consume_address(value_i, address_cells)?;
            value_i += address_size;

            let len = if size_cells > 0 { self.consume_cells(value_i, size_cells) } else { None };
            value_i += len_size;

            Some((space, RegBlock { addr, len }))
        })
    }

    /// Return the ranges values as u64, for addresses of up to 3 cells and
    /// lengths of up to 2.  The flags cell of a 3-cell address is dropped.
    pub fn property_range_iter(&self, node: Node) -> impl Iterator<Item = Range> + '_ {
        self.bus_range_iter(node, "ranges").map(|bus_range| bus_range.range)
    }

    /// The values of the property `name`, which is `ranges` or has its format,
    /// as `dma-ranges` does, each with the spaces it maps between.  An empty or
    /// missing property gives the identity.
    pub fn bus_range_iter<'b>(
        &'b self,
        node: Node,
        name: &str,
    ) -> impl Iterator<Item = BusRange> + use<'a, 'b> {
        // Get the address-cells and size-cells from the parent
        let parent = self.parent(&node);
        let (parent_address_cells, _) = self.node_address_size_cells(parent);
        let (address_cells, size_cells) = self.node_address_size_cells(Some(node));

        // If ranges doesn't exist, start and len will be zero and None will be returned from the iter
        let prop = self.property(&node, name);
        let (value_start, value_len) = prop.map_or((0, 0), |p| (p.value_start, p.value_len));
        let mut value_i = value_start;
        let value_end = value_start + value_len;

        // If the length is zero, handle the identity range as a special case
        let is_identity = value_i == value_end;
        let mut identity_returned = false;

        core::iter::from_fn(move || {
            if is_identity {
                if !identity_returned {
                    identity_returned = true;
                    return Some(BusRange { spaces: None, range: Range::Identity });
                }
                return None;
            }

            // size_cells must not be 0 for ranges
            if address_cells == 0 || address_cells > PCI_ADDRESS_CELLS {
                return None;
            }
            if size_cells == 0 || size_cells > 2 {
                return None;
            }
            if parent_address_cells == 0 || parent_address_cells > PCI_ADDRESS_CELLS {
                return None;
            }

            let address_size = address_cells * 4;
            let parent_address_size = parent_address_cells * 4;
            let len_size = size_cells * 4;

            // End if not enough bytes to parse 2x address and len
            let remaining = value_end - value_i;
            if (address_size + parent_address_size + len_size) > remaining {
                return None;
            }

            let (child_space, child_bus_addr) = self.consume_address(value_i, address_cells)?;
            value_i += address_size;

            let (parent_space, parent_bus_addr) =
                self.consume_address(value_i, parent_address_cells)?;
            value_i += parent_address_size;

            let len = self.consume_cells(value_i, size_cells)?;
            value_i += len_size;

            Some(BusRange {
                spaces: Some((child_space, parent_space)),
                range: Range::Translated(RangeMapping { child_bus_addr, parent_bus_addr, len }),
            })
        })
    }

    /// Get the reg values, translated by ranges of the parent
    pub fn property_translated_reg_iter(
        &self,
        node: Node,
    ) -> impl Iterator<Item = TranslatedReg> + '_ {
        let mut reg_iter = self.bus_reg_iter(node);
        let mut curr_reg = reg_iter.next();

        // Work on each reg element in turn
        core::iter::from_fn(move || {
            if let Some((mut space, reg)) = curr_reg {
                curr_reg = reg_iter.next();

                // Walk from child to parents, translating by ranges at each step
                let mut translated_reg = reg;
                let mut curr_parent = self.parent(&node);
                while curr_parent.is_some() {
                    if let Some(parent) = curr_parent {
                        if parent.is_root() {
                            return Some(TranslatedReg::Translated(translated_reg));
                        }

                        // Find a range containing the regblock
                        let mut translated = false;
                        for bus_range in self.bus_range_iter(parent, "ranges") {
                            if let Some((new_space, new_reg)) =
                                bus_range.translate(space, translated_reg)
                            {
                                space = new_space;
                                translated_reg = new_reg;
                                translated = true;
                                break;
                            }
                        }

                        if !translated {
                            return Some(TranslatedReg::Unreachable);
                        }

                        curr_parent = self.parent(&parent);
                    }
                }
            }
            None
        })
    }

    fn property_value_contains(&self, prop: &Property, bytes_to_find: &str) -> bool {
        if let Some(bytes) = self.property_value_bytes(prop) {
            return bytes.split(|b| *b == b'\0').any(|bs| bs == bytes_to_find.as_bytes());
        }
        false
    }

    /// Return the node specified by the path, or None
    pub fn find_by_path(&self, path: &str) -> Option<Node> {
        fn find_subpath<'a, I>(
            dt: &DeviceTree,
            path_iter: &mut I,
            node: &Node,
            curr_path_element: Option<&str>,
        ) -> Option<Node>
        where
            I: Iterator<Item = &'a str>,
        {
            // Found the end of the path, so return the node
            let node_name = dt.node_name(node);
            if curr_path_element == node_name {
                let next_path_element = path_iter.next();
                if next_path_element.is_none() {
                    return Some(*node);
                }
                // Matching element on path, so recurse into children
                for child in dt.children(node) {
                    let found_node = find_subpath(dt, path_iter, &child, next_path_element);
                    if found_node.is_some() {
                        return found_node;
                    }
                }
            }

            None
        }

        // Prime the recursion with the first element of the path
        let mut path_iter = path.split_terminator('/');
        let next_path_element = path_iter.next();

        self.root().and_then(|node| find_subpath(self, &mut path_iter, &node, next_path_element))
    }

    /// Return the node the alias names: the `/aliases` node holds one
    /// property per alias, its value a path to the node, which is then
    /// found by path.
    pub fn alias_node(&self, alias: &str) -> Option<Node> {
        let aliases = self.find_by_path("/aliases")?;
        let prop = self.property(&aliases, alias)?;
        let bytes = self.property_value_bytes(&prop)?;
        let path = CStr::from_bytes_until_nul(bytes).ok()?.to_str().ok()?;
        self.find_by_path(path)
    }

    /// Return the first node matching the compatible string 'comp'
    pub fn find_compatible(&'a self, comp: &'a str) -> impl Iterator<Item = Node> + 'a {
        // Iterate over all nodes.  For each node, iterate over all properties until we find a 'compatible'
        // property.  The 'compatible' property contains a list of null terminated strings.  If we find a matching
        // string, then return the node, otherwise return None.
        self.nodes().filter(|n| self.node_is_compatible(n, comp))
    }

    /// Whether the node's `compatible` property lists the string `comp`.
    pub fn node_is_compatible(&self, node: &Node, comp: &str) -> bool {
        self.property(node, "compatible")
            .is_some_and(|prop| self.property_value_contains(&prop, comp))
    }

    /// Return the node whose `phandle` property is `phandle`.
    pub fn node_by_phandle(&self, phandle: u32) -> Option<Node> {
        self.nodes().find(|n| {
            self.property(n, "phandle").and_then(|p| self.property_value_as_u32(&p))
                == Some(phandle)
        })
    }

    /// Return the interrupt controller the node's `interrupts` belong to:
    /// the one the nearest `interrupt-parent` names, from the node upwards,
    /// or the nearest ancestor that takes interrupts itself if that comes
    /// first.
    pub fn interrupt_controller(&self, node: &Node) -> Option<Node> {
        let mut node = *node;
        loop {
            if let Some(prop) = self.property(&node, "interrupt-parent") {
                return self.node_by_phandle(self.property_value_as_u32(&prop)?);
            }
            node = self.parent(&node)?;
            if self.property(&node, "#interrupt-cells").is_some() {
                return Some(node);
            }
        }
    }

    /// Return the physical range of the `reg` property entry at `index` of the
    /// first node matching the compatible string 'compatible'.
    pub fn find_compatible_reg(&'a self, compatible: &'a str, index: usize) -> Option<PhysRange> {
        let node = self.find_compatible(compatible).next()?;
        self.node_reg(node, index)
    }

    /// Return the physical range of the `reg` property entry at `index` of
    /// `node`, translated by the ranges of its parents.
    pub fn node_reg(&self, node: Node, index: usize) -> Option<PhysRange> {
        let reg = self.property_translated_reg_iter(node).nth(index)?.regblock()?;
        Some(PhysRange::from(&reg))
    }

    /// Return the physical ranges in the device tree header's reservation
    /// block, the `/memreserve/` entries.  The block is a sequence of
    /// 16-byte entries, an address and a size, terminated by an entry with
    /// both fields zero.
    pub fn memreserve_ranges(&self) -> impl Iterator<Item = PhysRange> + '_ {
        let mut offset = self.header.off_mem_rsvmap as usize;
        let block_end = self.header.off_dt_struct as usize;
        core::iter::from_fn(move || {
            let end = offset.checked_add(16)?;
            if end > block_end {
                return None;
            }
            let entry = self.data.get(offset..end)?;
            let addr = u64::from_be_bytes(entry[0..8].try_into().ok()?);
            let size = u64::from_be_bytes(entry[8..16].try_into().ok()?);
            if addr == 0 && size == 0 {
                return None;
            }
            offset = end;
            Some(PhysRange::with_len(addr, size as usize))
        })
    }

    /// Return the physical ranges of the `reg` property of every enabled
    /// child of `/reserved-memory`, translated by the ranges of their
    /// parents.  Children without a `reg` are skipped, as are ranges of
    /// size zero.
    pub fn reserved_memory_ranges(&self) -> impl Iterator<Item = PhysRange> + '_ {
        let reserved = self.find_by_path("/reserved-memory");
        self.nodes()
            .filter(move |node| {
                reserved.is_some_and(|r| {
                    self.parent(node).is_some_and(|p| p == r)
                        && self.node_is_enabled(node)
                        && self.property(node, "reg").is_some()
                })
            })
            .flat_map(|node| {
                self.property_translated_reg_iter(node)
                    .flat_map(|reg| reg.regblock())
                    .map(|reg| PhysRange::from(&reg))
                    .filter(|range| range.size() != 0)
            })
    }

    /// Return the `/chosen` node's `stdout-path`, with any `:options` suffix,
    /// such as `:115200n8`, dropped.  The value is a path or an alias.
    pub fn stdout_path(&self) -> Option<&str> {
        let chosen = self.find_by_path("/chosen")?;
        let prop = self.property(&chosen, "stdout-path")?;
        let bytes = self.property_value_bytes(&prop)?;
        let path = CStr::from_bytes_until_nul(bytes).ok()?.to_str().ok()?;
        Some(path.split_once(':').map_or(path, |(path, _options)| path))
    }

    /// Return the node `/chosen`'s `stdout-path` names.
    pub fn stdout_node(&self) -> Option<Node> {
        self.path_or_alias_node(self.stdout_path()?)
    }

    /// Return the node `name` names: a path if it starts with '/', otherwise
    /// an alias resolved through `/aliases`.
    pub fn path_or_alias_node(&self, name: &str) -> Option<Node> {
        if name.starts_with('/') { self.find_by_path(name) } else { self.alias_node(name) }
    }

    /// Return the `/chosen` node's `bootargs`, the kernel's command line.
    pub fn bootargs(&self) -> Option<&str> {
        let chosen = self.find_by_path("/chosen")?;
        let prop = self.property(&chosen, "bootargs")?;
        let bytes = self.property_value_bytes(&prop)?;
        CStr::from_bytes_until_nul(bytes).ok()?.to_str().ok()
    }

    /// Return the value of each `key=value` argument in `bootargs`, in order,
    /// with any `,options` suffix, such as `,115200`, dropped.
    pub fn boot_args<'b>(&'b self, key: &'b str) -> impl Iterator<Item = &'b str> + 'b {
        self.bootargs()
            .unwrap_or("")
            .split_ascii_whitespace()
            .filter_map(|arg| arg.split_once('='))
            .filter(move |(name, _)| *name == key)
            .map(|(_, value)| value.split_once(',').map_or(value, |(value, _options)| value))
    }

    /// Return iterator of nodes matching the device_type string 'device_type'
    pub fn find_device_type(&'a self, device_type: &'a str) -> impl Iterator<Item = Node> + 'a {
        self.nodes().filter(|n| {
            if let Some(prop) = self.property(n, "device_type") {
                return self.property_value_contains(&prop, device_type);
            }
            false
        })
    }

    /// Whether the node is enabled: true when it has no `status` property,
    /// or when its `status` is `okay` or `ok`.  Any other `status`, and a
    /// `status` that can't be read, means the node is disabled.
    pub fn node_is_enabled(&self, node: &Node) -> bool {
        match self.property(node, "status") {
            None => true,
            Some(prop) => self
                .property_value_bytes(&prop)
                .is_some_and(|bytes| matches!(bytes, b"okay\0" | b"ok\0")),
        }
    }

    fn inline_str(bytes: &[u8], start: usize) -> Option<&str> {
        let cstr = CStr::from_bytes_until_nul(bytes.get(start..)?).ok()?;
        cstr.to_str().ok()
    }

    fn node_from_index(&self, start: usize, node_depth: usize) -> Option<Node> {
        // Iterate through data, finding the start index of the beginning of the
        // FDT_BEGIN_NODE token, and the index of the end of the FDT_END_NODE token.
        let structs = self.structs();
        let mut i = start;
        let mut begin_node_ctx: Option<FdtBeginNodeContext> = None;
        let mut next_token_start = 0;
        let mut depth = node_depth;

        while i < structs.len() {
            let token = Self::parse_token(structs, i);

            match token {
                Some(FdtToken::BeginNode(ctx)) => {
                    if depth == node_depth {
                        // Found the actual start of the next node
                        begin_node_ctx.replace(ctx);
                        next_token_start = i + ctx.total_len;
                    }
                    depth += 1;
                    i += ctx.total_len;
                }
                Some(FdtToken::EndNode(ctx)) => {
                    depth -= 1;
                    if depth == node_depth {
                        return begin_node_ctx.map(|begin_ctx| Node {
                            start: begin_ctx.start,
                            name_start: begin_ctx.name_start,
                            next_token_start,
                            total_len: (ctx.start + ctx.total_len) - begin_ctx.start,
                            depth: node_depth,
                        });
                    }
                    i += ctx.total_len;
                }
                Some(FdtToken::Prop(ctx)) => {
                    i += ctx.total_len;
                }
                Some(FdtToken::Nop(ctx) | FdtToken::End(ctx)) => {
                    i += ctx.total_len;
                }
                None => return None, // Shouldn't get here normally, so just None
            }
        }
        // Node returned at FDT_END_NODE
        None
    }

    /// Linearly iterate over the nodes in the order they occur in the flattened device tree
    pub fn nodes(&self) -> impl Iterator<Item = Node> + '_ {
        let structs = self.structs();
        let mut i = 0;
        let mut depth = 0;

        // On each iteration, i should be at or before the next node token we expect.
        // This is achieved by setting it to next_token_start when the end node token is found.
        // next_token_start is set when the first begin node token of the iteration is found, and
        // points to the next token after that begin node token.

        core::iter::from_fn(move || {
            let mut node_depth = 0;
            let mut next_token_start = 0;
            let mut begin_node_ctx: Option<FdtBeginNodeContext> = None;

            while i < structs.len() {
                let token = Self::parse_token(structs, i)?;
                match token {
                    FdtToken::BeginNode(ctx) => {
                        if begin_node_ctx.is_none() {
                            begin_node_ctx.replace(ctx);
                            node_depth = depth;
                            next_token_start = i + ctx.total_len;
                        }
                        depth += 1;
                        i += ctx.total_len;
                    }

                    FdtToken::EndNode(ctx) => {
                        if begin_node_ctx.is_some() && (depth - 1) == node_depth {
                            // Reset i for the next node iteration
                            i = next_token_start;
                            let new_node = begin_node_ctx.take().map(|begin_ctx| Node {
                                start: begin_ctx.start,
                                name_start: begin_ctx.name_start,
                                next_token_start,
                                total_len: (ctx.start + ctx.total_len) - begin_ctx.start,
                                depth: node_depth,
                            });
                            return new_node;
                        }

                        depth -= 1;
                        i += ctx.total_len;
                    }
                    FdtToken::Prop(ctx) => {
                        i += ctx.total_len;
                    }
                    FdtToken::Nop(ctx) | FdtToken::End(ctx) => {
                        i += ctx.total_len;
                    }
                }
            }
            None
        })
    }

    /// Linearly iterate over the properties of a node in the order they occur in the flattened device tree
    fn properties(&self, node: &Node) -> impl Iterator<Item = Property> + '_ {
        let structs = self.structs();
        let end_i = node.start + node.total_len;
        let mut i = node.next_token_start;

        core::iter::from_fn(move || {
            while i < end_i {
                let token = Self::parse_token(structs, i);

                // Node properties come before any children
                match token {
                    Some(FdtToken::Prop(ctx)) => {
                        i += ctx.total_len;
                        return Some(Property {
                            start: ctx.start,
                            name_start: ctx.name_start,
                            value_start: ctx.value_start,
                            value_len: ctx.value_len,
                            total_len: ctx.total_len,
                        });
                    }
                    Some(FdtToken::Nop(ctx)) => {
                        i += ctx.total_len;
                    }
                    _ => return None,
                }
            }
            None
        })
    }

    fn parse_token(structs: &[u8], i: usize) -> Option<FdtToken> {
        let token = structs.get(i..).and_then(bytes_to_u32);

        match token {
            Some(0x1) => {
                // Null terminated string follow token
                let str_size = structs
                    .get((i + 4)..)
                    .and_then(|bs| bs.iter().position(|&b| b == 0))
                    .map(|sz| align4(sz + 1))
                    .unwrap_or(0);
                Some(FdtToken::BeginNode(FdtBeginNodeContext {
                    start: i,
                    name_start: i + 4,
                    total_len: 4 + str_size,
                }))
            }
            Some(0x2) => Some(FdtToken::EndNode(FdtTokenContext { start: i, total_len: 4 })),
            Some(0x3) => {
                let len = structs.get((i + 4)..).and_then(bytes_to_u32).unwrap_or(0);
                let nameoff = structs.get((i + 8)..).and_then(bytes_to_u32).unwrap_or(0);
                Some(FdtToken::Prop(FdtPropContext {
                    start: i,
                    name_start: nameoff as usize,
                    value_start: i + 12,
                    value_len: len as usize,
                    total_len: 12 + align4(len as usize),
                }))
            }
            Some(0x4) => Some(FdtToken::Nop(FdtTokenContext { start: i, total_len: 4 })),
            Some(0x9) => Some(FdtToken::End(FdtTokenContext { start: i, total_len: 4 })),
            _ => None,
        }
    }
}

/// Flattened Devicetree header structure, as documented in the spec
#[derive(Debug)]
#[allow(dead_code)]
struct FdtHeader {
    magic: u32,
    totalsize: u32,
    off_dt_struct: u32,
    off_dt_strings: u32,
    off_mem_rsvmap: u32,
    version: u32,
    last_comp_version: u32,
    boot_cpuid_phys: u32,
    size_dt_strings: u32,
    size_dt_struct: u32,
}

impl FdtHeader {
    /// Read FdtHeader from the stream, returning it in a Result if it passes validation,
    /// otherwise returns an error.
    /// Set ignore_size to true if you're only loading a portion of the buffer
    /// (e.g. in order to work out the size of the buffer before casting to a slice).
    fn new(data: &[u8], ignore_size: bool) -> Result<Self> {
        fn new_header(data: &[u8]) -> Option<FdtHeader> {
            Some(FdtHeader {
                magic: bytes_to_u32_offset(data, 0)?,
                totalsize: bytes_to_u32_offset(data, 4)?,
                off_dt_struct: bytes_to_u32_offset(data, 8)?,
                off_dt_strings: bytes_to_u32_offset(data, 12)?,
                off_mem_rsvmap: bytes_to_u32_offset(data, 16)?,
                version: bytes_to_u32_offset(data, 20)?,
                last_comp_version: bytes_to_u32_offset(data, 24)?,
                boot_cpuid_phys: bytes_to_u32_offset(data, 28)?,
                size_dt_strings: bytes_to_u32_offset(data, 32)?,
                size_dt_struct: bytes_to_u32_offset(data, 36)?,
            })
        }

        let header = new_header(data).ok_or(ParseError::InvalidHeader)?;

        (header.magic == 0xd00dfeed).ok_or(ParseError::InvalidMagic)?;
        (data.len() == header.totalsize as usize || ignore_size)
            .ok_or(ParseError::BufferSizeMismatch)?;

        // Validate the ranges
        let fits = |offset: u32, size: u32| {
            u64::from(offset) + u64::from(size) <= u64::from(header.totalsize)
        };
        fits(header.off_dt_struct, header.size_dt_struct).ok_or(ParseError::InvalidHeader)?;
        fits(header.off_dt_strings, header.size_dt_strings).ok_or(ParseError::InvalidHeader)?;

        Ok(header)
    }
}

/// Token represents one of 5 tokens in the FDT specification.  The names and IDs correspond
/// to those in the specification.
#[derive(Debug, Copy, Clone)]
enum FdtToken {
    BeginNode(FdtBeginNodeContext), // Start of a new node
    EndNode(FdtTokenContext),       // End of current node
    Prop(FdtPropContext),           // New property in current node
    Nop(FdtTokenContext),           // To be ignored
    End(FdtTokenContext),           // End of FDT structure
}

#[derive(Debug, Copy, Clone)]
struct FdtBeginNodeContext {
    start: usize,      // Start of token in buffer
    total_len: usize,  // Number of bytes for token, name and alignment
    name_start: usize, // Start of node name in sturcts buffer
}

#[derive(Debug, Copy, Clone)]
struct FdtPropContext {
    start: usize,       // Start of token in buffer
    total_len: usize,   // Number of bytes for token, len, nameoff, value and alignment
    name_start: usize,  // Start of node name in strings buffer
    value_start: usize, // Start of property value
    value_len: usize,   // Size of property value
}

#[derive(Debug, Copy, Clone)]
struct FdtTokenContext {
    start: usize,     // Start of token in buffer
    total_len: usize, // Number of bytes for token
}

#[derive(Debug, PartialEq, Copy, Clone)]
pub struct Node {
    start: usize,            // Start index in structs of node (Start of FDT_BEGIN_NODE)
    name_start: usize,       // Start of node name in structs buffer
    next_token_start: usize, // Start index of token after FDT_BEGIN_NODE
    total_len: usize,        // Total length of node
    depth: usize,            // Depth of node, with 0 being the root
}

impl Node {
    fn encloses(&self, child: &Node) -> bool {
        let parent_starts_before_child = self.start <= child.start;
        let parent_ends_after_child =
            (self.start + self.total_len) >= (child.start + child.total_len);
        parent_starts_before_child && parent_ends_after_child
    }

    fn is_root(&self) -> bool {
        self.depth == 0
    }

    pub fn depth(&self) -> usize {
        self.depth
    }
}

#[derive(Debug, PartialEq, Copy, Clone)]
pub struct Property {
    start: usize,       // Start index in structs of node (Start of FDT_BEGIN_NODE)
    name_start: usize,  // Start of node name in strings buffer
    value_start: usize, // Start index of property value
    value_len: usize,   // Size of property value
    total_len: usize,   // Total length of property
}

#[derive(Debug, PartialEq, Copy, Clone)]
pub struct RegBlock {
    pub addr: u64,
    pub len: Option<u64>,
}

impl RegBlock {
    pub fn from_addr(addr: u64) -> RegBlock {
        RegBlock { addr, len: None }
    }

    pub fn with_offset(self, offset: u64) -> RegBlock {
        RegBlock { addr: self.addr + offset, len: self.len }
    }
}

#[derive(Debug, PartialEq, Copy, Clone)]
pub enum TranslatedReg {
    Translated(RegBlock),
    Unreachable,
}

impl TranslatedReg {
    pub fn regblock(&self) -> Option<RegBlock> {
        match self {
            TranslatedReg::Translated(regblock) => Some(*regblock),
            _ => None,
        }
    }
}

#[derive(Debug, PartialEq, Copy, Clone)]
pub struct RangeMapping {
    pub child_bus_addr: u64,
    pub parent_bus_addr: u64,
    pub len: u64,
}

#[derive(Debug, PartialEq, Copy, Clone)]
pub enum Range {
    Identity,
    Translated(RangeMapping),
}

impl Range {
    /// Attempt to translate the given RegBlock.  If it can't be mapped, return None.
    fn translate(&self, r: RegBlock) -> Option<RegBlock> {
        match self {
            Range::Identity => Some(r),
            Range::Translated(map) => {
                if r.addr >= map.child_bus_addr && r.addr < map.child_bus_addr + map.len {
                    let addr = r.addr - map.child_bus_addr + map.parent_bus_addr;
                    return Some(RegBlock { addr, len: r.len });
                }
                None
            }
        }
    }
}

/// The number of address cells on a PCI bus.
const PCI_ADDRESS_CELLS: usize = 3;

/// The address space of a bus address: configuration, I/O, 32-bit memory or
/// 64-bit memory on a PCI bus, and always 0 on any other.  The same address
/// in two spaces is two different places.
#[derive(Debug, PartialEq, Copy, Clone)]
pub struct BusSpace(u32);

impl BusSpace {
    /// PCI memory with 32-bit addresses.
    pub const PCI_MEMORY_32: Self = Self(2);

    /// PCI memory with 64-bit addresses.
    pub const PCI_MEMORY_64: Self = Self(3);
}

/// A range, with its child and parent spaces unless it is the identity.
#[derive(Debug, PartialEq, Copy, Clone)]
pub struct BusRange {
    pub spaces: Option<(BusSpace, BusSpace)>,
    pub range: Range,
}

impl BusRange {
    /// Attempt to translate `reg`, an address in `space`.  If it can't be
    /// mapped, return None.
    fn translate(&self, space: BusSpace, reg: RegBlock) -> Option<(BusSpace, RegBlock)> {
        let (child_space, parent_space) = self.spaces.unwrap_or((space, space));
        if space != child_space {
            return None;
        }
        Some((parent_space, self.range.translate(reg)?))
    }
}

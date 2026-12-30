//! Decimal numbers of any length.

use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::{ERR_INTERRUPTED, Error};

/// Asked again and again in what can take long: whether to end it.
pub type Stop<'a> = &'a mut dyn FnMut() -> bool;

fn go_on(stop: Stop) -> Result<(), Error> {
    if stop() { Err(ERR_INTERRUPTED) } else { Ok(()) }
}

/// How many digits a number can have.
pub const DIGITS_MAX: usize = 1_000_000;

const ERR_DIGITS: Error = "too many digits";
const ERR_ZERO: Error = "division by zero";
const ERR_ROOT: Error = "square root of a negative number";

/// A limb holds nine decimal digits.
const LIMB: u64 = 1_000_000_000;
const LIMB_DIGITS: usize = 9;

/// A whole number without a sign: its limbs, the lowest first, and none of them 0 at the end.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
struct Whole(Vec<u32>);

/// A number with some digits after the point.
#[derive(Clone, Default, Debug)]
pub struct Number {
    is_negative: bool,
    /// All digits, without the point.
    whole: Whole,
    /// How many of the digits are after the point.
    scale: usize,
}

impl Whole {
    fn trim(mut self) -> Whole {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
        self
    }

    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    fn digits(&self) -> usize {
        self.0
            .last()
            .map_or(0, |last| (self.0.len() - 1) * LIMB_DIGITS + last.ilog10() as usize + 1)
    }

    /// How many digits the power has at least, by the number of bits, which is 29.9 for a limb.
    fn digits_of_power(&self, times: u32) -> u64 {
        let bits = self.0.last().map_or(0, |last| (self.0.len() - 1) * 29 + last.ilog2() as usize);
        (bits as u64).saturating_mul(times.into()) / 10 * 3
    }

    fn order(&self, other: &Whole) -> Ordering {
        let len = self.0.len().cmp(&other.0.len());
        len.then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }

    fn add(&self, other: &Whole) -> Whole {
        let (long, short) =
            if self.0.len() < other.0.len() { (other, self) } else { (self, other) };
        let mut sum = Vec::with_capacity(long.0.len() + 1);
        let mut carry = 0;
        for (at, &limb) in long.0.iter().enumerate() {
            let value = limb + short.0.get(at).unwrap_or(&0) + carry;
            carry = value / LIMB as u32;
            sum.push(value % LIMB as u32);
        }
        sum.push(carry);
        Whole(sum).trim()
    }

    /// Take away `other`, which isn't larger.
    fn subtract(&self, other: &Whole) -> Whole {
        let mut rest = self.0.clone();
        let mut borrow = 0;
        for (at, limb) in rest.iter_mut().enumerate() {
            let less = other.0.get(at).unwrap_or(&0) + borrow;
            borrow = u32::from(*limb < less);
            *limb = *limb + borrow * LIMB as u32 - less;
        }
        Whole(rest).trim()
    }

    fn multiply(&self, other: &Whole, stop: Stop) -> Result<Whole, Error> {
        let mut product = alloc::vec![0u32; self.0.len() + other.0.len()];
        for (at, &a) in self.0.iter().enumerate() {
            go_on(stop)?;
            let mut carry = 0;
            for (limb, &b) in product[at..].iter_mut().zip(&other.0) {
                let value = u64::from(*limb) + u64::from(a) * u64::from(b) + carry;
                *limb = (value % LIMB) as u32;
                carry = value / LIMB;
            }
            if let Some(limb) = product.get_mut(at + other.0.len()) {
                *limb = carry as u32;
            }
        }
        Ok(Whole(product).trim())
    }

    /// Multiply by `factor` and add `more`.
    fn step(&mut self, factor: u32, more: u32) {
        let mut carry = u64::from(more);
        for limb in &mut self.0 {
            let value = u64::from(*limb) * u64::from(factor) + carry;
            *limb = (value % LIMB) as u32;
            carry = value / LIMB;
        }
        if carry > 0 {
            self.0.push(carry as u32);
        }
    }

    /// Divide by `divisor`, and return what is left.
    fn step_back(&mut self, divisor: u32) -> u32 {
        let mut rest = 0;
        for limb in self.0.iter_mut().rev() {
            let value = rest * LIMB + u64::from(*limb);
            *limb = (value / u64::from(divisor)) as u32;
            rest = value % u64::from(divisor);
        }
        *self = core::mem::take(self).trim();
        rest as u32
    }

    /// Put `count` zeros behind the digits.
    fn shift(&self, count: usize) -> Result<Whole, Error> {
        if self.is_zero() || count == 0 {
            return Ok(self.clone());
        }
        if self.digits() + count > DIGITS_MAX {
            return Err(ERR_DIGITS);
        }
        let mut limbs = alloc::vec![0; count / LIMB_DIGITS];
        limbs.extend(&self.0);
        let mut shifted = Whole(limbs);
        shifted.step(10u32.pow((count % LIMB_DIGITS) as u32), 0);
        Ok(shifted)
    }

    /// Take the last `count` digits away.
    fn cut(&self, count: usize) -> Whole {
        let mut left = Whole(self.0.get(count / LIMB_DIGITS..).unwrap_or_default().to_vec());
        left.step_back(10u32.pow((count % LIMB_DIGITS) as u32));
        left
    }

    /// Divide by `divisor`, which isn't 0, and drop what is left.
    fn divide(&self, divisor: &Whole, stop: Stop) -> Result<Whole, Error> {
        if self.order(divisor).is_lt() {
            return Ok(Whole::default());
        }
        if let [divisor] = divisor.0[..] {
            let mut quotient = self.clone();
            quotient.step_back(divisor);
            return Ok(quotient);
        }
        let len = divisor.0.len();
        let factor = (LIMB / (u64::from(divisor.0[len - 1]) + 1)) as u32;
        let (mut rest, mut divisor) = (self.clone(), divisor.clone());
        rest.step(factor, 0);
        divisor.step(factor, 0);
        let (first, second) = (u64::from(divisor.0[len - 1]), u64::from(divisor.0[len - 2]));
        rest.0.resize(rest.0.len().max(self.0.len()) + 1, 0);
        let places = rest.0.len() - len;
        let mut quotient = alloc::vec![0; places];
        for at in (0..places).rev() {
            go_on(stop)?;
            let limb = |back: usize| u64::from(rest.0[at + len - back]);
            let top = limb(0) * LIMB + limb(1);
            let (mut guess, mut left) = (top / first, top % first);
            while guess >= LIMB || guess * second > left * LIMB + limb(2) {
                guess -= 1;
                left += first;
                if left >= LIMB {
                    break;
                }
            }
            if !take_away(&mut rest.0[at..=at + len], &divisor.0, guess) {
                guess -= 1;
                give_back(&mut rest.0[at..=at + len], &divisor.0);
            }
            quotient[at] = guess as u32;
        }
        Ok(Whole(quotient).trim())
    }

    /// The whole part of the square root.
    fn root(&self, stop: Stop) -> Result<Whole, Error> {
        if self.is_zero() {
            return Ok(Whole::default());
        }
        let half = self.digits().div_ceil(2);
        let mut limbs = alloc::vec![0; half / LIMB_DIGITS];
        limbs.push(10u32.pow((half % LIMB_DIGITS) as u32));
        let mut root = Whole(limbs);
        loop {
            let mut next = root.add(&self.divide(&root, stop)?);
            next.step_back(2);
            if next.order(&root).is_ge() {
                return Ok(root);
            }
            root = next;
        }
    }

    /// The decimal digits, the highest first.
    fn text(&self) -> String {
        let mut text = String::with_capacity(self.0.len() * LIMB_DIGITS);
        for (at, limb) in self.0.iter().rev().enumerate() {
            let limb = if at == 0 { alloc::format!("{limb}") } else { alloc::format!("{limb:09}") };
            text.push_str(&limb);
        }
        text
    }
}

/// Take `factor` times `divisor` from `rest`, which has one limb more, and say whether that was
/// there.  If not, `rest` is what it would be with one more limb to borrow from.
fn take_away(rest: &mut [u32], divisor: &[u32], factor: u64) -> bool {
    let mut carry = 0;
    for (at, limb) in rest.iter_mut().enumerate() {
        let less = divisor.get(at).map_or(0, |&limb| u64::from(limb) * factor) + carry;
        carry = less / LIMB;
        let less = (less % LIMB) as u32;
        if *limb < less {
            carry += 1;
            *limb += LIMB as u32;
        }
        *limb -= less;
    }
    carry == 0
}

/// Add `divisor` to `rest`, and drop what is carried out of it.
fn give_back(rest: &mut [u32], divisor: &[u32]) {
    let mut carry = 0;
    for (at, limb) in rest.iter_mut().enumerate() {
        let value = *limb + divisor.get(at).unwrap_or(&0) + carry;
        carry = value / LIMB as u32;
        *limb = value % LIMB as u32;
    }
}

/// The value of a digit, `0` to `9` or `A` to `F`.
fn digit(byte: u8) -> u32 {
    char::from(byte).to_digit(16).unwrap_or(0)
}

impl From<u32> for Number {
    fn from(value: u32) -> Number {
        let mut whole = Whole::default();
        whole.step(1, value % LIMB as u32);
        if u64::from(value) >= LIMB {
            whole = Whole(Vec::from([value % LIMB as u32, value / LIMB as u32]));
        }
        Number { whole, ..Number::default() }
    }
}

impl Number {
    fn new(is_negative: bool, whole: Whole, scale: usize) -> Number {
        Number { is_negative: is_negative && !whole.is_zero(), whole, scale }
    }

    /// The number that `text` is in `base`: digits, and a point somewhere or nowhere.  It has as
    /// many decimal digits after the point as it has digits there.
    pub fn parse(text: &str, base: u32, stop: Stop) -> Result<Number, Error> {
        let scale = text.find('.').map_or(0, |at| text.len() - at - 1);
        if text.len() > DIGITS_MAX {
            return Err(ERR_DIGITS);
        }
        let digits = text.bytes().filter(|&byte| byte != b'.');
        let mut whole = Whole::default();
        if base == 10 && !text.contains(|letter: char| letter.is_ascii_uppercase()) {
            let digits: Vec<u8> = digits.collect();
            let limbs = digits.rchunks(LIMB_DIGITS);
            let limbs = limbs.map(|limb| limb.iter().fold(0, |sum, &byte| sum * 10 + digit(byte)));
            return Ok(Number::new(false, Whole(limbs.collect()).trim(), scale));
        }
        for byte in digits {
            go_on(stop)?;
            whole.step(base, digit(byte));
        }
        if scale > 0 && base != 10 {
            let mut places = Whole(Vec::from([1]));
            for _ in 0..scale {
                go_on(stop)?;
                places.step(base, 0);
            }
            whole = whole.shift(scale)?.divide(&places, stop)?;
        }
        Ok(Number::new(false, whole, scale))
    }

    pub fn is_zero(&self) -> bool {
        self.whole.is_zero()
    }

    pub fn scale(&self) -> usize {
        self.scale
    }

    /// How many digits it has, without zeros in front.
    pub fn length(&self) -> usize {
        self.whole.digits()
    }

    /// The whole part, if it isn't negative and fits.
    pub fn index(&self) -> Option<u32> {
        let whole = self.whole.cut(self.scale);
        match whole.0[..] {
            [] => Some(0),
            _ if self.is_negative => None,
            [low] => Some(low),
            [low, high] => high.checked_mul(LIMB as u32)?.checked_add(low),
            _ => None,
        }
    }

    pub fn negate(mut self) -> Number {
        self.is_negative = !self.is_negative && !self.is_zero();
        self
    }

    /// The same with `scale` digits after the point, or fewer if there are fewer.
    fn cut(self, scale: usize) -> Number {
        if scale >= self.scale {
            return self;
        }
        Number::new(self.is_negative, self.whole.cut(self.scale - scale), scale)
    }

    /// Both without the point, when both have as many digits after it.
    fn align(&self, other: &Number) -> Result<(Whole, Whole, usize), Error> {
        let scale = self.scale.max(other.scale);
        let shift = |number: &Number| number.whole.shift(scale - number.scale);
        Ok((shift(self)?, shift(other)?, scale))
    }

    pub fn compare(&self, other: &Number) -> Result<Ordering, Error> {
        if self.is_negative != other.is_negative {
            return Ok(other.is_negative.cmp(&self.is_negative));
        }
        let (a, b, _) = self.align(other)?;
        Ok(if self.is_negative { b.order(&a) } else { a.order(&b) })
    }

    pub fn add(&self, other: &Number) -> Result<Number, Error> {
        let (a, b, scale) = self.align(other)?;
        let sum = if self.is_negative == other.is_negative {
            Number::new(self.is_negative, a.add(&b), scale)
        } else if a.order(&b).is_ge() {
            Number::new(self.is_negative, a.subtract(&b), scale)
        } else {
            Number::new(other.is_negative, b.subtract(&a), scale)
        };
        if sum.length() > DIGITS_MAX { Err(ERR_DIGITS) } else { Ok(sum) }
    }

    pub fn subtract(&self, other: &Number) -> Result<Number, Error> {
        self.add(&other.clone().negate())
    }

    /// The product with all its digits.
    fn product(&self, other: &Number, stop: Stop) -> Result<Number, Error> {
        if self.length() + other.length() > DIGITS_MAX || self.scale + other.scale > DIGITS_MAX {
            return Err(ERR_DIGITS);
        }
        let is_negative = self.is_negative != other.is_negative;
        let whole = self.whole.multiply(&other.whole, stop)?;
        Ok(Number::new(is_negative, whole, self.scale + other.scale))
    }

    pub fn multiply(&self, other: &Number, scale: usize, stop: Stop) -> Result<Number, Error> {
        Ok(self.product(other, stop)?.cut(scale.max(self.scale).max(other.scale)))
    }

    pub fn divide(&self, other: &Number, scale: usize, stop: Stop) -> Result<Number, Error> {
        if other.is_zero() {
            return Err(ERR_ZERO);
        }
        let wanted = scale + other.scale;
        let quotient = if wanted >= self.scale {
            self.whole.shift(wanted - self.scale)?.divide(&other.whole, stop)?
        } else {
            self.whole.cut(self.scale - wanted).divide(&other.whole, stop)?
        };
        Ok(Number::new(self.is_negative != other.is_negative, quotient, scale))
    }

    /// What is left of a division whose quotient has `scale` digits after the point.
    pub fn remainder(&self, other: &Number, scale: usize, stop: Stop) -> Result<Number, Error> {
        self.subtract(&self.divide(other, scale, stop)?.product(other, stop)?)
    }

    /// This to the power of the whole part of `exponent`.
    pub fn power(&self, exponent: &Number, scale: usize, stop: Stop) -> Result<Number, Error> {
        let mut size = exponent.clone();
        size.is_negative = false;
        let is_small = self.scale == 0 && self.length() <= 1 && self.whole.0.first() <= Some(&1);
        let times = match size.index() {
            Some(times) => times,
            None if is_small => 2 + size.whole.cut(size.scale).0[0] % 2,
            None => return Err(ERR_DIGITS),
        };
        if self.whole.digits_of_power(times) > DIGITS_MAX as u64 {
            return Err(ERR_DIGITS);
        }
        let mut power = Number::from(1);
        for bit in (0..u32::BITS - times.leading_zeros()).rev() {
            power = power.product(&power, stop)?;
            if times >> bit & 1 == 1 {
                power = power.product(self, stop)?;
            }
        }
        if exponent.is_negative && times > 0 {
            return Number::from(1).divide(&power, scale, stop);
        }
        Ok(power.cut(scale.max(self.scale)))
    }

    pub fn root(&self, scale: usize, stop: Stop) -> Result<Number, Error> {
        if self.is_negative {
            return Err(ERR_ROOT);
        }
        let scale = scale.max(self.scale);
        let root = self.whole.shift(2 * scale - self.scale)?.root(stop)?;
        Ok(Number::new(false, root, scale))
    }

    /// The number in `base`.  Up to 16 a digit is a character, and above it is a group of decimal
    /// digits with a blank in front.
    pub fn text(&self, base: u32, stop: Stop) -> Result<String, Error> {
        if self.is_zero() {
            return Ok("0".into());
        }
        let mut text = String::new();
        if self.is_negative {
            text.push('-');
        }
        if base == 10 {
            let digits = self.whole.text();
            for _ in digits.len()..self.scale {
                text.push('0');
            }
            text.push_str(&digits);
            if self.scale > 0 {
                text.insert(text.len() - self.scale, '.');
            }
            return Ok(text);
        }
        let width = (base - 1).ilog10() as usize + 1;
        let mut push = |digit: u32| match char::from_digit(digit, 16) {
            Some(letter) if base <= 16 => text.push(letter.to_ascii_uppercase()),
            _ => text.push_str(&alloc::format!(" {digit:0width$}")),
        };
        let mut whole = self.whole.cut(self.scale);
        let mut fraction = self.whole.subtract(&whole.shift(self.scale).unwrap_or_default());
        let mut digits = Vec::new();
        while !whole.is_zero() {
            go_on(stop)?;
            digits.push(whole.step_back(base));
        }
        digits.into_iter().rev().for_each(&mut push);
        if self.scale == 0 {
            return Ok(text);
        }
        text.push('.');
        let mut push = |digit: u32| match char::from_digit(digit, 16) {
            Some(letter) if base <= 16 => text.push(letter.to_ascii_uppercase()),
            _ => text.push_str(&alloc::format!(" {digit:0width$}")),
        };
        let mut places = Whole(Vec::from([1]));
        while places.digits() <= self.scale {
            go_on(stop)?;
            places.step(base, 0);
            fraction.step(base, 0);
            let digit = fraction.cut(self.scale);
            push(digit.0.first().copied().unwrap_or(0));
            fraction = fraction.subtract(&digit.shift(self.scale).unwrap_or_default());
        }
        Ok(text)
    }
}

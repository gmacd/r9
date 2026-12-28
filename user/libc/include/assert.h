#pragma once

_Noreturn void __assert_failed(const char *what, const char *file, int line);

#ifdef NDEBUG
#define assert(what) ((void)0)
#else
#define assert(what) ((what) ? (void)0 : __assert_failed(#what, __FILE__, __LINE__))
#endif

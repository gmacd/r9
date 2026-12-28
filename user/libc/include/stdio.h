#pragma once

#include <stdarg.h>
#include <stddef.h>

int printf(const char *format, ...) __attribute__((format(printf, 1, 2)));
int vprintf(const char *format, va_list args);
int snprintf(char *to, size_t len, const char *format, ...) __attribute__((format(printf, 3, 4)));
int vsnprintf(char *to, size_t len, const char *format, va_list args);
int puts(const char *text);
int putchar(int byte);

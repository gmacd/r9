#pragma once

#include <stdarg.h>
#include <stddef.h>

#define EOF (-1)
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2

typedef struct FILE FILE;

extern FILE *const stdout;
extern FILE *const stderr;

/*
 * What is printed goes out before the program reads, sleeps, writes to stderr or ends, and not at
 * the end of a line: a program that is killed loses it.  A file is read, by "r", or written from
 * its start, by "w": there is no "a" and no "+".
 */
FILE *fopen(const char *path, const char *mode);
int fclose(FILE *file);
int fflush(FILE *file);
size_t fread(void *to, size_t size, size_t count, FILE *file);
size_t fwrite(const void *from, size_t size, size_t count, FILE *file);
int fseek(FILE *file, long offset, int whence);
long ftell(FILE *file);
int fgetc(FILE *file);
int feof(FILE *file);
int ferror(FILE *file);
int remove(const char *path);
int rename(const char *old, const char *new);

int printf(const char *format, ...) __attribute__((format(printf, 1, 2)));
int fprintf(FILE *file, const char *format, ...) __attribute__((format(printf, 2, 3)));
int snprintf(char *to, size_t len, const char *format, ...) __attribute__((format(printf, 3, 4)));
int vprintf(const char *format, va_list args);
int vfprintf(FILE *file, const char *format, va_list args);
int vsnprintf(char *to, size_t len, const char *format, va_list args);
int puts(const char *text);
int putchar(int byte);
int putc(int byte, FILE *file);
int fputc(int byte, FILE *file);
int fputs(const char *text, FILE *file);
int sscanf(const char *text, const char *format, ...) __attribute__((format(scanf, 2, 3)));

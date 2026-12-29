#pragma once

#include <stddef.h>

#define EXIT_SUCCESS 0
#define EXIT_FAILURE 1

void *malloc(size_t len);
void *calloc(size_t count, size_t size);
void *realloc(void *old, size_t len);
void free(void *old);
_Noreturn void exit(int status);
_Noreturn void abort(void);
/* The value stays until the program ends. */
char *getenv(const char *name);
int system(const char *command);
int abs(int n);
int atoi(const char *text);
double atof(const char *text);
long strtol(const char *text, char **end, int base);
double strtod(const char *text, char **end);

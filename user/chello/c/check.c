/* Checks of the library by a program that uses it as C does. */

#include <assert.h>
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>

#include "check.h"

/* Ends the program at a line that does not hold, whatever NDEBUG is. */
#define CHECK(what) ((what) ? (void)0 : __assert_failed(#what, __FILE__, __LINE__))

enum { LEN = 50000 };

static unsigned char byte_at(long i)
{
	return (unsigned char)(i * 7 + i / 251);
}

static void check_text(void)
{
	char to[8];
	const char *text = "one two one";
	char *end, *copy;
	int a = 0;

	CHECK(strcmp("ab", "ab") == 0 && strcmp("ab", "abc") < 0 && strcmp("\xff", "a") > 0);
	CHECK(strncmp("abc", "abd", 2) == 0 && strncmp("abc", "abd", 3) < 0);
	CHECK(strcasecmp("DooM", "dOOm") == 0 && strncasecmp("DEMO1", "demo2", 4) == 0);
	CHECK(strchr(text, 't') == text + 4 && strchr(text, 'x') == NULL);
	CHECK(strchr(text, 0) == text + 11 && strrchr(text, 'o') == text + 8);
	CHECK(strstr(text, "two") == text + 4 && strstr(text, "") == text && !strstr(text, "ones"));
	memset(to, 'x', sizeof to);
	CHECK(strncpy(to, "ab", 5) == to && memcmp(to, "ab\0\0\0xxx", 8) == 0);
	strncpy(to, "abcdefgh", 3);
	CHECK(memcmp(to, "abc\0\0xxx", 8) == 0);
	copy = strdup(text);
	CHECK(copy != text && strcmp(copy, text) == 0);
	free(copy);
	CHECK(toupper('a') == 'A' && toupper('1') == '1' && tolower('Z') == 'z' && toupper(-1) == -1);
	CHECK(isspace('\t') && !isspace('a') && isdigit('0') && !isdigit(-1) && isprint('~'));
	CHECK(strtol("0x1fz", &end, 0) == 31 && *end == 'z' && atoi(" -12x") == -12);
	CHECK(strtod("2.5e1,", &end) == 25.0 && *end == ',' && atof("x") == 0.0);
	CHECK(sscanf("0x2a", " 0x%x", (unsigned *)&a) == 1 && a == 42 && sscanf("q", "%d", &a) == 0);
	CHECK(abs(-3) == 3 && fabs(-0.5) == 0.5);
}

static void check_memory(void)
{
	unsigned char *blocks[100], *grown;

	for (int i = 0; i < 100; i++) {
		blocks[i] = malloc((size_t)i * 37);
		CHECK(blocks[i] != NULL && (uintptr_t)blocks[i] % 16 == 0);
		memset(blocks[i], i, (size_t)i * 37);
	}
	for (int i = 0; i < 100; i += 2)
		free(blocks[i]);
	for (int i = 1; i < 100; i += 2) {
		grown = realloc(blocks[i], (size_t)i * 80);
		CHECK(grown != NULL);
		for (int at = 0; at < i * 37; at++)
			CHECK(grown[at] == i);
		free(grown);
	}
	/* A list that grows by an entry at a time, with other blocks made meanwhile, hardly moves. */
	grown = NULL;
	for (int i = 0, moves = 0; i < 4000; i++) {
		unsigned char *longer = realloc(grown, (size_t)i * 24 + 24);

		CHECK(longer != NULL);
		moves += longer != grown;
		grown = longer;
		memset(grown + i * 24, i % 251, 24);
		if (i % 400 == 0)
			blocks[i / 400] = malloc(40);
		CHECK(i < 3999 || moves < 40);
	}
	CHECK(realloc(grown, SIZE_MAX) == NULL && realloc(grown, SIZE_MAX / 2) == NULL);
	for (int at = 0; at < 4000 * 24; at++)
		CHECK(grown[at] == at / 24 % 251);
	grown = realloc(grown, 48);
	CHECK(grown != NULL && grown[23] == 0 && grown[47] == 1);
	free(grown);
	for (int i = 0; i < 10; i++)
		free(blocks[i]);
	grown = calloc(300, 7);
	CHECK(grown != NULL);
	for (int at = 0; at < 2100; at++)
		CHECK(grown[at] == 0);
	free(grown);
	free(NULL);
	CHECK(calloc(SIZE_MAX, 2) == NULL && malloc(SIZE_MAX) == NULL);
	grown = malloc(6 << 20);
	CHECK(grown != NULL);
	grown[(6 << 20) - 1] = 1;
	free(grown);
}

static void check_files(void)
{
	static unsigned char bytes[LEN];
	static const long places[] = {0, 1, 8191, 8192, 8193, 100, 20000, 19990, LEN - 1, 5};
	unsigned char got[300];
	FILE *file, *other;
	long at = 0;

	remove("/tmp/chello/b");
	remove("/tmp/chello/a");
	remove("/tmp/chello");
	CHECK(mkdir("/tmp/chello", 0755) == 0 && mkdir("/tmp/chello", 0755) == -1);
	errno = 0;
	CHECK(fopen("/tmp/chello/none", "rb") == NULL && errno == ENOENT);
	CHECK(fopen("/tmp/chello", "r") == NULL && errno == EISDIR);

	for (long i = 0; i < LEN; i++)
		bytes[i] = byte_at(i);
	file = fopen("/tmp/chello/a", "wb");
	CHECK(file != NULL);
	/* Small writes, one that is longer than the buffer, and one in the middle. */
	for (; at < 9000; at += 9)
		CHECK(fwrite(bytes + at, 3, 3, file) == 3);
	CHECK(ftell(file) == at);
	CHECK(fwrite(bytes + at, 1, (size_t)(LEN - at), file) == (size_t)(LEN - at));
	CHECK(fseek(file, 100, SEEK_SET) == 0 && fwrite("!", 1, 1, file) == 1);
	CHECK(fseek(file, 0, SEEK_END) == 0 && ftell(file) == LEN);
	CHECK(fread(got, 1, 1, file) == 0 && ferror(file));
	CHECK(fclose(file) == 0);
	bytes[100] = '!';

	file = fopen("/tmp/chello/a", "rb");
	CHECK(file != NULL);
	for (size_t i = 0; i < sizeof places / sizeof places[0]; i++) {
		size_t want = LEN - places[i] < 300 ? (size_t)(LEN - places[i]) : 300;

		CHECK(fseek(file, places[i], SEEK_SET) == 0 && ftell(file) == places[i]);
		CHECK(fread(got, 1, sizeof got, file) == want);
		CHECK(memcmp(got, bytes + places[i], want) == 0);
		CHECK((feof(file) != 0) == (want < 300) && ftell(file) == places[i] + (long)want);
	}
	CHECK(fseek(file, -10, SEEK_CUR) == 0 && fread(got, 1, 1, file) == 1 && got[0] == bytes[295]);
	CHECK(fseek(file, -1, SEEK_SET) == -1 && fseek(file, -4, SEEK_END) == 0);
	CHECK(fread(got, 3, 100, file) == 1 && feof(file) && !ferror(file));
	CHECK(fclose(file) == 0);

	file = fopen("/tmp/chello/b", "w");
	CHECK(file != NULL && fprintf(file, "%s=%d\n", "x", 5) == 4 && fputs("end", file) >= 0);
	CHECK(fclose(file) == 0);
	CHECK(rename("/tmp/chello/none", "/tmp/chello/b") == -1);
	CHECK(rename("/tmp/chello/a", "/tmp/chello/b") == 0);
	file = fopen("/tmp/chello/b", "rb");
	CHECK(file != NULL && fread(got, 1, 1, file) == 1 && got[0] == bytes[0]);
	fclose(file);
	CHECK(fopen("/tmp/chello/a", "rb") == NULL);
	CHECK(rename("/tmp/chello/b", "/tmp/chello/./b") == -1);
	CHECK(rename("/tmp/chello/b", "/tmp/chello/b") == 0);
	CHECK(mkdir("/tmp/chello/d", 0755) == 0 && rename("/tmp/chello/b", "/tmp/chello/d") == -1);
	CHECK(errno == EISDIR && remove("/tmp/chello/d") == 0);
	CHECK(fopen("/tmp/chello/b.~old", "rb") == NULL);
	/* What a rename that was cut short leaves is in nobody's way. */
	for (int i = 0; i < 2; i++) {
		file = fopen("/tmp/chello/b.~old", "w");
		CHECK(file != NULL && fclose(file) == 0);
		file = fopen("/tmp/chello/a", "w");
		CHECK(file != NULL && fputs("new", file) >= 0 && fclose(file) == 0);
		CHECK(rename("/tmp/chello/a", "/tmp/chello/b") == 0);
		CHECK(fopen("/tmp/chello/b.~old", "rb") == NULL);
		file = fopen("/tmp/chello/b", "rb");
		CHECK(file != NULL && fread(got, 1, sizeof got, file) == 3 && got[0] == 'n');
		CHECK(fclose(file) == 0 && (i == 1 || remove("/tmp/chello/b") == 0));
	}

	file = fopen("/tmp/chello/c", "w");
	CHECK(file != NULL && fputs("kept", file) >= 0 && fflush(NULL) == 0);
	other = fopen("/tmp/chello/c", "r");
	CHECK(other != NULL && fread(got, 1, sizeof got, other) == 4 && memcmp(got, "kept", 4) == 0);
	CHECK(fseek(other, LONG_MAX, SEEK_CUR) == -1 && fread(got, SIZE_MAX, 2, other) == 0);
	CHECK(fclose(other) == 0 && fclose(file) == 0 && remove("/tmp/chello/c") == 0);
	CHECK(remove("/tmp/chello/b") == 0 && remove("/tmp/chello") == 0 && remove("/tmp/chello") == -1);
}

void check_library(void)
{
	check_text();
	check_memory();
	check_files();
	fprintf(stderr, "chello: the library is %s\n", "right");
}

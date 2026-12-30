/* Prints its arguments and some numbers, for a check that knows what they are.
   The status is the number of arguments.  With the one argument "abort" it aborts. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

static int zeros[1000];
static int numbers[] = {3, 1, 4, 1, 5};

/* More of each kind than there are registers for. */
static void many(char *to, size_t len, const char *format, ...)
{
	va_list args;

	va_start(args, format);
	vsnprintf(to, len, format, args);
	va_end(args);
}

int chello_main(int argc, char **argv)
{
	char text[80], brief[8];
	double sum = 0;
	int all = 0;

	if (argc == 2 && strcmp(argv[1], "abort") == 0)
		abort();
	for (int i = 0; i < 5; i++)
		all += numbers[i];
	for (int i = 0; i < 1000; i++)
		all += zeros[i];
	for (int i = 1; i <= 10; i++)
		sum += 1.0 / i;
	for (int i = 1; i < argc; i++)
		printf("chello: argument %d is %s\n", i, argv[i]);
	printf("chello: %d, %#x, %.6f\n", all, 0xbeefu, sum);
	many(text, sizeof text, "%d %d %d %d %d %d %d %.0f %.0f %.0f %.0f %.0f %.0f %.0f %.0f %.1f %ld %s",
		1, 2, 3, 4, 5, 6, 7, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.5, 1L << 40, "end");
	printf("chello: %s\n", text);
	all = snprintf(brief, sizeof brief, "%s", "too long for it");
	printf("chello: %s of %d\n", brief, all);
	if (argv[argc] != NULL)
		puts("chello: the arguments have no end");
	check_library();
	exit(argc - 1);
}

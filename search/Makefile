# Builds the search programs. Only a C compiler and the mathematics library are needed.
CC ?= cc
CFLAGS ?= -O3 -march=native -Wall -Wextra
PROGRAMS = cone_search reduce_lines lines_of_curve

all: $(PROGRAMS)

cone_search: cone_search.c common.h
reduce_lines lines_of_curve: %: %.c lines.h common.h

$(PROGRAMS):
	$(CC) $(CFLAGS) -std=gnu11 -o $@ $< -lm

clean:
	rm -f $(PROGRAMS)

.PHONY: all clean

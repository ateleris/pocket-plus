# Compiles the C that Stainless GenC generated from the codec, and the codec's pp_* shim, together
# with the adapter. SOURCE is substituted by `pocket-bench build`.
#
# The generated C is committed, and ci.yml checks that it is what GenC gives, so this needs neither
# Java nor sbt. After a change of the Scala, regenerate it with pocketplus/native/build.sh.
SOURCE ?=

CC := gcc
COMMON := ../common/c
NATIVE := $(SOURCE)/native
GENC := $(NATIVE)/generated
CFLAGS := -std=c99 -O3 -flto -Wall -Wextra -I$(NATIVE)/src -I$(GENC) -I$(COMMON) -D_POSIX_C_SOURCE=199309L
# Generated: GenC drops the parentheses around `a || (b && c)`, as in native/build.sh.
GENC_WAIVE := -Wno-parentheses

build/adapter: src/adapter.c $(COMMON)/adapter_common.c $(COMMON)/adapter_common.h \
               $(NATIVE)/src/pp_shim.c $(NATIVE)/src/pp_shim.h $(GENC)/pocketplus.h build/pocketplus.o
	$(CC) $(CFLAGS) src/adapter.c $(COMMON)/adapter_common.c $(NATIVE)/src/pp_shim.c \
	    build/pocketplus.o -o build/adapter

build/pocketplus.o: $(GENC)/pocketplus.c $(GENC)/pocketplus.h
	@mkdir -p build
	$(CC) $(CFLAGS) $(GENC_WAIVE) -c $(GENC)/pocketplus.c -o build/pocketplus.o

clean:
	rm -rf build

.PHONY: clean

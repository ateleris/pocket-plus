/* The assert of the bare-metal build: the ones of the generated C stay on, as in the library. */
#ifndef PP_LEON3_ASSERT_H
#define PP_LEON3_ASSERT_H
void assert_error(const char* condition, int line);
#define assert(condition) ((condition) ? (void)0 : assert_error(#condition, __LINE__))
#endif

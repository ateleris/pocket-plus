/* Everything in the RAM of a LEON3 board, which starts at 0x40000000. */
OUTPUT_ARCH(sparc)
ENTRY(_start)
SECTIONS
{
  . = 0x40000000;
  .text : { *(.traps) *(.text*) }
  .rodata : { *(.rodata*) }
  .data : { *(.data*) }
  . = ALIGN(8);
  bss_start = .;
  .bss : { *(.bss*) *(COMMON) }
  . = ALIGN(8);
  bss_end = .;
  stack_top = 0x40000000 + 64M;
  /DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) }
}

! Startup code for a LEON3 (SPARC V8, 8 register windows) without an operating system: the trap table,
! the two handlers that spill and fill the register windows, and the entry point.

#define NWINDOWS 8

#define TRAP(handler) sethi %hi(handler), %l4; jmp %l4 + %lo(handler); nop; nop
#define UNEXPECTED    TRAP(unexpected_trap)
#define UNEXPECTED4   UNEXPECTED; UNEXPECTED; UNEXPECTED; UNEXPECTED
#define UNEXPECTED16  UNEXPECTED4; UNEXPECTED4; UNEXPECTED4; UNEXPECTED4

        .section .traps, "ax"
        .align 4096
trap_table:
        TRAP(_start)                    ! 0: reset
        UNEXPECTED4                     ! 1 to 4
        TRAP(window_overflow)           ! 5
        TRAP(window_underflow)          ! 6
        UNEXPECTED; UNEXPECTED4; UNEXPECTED4                    ! 7 to 15
        UNEXPECTED16; UNEXPECTED16; UNEXPECTED16; UNEXPECTED16; UNEXPECTED16
        UNEXPECTED16; UNEXPECTED16; UNEXPECTED16; UNEXPECTED16; UNEXPECTED16
        UNEXPECTED16; UNEXPECTED16; UNEXPECTED16; UNEXPECTED16; UNEXPECTED16

        .text
        .global _start
_start:
        mov     0x0e0, %psr             ! supervisor, traps enabled, window 0, no FPU
        mov     2, %wim                 ! window 1 is the invalid one
        sethi   %hi(trap_table), %g1
        mov     %g1, %tbr
        nop; nop; nop
        set     stack_top - 96, %sp
        clr     %fp
        set     bss_start, %g1          ! the simulator clears its memory, a board does not
        set     bss_end, %g2
1:      cmp     %g1, %g2
        bgeu    2f
        nop
        st      %g0, [%g1]
        ba      1b
        add     %g1, 4, %g1
2:      call    main
        nop
        ! Falls through: halt.

        .global halt
halt:   mov     0x0c0, %psr             ! a trap with traps disabled stops the processor
        nop; nop; nop
        ta      0
        nop

unexpected_trap:                        ! does not return, so it can take all windows and the stack
        mov     %g0, %wim
        mov     %tbr, %l3
        set     stack_top - 96, %sp
        call    trap_error
        srl     %l3, 4, %o0

        ! The window that the trap entered is the invalid one: the one before it becomes invalid, after its
        ! registers are written to its stack frame.
window_overflow:
        mov     %wim, %l3
        mov     %g1, %l7
        srl     %l3, 1, %g1
        sll     %l3, NWINDOWS - 1, %l4
        or      %l4, %g1, %g1
        save
        mov     %g1, %wim
        nop; nop; nop
        std     %l0, [%sp + 0]
        std     %l2, [%sp + 8]
        std     %l4, [%sp + 16]
        std     %l6, [%sp + 24]
        std     %i0, [%sp + 32]
        std     %i2, [%sp + 40]
        std     %i4, [%sp + 48]
        std     %i6, [%sp + 56]
        restore
        mov     %l7, %g1
        jmp     %l1
        rett    %l2

window_underflow:
        mov     %wim, %l3
        sll     %l3, 1, %l4
        srl     %l3, NWINDOWS - 1, %l5
        or      %l5, %l4, %l5
        mov     %l5, %wim
        nop; nop; nop
        restore
        restore
        ldd     [%sp + 0], %l0
        ldd     [%sp + 8], %l2
        ldd     [%sp + 16], %l4
        ldd     [%sp + 24], %l6
        ldd     [%sp + 32], %i0
        ldd     [%sp + 40], %i2
        ldd     [%sp + 48], %i4
        ldd     [%sp + 56], %i6
        save
        save
        jmp     %l1
        rett    %l2

        .section .note.GNU-stack, "", @progbits

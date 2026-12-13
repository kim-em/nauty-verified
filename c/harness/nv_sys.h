/* The three functions of the trusted I/O shim (c/harness/io_stdio.c), the
   verified program's only external calls besides CompCert's malloc and free.

   nv_getc() returns the next byte of standard input (0..255), or -1 at end of
   input. nv_putc(c) appends the byte c mod 256 to standard output. Their
   models are in NautyVerified/Statement/Harness.lean. nv_fail() reports
   malformed input and ends the program; it has no model, so the theorems
   show it is never called on valid input. */
#ifndef NV_SYS_H
#define NV_SYS_H
int nv_getc(void);
void nv_putc(int c);
void nv_fail(void);
#endif

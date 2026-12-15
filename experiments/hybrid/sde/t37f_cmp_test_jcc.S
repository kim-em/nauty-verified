# check37 supplementary (old encoding classes, exact production instances): the comparisons and branches the
# proof agents listed. cmpl %r9d,d(%r8,%rcx,4) d=0/4/8/12 [45 39 0c 88 / 45 39 4c 88 04/08/0c] + jg;
# cmpq %r11,%rcx [4c 39 d9] + jl; cmpq %r15,%rcx [4c 39 f9] + jge; addq $4,%rcx [48 83 c1 04];
# addq $2,%rcx [48 83 c1 02] + jne; testq %rdi,(%rax,%rbp,8) [48 85 3c e8] + jne; testq $1,%rcx [48 f7 c1 01 00 00 00]
# + je; testq $1,%rdx; decq %rax [48 ff c8]; cmpq %r13,%rax [4c 39 e8] + jb; testq %rax,%rax + js/jns.
# All flags of cmp/add/test/dec are defined (test: CF=OF=0, AF undefined by the SDM; dec: CF unchanged).
# Undefined flags: none in the final state (the last instruction is cmpq, all six flags defined).
# Per-case flags go to 8-byte slots at rsp-760+8k via setc/seto/sets/setz/setp (bytes 5..7 stay 0xff);
# a branch writes 1 to the slot's byte 5 when taken (bit pattern 0x...01 at byte 5, else ff).
# Data: words at r8 = rsp-416 (ptn), the bit row at rax = rsp-480.
movq $0x80000000ffffffff, %rax
movq %rax, -416(%rsp)          # w0 = ffffffff (-1), w1 = 80000000 (INT_MIN)
movq $0x7fffffff00000005, %rax
movq %rax, -408(%rsp)          # w2 = 5, w3 = 7fffffff (INT_MAX)
leaq -416(%rsp), %r8
# case 0: cmpl %r9d,(%r8,%rcx,4), rcx=0: -1 - (-1) = 0: ZF=1 PF=1; jg not taken
movq $0, %rcx
movq $0xaaaaaaaaffffffff, %r9  # upper half of r9 must be ignored
cmpl %r9d, (%r8,%rcx,4)
setc -760(%rsp)
seto -759(%rsp)
sets -758(%rsp)
setz -757(%rsp)
setp -756(%rsp)
jg .L1_1
jmp .L2_1
.L1_1:
movb $1, -755(%rsp)
.L2_1:
# case 1: cmpl %r9d,4(%r8,%rcx,4), rcx=0, r9d=1: INT_MIN - 1 = 7fffffff: OF=1 SF=0 CF=0; jg not taken (SF!=OF)
movl $1, %r9d
cmpl %r9d, 4(%r8,%rcx,4)
setc -752(%rsp)
seto -751(%rsp)
sets -750(%rsp)
setz -749(%rsp)
setp -748(%rsp)
jg .L1_2
jmp .L2_2
.L1_2:
movb $1, -747(%rsp)
.L2_2:
# case 2: cmpl %r9d,8(%r8,%rcx,4), rcx=-1 -> w1 = INT_MIN, r9d = 0x7fffffff: 80000000-7fffffff = 1: OF=1 CF=0; jg not taken
movq $-1, %rcx
movl $0x7fffffff, %r9d
cmpl %r9d, 8(%r8,%rcx,4)
setc -744(%rsp)
seto -743(%rsp)
sets -742(%rsp)
setz -741(%rsp)
setp -740(%rsp)
jg .L1_3
jmp .L2_3
.L1_3:
movb $1, -739(%rsp)
.L2_3:
# case 3: cmpl %r9d,12(%r8,%rcx,4), rcx=0 -> w3 = INT_MAX, r9d = -1: 7fffffff-ffffffff = 80000000: OF=1 SF=1 CF=1; jg taken
movq $0, %rcx
movl $-1, %r9d
cmpl %r9d, 12(%r8,%rcx,4)
setc -736(%rsp)
seto -735(%rsp)
sets -734(%rsp)
setz -733(%rsp)
setp -732(%rsp)
jg .L1_4
jmp .L2_4
.L1_4:
movb $1, -731(%rsp)
.L2_4:
# case 4: cmpl %r9d,4(%r8,%rcx,4), rcx=1 -> w2 = 5, r9d = 3: 5-3=2: all clear; jg taken
movq $1, %rcx
movl $3, %r9d
cmpl %r9d, 4(%r8,%rcx,4)
setc -728(%rsp)
seto -727(%rsp)
sets -726(%rsp)
setz -725(%rsp)
setp -724(%rsp)
jg .L1_5
jmp .L2_5
.L1_5:
movb $1, -723(%rsp)
.L2_5:
# case 5: cmpq %r11,%rcx; jl: rcx=-1 < r11=1 signed (CF=0 unsigned-wise: ff..ff - 1, no borrow): jl taken
movq $-1, %rcx
movq $1, %r11
cmpq %r11, %rcx
setc -720(%rsp)
seto -719(%rsp)
sets -718(%rsp)
setz -717(%rsp)
setp -716(%rsp)
jl .L1_6
jmp .L2_6
.L1_6:
movb $1, -715(%rsp)
.L2_6:
# case 6: cmpq %r11,%rcx with 8000000000000000 - 1: OF=1 SF=0: jl taken (SF!=OF)
movq $0x8000000000000000, %rcx
cmpq %r11, %rcx
setc -712(%rsp)
seto -711(%rsp)
sets -710(%rsp)
setz -709(%rsp)
setp -708(%rsp)
jl .L1_7
jmp .L2_7
.L1_7:
movb $1, -707(%rsp)
.L2_7:
# case 7: addq $4,%rcx from -4: 0: ZF=1 CF=1 PF=1 AF=1; then cmpq %r15,%rcx; jge with r15=0: taken
movq $-4, %rcx
addq $4, %rcx
setc -704(%rsp)
seto -703(%rsp)
sets -702(%rsp)
setz -701(%rsp)
setp -700(%rsp)
movq $0, %r15
cmpq %r15, %rcx
jge .L1_8
jmp .L2_8
.L1_8:
movb $1, -699(%rsp)
.L2_8:
# case 8: addq $2,%rcx from 0x7ffffffffffffffe: OF=1 SF=1; jne taken. Then from -2 to 0: jne not taken (case 9)
movq $0x7ffffffffffffffe, %rcx
addq $2, %rcx
setc -696(%rsp)
seto -695(%rsp)
sets -694(%rsp)
setz -693(%rsp)
setp -692(%rsp)
jne .L1_9
jmp .L2_9
.L1_9:
movb $1, -691(%rsp)
.L2_9:
movq $-2, %rcx
addq $2, %rcx
setc -688(%rsp)
seto -687(%rsp)
sets -686(%rsp)
setz -685(%rsp)
setp -684(%rsp)
jne .L1_10
jmp .L2_10
.L1_10:
movb $1, -683(%rsp)
.L2_10:
# case 10: testq %rdi,(%rax,%rbp,8): row word 2 = 0x8000000000000001, rdi = bit 63: nonzero, SF=1, CF=OF=0; jne taken
movq $0x0000000000000002, %rbx
movq %rbx, -480(%rsp)
movq $0x4000000000000000, %rbx
movq %rbx, -472(%rsp)
movq $0x8000000000000001, %rbx
movq %rbx, -464(%rsp)
leaq -480(%rsp), %rax
movq $2, %rbp
movabsq $-9223372036854775808, %rdi
movl $0, %ebx
cmpl $1, %ebx                  # CF=1 preset: test must clear it
testq %rdi, (%rax,%rbp,8)
setc -680(%rsp)
seto -679(%rsp)
sets -678(%rsp)
setz -677(%rsp)
setp -676(%rsp)
jne .L1_11
jmp .L2_11
.L1_11:
movb $1, -675(%rsp)
.L2_11:
# case 11: testq %rdi,(%rax,%rbp,8), rbp=1: 4000.. & 8000.. = 0: ZF=1 PF=1; jne not taken
movq $1, %rbp
testq %rdi, (%rax,%rbp,8)
setc -672(%rsp)
seto -671(%rsp)
sets -670(%rsp)
setz -669(%rsp)
setp -668(%rsp)
jne .L1_12
jmp .L2_12
.L1_12:
movb $1, -667(%rsp)
.L2_12:
# case 12: testq $1,%rcx with rcx=-3 (odd): ZF=0; je not taken. testq $1,%rdx with rdx=0x...fe: ZF=1; je taken (case 13)
movq $-3, %rcx
testq $1, %rcx
setc -664(%rsp)
seto -663(%rsp)
sets -662(%rsp)
setz -661(%rsp)
setp -660(%rsp)
je .L1_13
jmp .L2_13
.L1_13:
movb $1, -659(%rsp)
.L2_13:
movq $0xfffffffffffffffe, %rdx
testq $1, %rdx
setc -656(%rsp)
seto -655(%rsp)
sets -654(%rsp)
setz -653(%rsp)
setp -652(%rsp)
je .L1_14
jmp .L2_14
.L1_14:
movb $1, -651(%rsp)
.L2_14:
# case 14: s1 = 0: decq %rax -> ff..ff (CF preset 0 stays 0); cmpq %r13,%rax with r13 = w-1 = 0x0f: ff..ff <u 0f false; jb not taken
movq $0, %rax
movq $0x0f, %r13
movl $0, %ebx
cmpl $0, %ebx                  # CF=0 preset
decq %rax
setc -648(%rsp)
seto -647(%rsp)
sets -646(%rsp)
setz -645(%rsp)
setp -644(%rsp)
cmpq %r13, %rax
setc -640(%rsp)
seto -639(%rsp)
sets -638(%rsp)
setz -637(%rsp)
setp -636(%rsp)
jb .L1_15
jmp .L2_15
.L1_15:
movb $1, -635(%rsp)
.L2_15:
# case 15: s1 = 4 (w = 0x10): decq -> 3 (CF preset 1 stays 1); cmpq %r13,%rax: 3 <u 0f: CF=1; jb taken
movq $4, %rax
movl $0, %ebx
cmpl $1, %ebx                  # CF=1 preset
decq %rax
setc -632(%rsp)
seto -631(%rsp)
sets -630(%rsp)
setz -629(%rsp)
setp -628(%rsp)
cmpq %r13, %rax
setc -624(%rsp)
seto -623(%rsp)
sets -622(%rsp)
setz -621(%rsp)
setp -620(%rsp)
jb .L1_16
jmp .L2_16
.L1_16:
movb $1, -619(%rsp)
.L2_16:
# case 16: s1 = w = 0x10: decq -> 0x0f; cmpq: 0f - 0f = 0: ZF=1 CF=0; jb not taken
movq $0x10, %rax
decq %rax
cmpq %r13, %rax
setc -616(%rsp)
seto -615(%rsp)
sets -614(%rsp)
setz -613(%rsp)
setp -612(%rsp)
jb .L1_17
jmp .L2_17
.L1_17:
movb $1, -611(%rsp)
.L2_17:
# case 17: decq from 0x8000000000000000: OF=1; testq %rax,%rax; js not taken (7fff..); then jns taken
movq $0x8000000000000000, %rax
decq %rax
seto -608(%rsp)
testq %rax, %rax
sets -607(%rsp)
js .L1_18
movb $1, -606(%rsp)
.L1_18:
jns .L2_18
jmp .L3_18
.L2_18:
movb $1, -605(%rsp)
.L3_18:
# read back the slots
movq -760(%rsp), %rax
movq -752(%rsp), %rbx
movq -744(%rsp), %rcx
movq -736(%rsp), %rdx
movq -728(%rsp), %rsi
movq -720(%rsp), %rdi
movq -712(%rsp), %rbp
movq -704(%rsp), %r8
movq -696(%rsp), %r9
movq -688(%rsp), %r10
movq -680(%rsp), %r11
movq -672(%rsp), %r12
movq -664(%rsp), %r13
movq -656(%rsp), %r14
movq -648(%rsp), %r15
# all 20 slots [rsp-760, rsp-600) also go to ymm0..ymm4 (compared by the harness), 4 slots each
vmovdqu -760(%rsp), %ymm0
vmovdqu -728(%rsp), %ymm1
vmovdqu -696(%rsp), %ymm2
vmovdqu -664(%rsp), %ymm3
vmovdqu -632(%rsp), %ymm4
# last: cmpq with every flag defined, compared directly by the harness: 0x10 - 0x1f: CF=1 SF=1 AF=1 PF (ff-0f=f1: 5 ones -> 0)
movq $0x10, %rax
movq $0x1f, %r13
cmpq %r13, %rax

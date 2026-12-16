# movdqu xmm,mem[r64+r64*4] store (sparse it9 0x40f0cc: movdqu %xmm0,(%rbx,%rax,4))
movq $0x1111111122222222, %rcx
movq %rcx, -48(%rsp)
movq $0x3333333344444444, %rcx
movq %rcx, -40(%rsp)
movdqu -48(%rsp), %xmm0
leaq -96(%rsp), %rbx
movq $3, %rax
movdqu %xmm0, (%rbx,%rax,4)     # writes -84(%rsp)..-69(%rsp)
movq -84(%rsp), %r8
movq -76(%rsp), %r9
movq $5, %rax
movdqu %xmm0, (%rbx,%rax,4)     # unaligned, overlapping: -76..-61
movq -76(%rsp), %r10
movq -84(%rsp), %r11

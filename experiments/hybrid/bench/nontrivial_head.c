/* Stand-alone refine_nontrivial for the hand-written assembly draft. */
typedef unsigned long setword;
typedef setword set;
typedef setword graph;
#define MASH(l,i) ((((l) ^ 065435) + (i)) & 077777)
#define BIT(i) (0x8000000000000000UL >> (i))
#define SETWD(pos) ((pos)>>6)
#define SETBT(pos) ((pos)&0x3F)
#define ADDELEMENT(s,pos) ((s)[SETWD(pos)] |= BIT(SETBT(pos)))
#define DELELEMENT(s,pos) ((s)[SETWD(pos)] &= ~BIT(SETBT(pos)))
#define ISELEMENT(s,pos) (((s)[SETWD(pos)] & BIT(SETBT(pos))) != 0)
#define GRAPHROW(g,v,m) ((set*)(g) + (m)*(unsigned long)(v))
#define POPCOUNT(x) __builtin_popcountl(x)

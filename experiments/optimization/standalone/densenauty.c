/* Dense harness adapter for the standalone assembly search. */
#include <stddef.h>
#include <stdlib.h>

#include "nauty.h"
#include "policy.h"

_Static_assert(WORDSIZE == 64 && sizeof(setword) == sizeof(uint64_t),
               "assembly uses 64-bit setwords");
_Static_assert(offsetof(struct nv_policy, badleaves) == P_BADLEAVES &&
               offsetof(struct nv_policy, stabvertex) == P_STABVERTEX &&
               offsetof(struct nv_policy, canupdates) == P_CANUPDATES &&
               sizeof(((struct nv_policy *)0)->canupdates) == sizeof(((statsblk *)0)->canupdates),
               "assembly policy layout");
_Static_assert(offsetof(struct nv_search, before_child) == 128,
               "assembly search layout");

/* Used as the dispatch identity in DEFAULTOPTIONS_GRAPH. */
dispatchvec dispatch_graph = {0};

static void *allocate(size_t count, size_t size)
{
    void *result = malloc(count * size);
    if (result == NULL) exit(EXIT_FAILURE);
    return result;
}

static void finish(struct nv_search *search, const struct nv_node *node)
{
    if (node->first && node->target_size != 0) {
        struct nv_policy *policy = search->policy;
        MULTIPLY(policy->grpsize1, policy->grpsize2, node->index);
    }
    nv_policy_finish(search, node);
}

void densenauty(graph *g, int *lab, int *ptn, int *orbits,
                optionblk *options, statsblk *stats, int m, int n, graph *canong)
{
    *stats = (statsblk){0};
    if (options->dispatch != &dispatch_graph || options->getcanon != TRUE ||
        options->defaultptn || options->writeautoms || options->writemarkers ||
        options->userrefproc || options->userlevelproc || options->usernodeproc ||
        options->usercanonproc || options->invarproc || options->schreier) {
        stats->errstatus = NAUABORTED;
        return;
    }
    if (n <= 0 || n > NAUTY_INFINITY - 2 || m != SETWORDSNEEDED(n)) {
        stats->errstatus = NTOOBIG;
        return;
    }
    if (canong == NULL) {
        stats->errstatus = CANONGNIL;
        return;
    }

    int digraph = options->digraph != FALSE;
    for (int i = 0; !digraph && i < n; ++i)
        digraph = ISELEMENT(GRAPHROW(g, i, m), i);

    size_t work_words = (size_t)1000 * m;
    struct nv_policy p = {
        .firstlab = allocate(n, sizeof(int)),
        .canonlab = allocate(n, sizeof(int)),
        .firstcode = allocate((size_t)n + 2, sizeof(int)),
        .canoncode = allocate((size_t)n + 2, sizeof(int)),
        .firsttc = allocate((size_t)n + 2, sizeof(int)),
        .perm = allocate(n, sizeof(int)),
        .seen = allocate(n, sizeof(int)),
        .canong = canong,
        .workspace = allocate(work_words, sizeof(uint64_t)),
        .emit = options->userautomproc,
        .eqcanon = -1,
        .noncheap = 1,
        .orbits = n,
        .grpsize1 = 1.0
    };
    for (int i = 0; i < n + 2; ++i) p.firsttc[i] = -1;
    p.worknext = p.workspace;
    p.workend = p.workspace + work_words;

    struct nv_search search = {
        .graph = g,
        .lab = lab,
        .ptn = ptn,
        .active = allocate(m, sizeof(uint64_t)),
        .count = allocate(n, sizeof(int)),
        .fixed = allocate(m, sizeof(uint64_t)),
        .orbits = orbits,
        .policy = &p,
        .n = n,
        .m = m,
        .tc_level = digraph ? 0 : options->tc_level,
        .digraph = digraph,
        .before_target = nv_policy_before_target,
        .process = nv_policy_process,
        .after_child = nv_policy_after_child,
        .finish = finish,
        .before_child = nv_policy_before_child
    };

    int cells = 0;
    ptn[n - 1] = 0;
    ADDELEMENT(search.active, 0);
    for (int i = 0; i < n; ++i) {
        orbits[i] = i;
        if (ptn[i] != 0) {
            ptn[i] = NAUTY_INFINITY;
        } else {
            ++cells;
            if (i + 1 < n) ADDELEMENT(search.active, i + 1);
        }
    }

    nv_firstpathnode(&search, 1, cells);

    for (int i = 0; i < n; ++i) lab[i] = p.canonlab[i];
    stats->grpsize1 = p.grpsize1;
    stats->grpsize2 = p.grpsize2;
    stats->numorbits = p.orbits;
    stats->numgenerators = p.generators;
    stats->numnodes = search.nodes;
    stats->numbadleaves = p.badleaves;
    stats->maxlevel = p.maxlevel;
    stats->tctotal = search.targets;
    stats->canupdates = p.canupdates;

    free(search.fixed);
    free(search.count);
    free(search.active);
    free(p.workspace);
    free(p.seen);
    free(p.perm);
    free(p.firsttc);
    free(p.canoncode);
    free(p.firstcode);
    free(p.canonlab);
    free(p.firstlab);
}

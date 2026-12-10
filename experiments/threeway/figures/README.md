# Three-way search results

![Search-time cactus curves for the two corpora](cactus.svg)

Each point is one graph’s median prepared-search time. Curves show each entrant’s own sorted times. The legend counts graphs with all 12 measurements.

[Machine-readable results](summary.json) · [Local observations](../results/samples.csv) · [Published observations](../published/samples.csv)

| Corpus | Complete native pairs | nauty / candidate, geometric mean | 95% repetition interval | Median ratio | Ratio of summed times | HexGraphIso / nauty, geometric mean (pairs) |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| Local | 150 | 1.0234× | 1.0221–1.0253× | 1.0096× | 1.1105× | 24.34× (150) |
| Published | 64 | 1.0265× | 1.0240–1.0307× | 1.0155× | 1.0047× | 16.97× (64) |
| Replication | 150 | 1.0236× | 1.0224–1.0253× | 1.0091× | 1.1074× | 24.34× (150) |

Timing the identical native executable under two labels on the same 150 local graphs gave 1.0000× (95% repetition interval 0.9985–1.0015×).

![Paired nauty and candidate times by family](paired.svg)

A ratio above one favors the assembly candidate. Each graph receives equal weight in its family geometric mean. Summed times give greater weight to longer searches. The intervals reflect sampling noise on this host.

## Proof coverage

The exact optimized executable matches the ELF digest in the Kraken proof receipt. The checked scope covers the linked assembly leaf and its complete undirected automorphism-test caller. Whole-program refinement of the optimized search remains open. [Proof receipt](../proof.json) · [Protocol and proof boundary](../README.md)

type: claim
title: ALNS on exact longest-path insertion: regret-2, block relocation, critical-gap destroy
tags: alns, insertion, regret

Draft under self-test. An ALNS whose insertion probes use the pairwise-lag longest-path form of the cost
(start = longest path; inserting x at p costs max(M, head_p(x) + tail_p(x))), with regret-2 repair, a block
relocation operator (exact for a block of several txns via heads/tails inside the block), destroy around the
largest start gap of the critical path, adaptive operator weights and annealing acceptance on makespan plus a
small sum-of-ends term.

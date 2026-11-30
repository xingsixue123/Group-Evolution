type: claim
title: ALNS with regret-2 insertion plus block relocation; faster vectorised probe
tags: alns, insertion, regret

Draft under self-test. Changes relative to P0004 (the pool's best): the insertion probe keeps the per-key
latest-access and latest-write times in one array (one gather and one scatter per step, about 35% faster),
a fifth operator relocates a block of 2..q consecutive transactions as a unit to its best position (all
positions evaluated at once), and the time rule gives larger workloads more time (80 s + 0.19 s per key
operation, total at most 560 s).

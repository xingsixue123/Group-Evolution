# Novelty: follow-up search (2026-11-05)

**Question.** Was it known before 2026-11-05 that adversarial multi-armed bandits, with one arm pull per round and polylog(nT) bits of memory, achieve Õ(√(nT)) expected regret against an oblivious adversary?

**Answer so far.** Nothing found. This follow-up was run independently of `literature.json`, with different queries and sources, and finds nothing either.

## What was searched

**arXiv API keyword searches.** Results were sorted by submission date, and every 2026 entry was read by title. The queries:
- `bandit ∧ memory ∧ regret`
- `"bounded memory" ∧ bandit`
- `streaming ∧ bandit`
- `"limited memory" ∧ bandit`
- `memory ∧ experts ∧ regret`

Abstracts were read for every candidate. None is about one-pull adversarial bandits with bounded memory:

| arXiv | What it is |
|---|---|
| 2606.08977 (ICML 2026; Braverman, Wang, Wang, Zhou) | Sliding-window streaming MAB: stochastic arms that arrive in a stream; memory is the number of stored arms |
| 2608.07922 | Memory–batch trade-offs for stochastic Lipschitz bandits |
| 2603.13742 | Space and adaptivity constraints in stochastic bandits |
| 2610.08745 | Linear bandits with sliding-window action constraints; memory is not the resource |
| 2610.02440 | Contextual bandits with quantized representations; empirical |
| 2610.32740 | Strongly adaptive online convex optimization with movement costs |

**arXiv author feeds for 2026.** 16 authors were covered:
- Woodruff, S. Zhou, Braverman, C. Wang, L. Wang;
- Brukhim, Cesa-Bianchi, Ciliberto;
- B. Peng, A. Rubinstein;
- X. Xu, Q. Zhao;
- Srinivas, Garg, F. Zhang, Aamand.

Besides the two known 2026 papers (arXiv 2601.03533 and 2603.00803), none has a paper on memory-bounded single-query bandits.

**Citations (OpenAlex).** 2601.03533 has one citing work, which is unrelated. 2603.00803 has none. Peng–Rubinstein 2303.01673 has no 2026 citing works in OpenAlex. `literature.json` used Semantic Scholar and found 5 papers citing 2601.03533, none relevant.

**Accepted-paper lists** (read by a fetch agent):

| Venue | Status |
|---|---|
| STOC 2026, FOCS 2026, COLT 2026, ICML 2026 | Full lists read. No matching title. The only close title, the ICML paper above, is about stochastic arms |
| SODA 2027 | Not reachable: SIAM returned HTTP 403, and DBLP was blocked |
| NeurIPS 2026 | Not reachable: the page is rendered by JavaScript, and the schedule is over the fetch size limit |
| ALT 2027 | No list published yet |

## Remaining gaps

- The SODA 2027 and NeurIPS 2026 lists. Most theory papers at these venues are also on arXiv, which was searched.
- Google Scholar and DBLP, which blocked automated access.
- Concurrent, unpublished work.

The expert, or another expert in streaming and online learning, is the best remaining check.

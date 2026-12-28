# Erdős Problem 902: Probabilistic Upper Bound on Schütte Tournaments

## Overview & Original Problem
A tournament $G$ has Schütte's property $S_n$ if every set $E$ of $n$ vertices is dominated by some vertex $x \notin E$ (meaning $x \to e$ for every $e \in E$). Let $f(n)$ be the minimum number of vertices of a tournament with property $S_n$. Erdős Problem 902 asks to estimate $f(n)$ asymptotically; Erdős (1963) proved
$$2^{n+1} - 1 \le f(n) \ll n^2 2^n,$$
specifically showing that $\limsup_{n \to \infty} f(n) 2^{-n} n^{-2} \le \log 2$.

## Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/056f89f594851aeec2851ae99654f0fc7237f683/FormalConjectures/ErdosProblems/902.lean) (commit `056f89f594851aeec2851ae99654f0fc7237f683`), with `Digraph.IsTournament` copied verbatim from `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`:
- `Erdos902.erdos_902.variants.erdos_upper`

- **Scope**: Full proof of `Erdos902.erdos_902.variants.erdos_upper`. Strictly 0 `sorry`, 0 errors, and 0 warnings in `Solution.lean` (using only `propext`, `Classical.choice`, `Quot.sound`); `Challenge.lean` intentionally retains the `sorry` placeholder for Comparator statement verification.
- **Conditionality**: Unconditional.

## Mathematical Sources & Existing Formalizations
- **Original Proof**: P. Erdős, *On a problem in graph theory*, Math. Gaz. 47 (1963), 220–223, inequality (2).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/902.lean` (commit `056f89f594851aeec2851ae99654f0fc7237f683`).
- **Existing Lean Formalizations**: `PALOMAR-2026-12-25-000197` (`liuhua3251/erdos-902-schutte-tournaments`) formalizes `erdos_902.variants.erdos_lower` and `erdos_902.variants.f_two`, and open PR #7596 links proofs for `f_two`, `erdos_lower`, `szekeres_f_three`, and `szekeres_lower`. None of these covers `Erdos902.erdos_902.variants.erdos_upper`.

## Proof Strategy
The proof in `Solution.lean` formalizes Erdős's (1963) probabilistic method purely via finite counting over all tournaments on `Fin m`, encoded as Boolean orientations of canonical pairs `(i, j)` with `i < j`:
1. **`card_bad_tournaments`**: For a fixed `n`-element subset `E : Finset (Fin m)`, splitting edges into cross edges (`crossEdgeSet E`, of size `(m - n) * n`) and non-cross edges yields the exact count `2^|Out| * (2^n - 1)^(m - n)` of tournaments in which no `x ∉ E` dominates all of `E`.
2. **`f_le_of_union_bound`**: Applying the union bound over all `m.choose n` subsets of size `n`, if `(m.choose n : ℝ) * (1 - 2⁻¹ ^ n) ^ (m - n) < 1`, then some tournament on `Fin m` satisfies `HasPropertyS _ n`, giving `f n ≤ m`.
3. **`erdos_902.variants.erdos_upper`**: Setting `m = ⌊(log 2 + ε) * n² * 2ⁿ⌋₊` and applying `m.choose n ≤ m^n` and `1 - x ≤ exp (-x)` reduces the bound to showing `n log m - (m - n) 2⁻ⁿ < 0` eventually, which follows from `log n / n → 0`.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).

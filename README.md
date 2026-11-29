# Collatz

Classical Collatz results, formalized and machine-checked in Lean 4 with Mathlib.

The main results live in [`Collatz.lean`](Collatz.lean), with Terras's density
theorem in [`Collatz/Terras.lean`](Collatz/Terras.lean), the stopping-time
distribution in
[`Collatz/TerrasDistribution.lean`](Collatz/TerrasDistribution.lean), and the
2-adic conjugacy (work in progress) in
[`Collatz/TwoAdic.lean`](Collatz/TwoAdic.lean). All theorems in Parts 1-4 depend
only on the standard axioms `[propext, Classical.choice, Quot.sound]` - no `sorry`.

## Contents

**Part 1 - Compressed Collatz map and the parity-vector bijection.**
The compressed map `C(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`, and the
parity vector of its first `m` iterates.

- `C_mod_step` - congruence mod `2^(k+1)` steps down to congruence mod `2^k`.
- `C_iter_parity_eq` - congruence mod `2^m` determines the parity at each step `i < m`.
- `parityVec_bijective` - the parity-vector map `ZMod (2^m) → (Fin m → Bool)` is bijective.

**Part 1B - Terras's affine formula.**

- `oddCount` - number of odd iterates among the first `m` steps from `r`.
- `C_iter_affine` - `C^m(2^m * q + r) = 3^(oddCount m r) * q + C^m(r)` (Terras, 1976).
- `terras_contraction` - if `3^(oddCount m r) < 2^m`, the iterate contracts for large enough `q`.

**Part 2 - Accelerated Syracuse map and the trailing-ones lemma.**
With `T(n) = (3n+1) / 2^(v2(3n+1))`:

- `trailing_ones_iter` - for `n = 2^m * q - 1` with `q` odd, `T^j(n) = 2^(m-j) * 3^j * q - 1` for `j ≤ m - 1`.
- `trailing_ones_exit` - at step `m`, `v2(3 * T^(m-1)(n) + 1) ≥ 2` and `T^m(n) = (3^m * q - 1) / 2^(v2(3^m * q - 1))`.

**Part 3 - Terras's stopping-time density theorem** ([`Collatz/Terras.lean`](Collatz/Terras.lean)).
The set of positive integers with finite stopping time has natural density 1 (Terras, 1976).

- `parityVec_bijective` - the `k`-step parity-vector map on `Fin (2^k)` is bijective (transferred from Part 1).
- `card_residues_with_oddSteps` - exactly `Nat.choose k c` residues below `2^k` have `c` odd steps.
- `affine_drop_implies_stopping` - if `3^(oddSteps k r) < 2^k` and `8^k ≤ n`, then `n` has finite stopping time.
- `contracting_parity_density_tendsto_one` - the proportion of contracting parity vectors tends to 1.
- `terras_density_theorem` - the set `{n | HasFiniteStoppingTime n}` has natural density 1.

**Part 4 - Stopping-time distribution** ([`Collatz/TerrasDistribution.lean`](Collatz/TerrasDistribution.lean)).
For each fixed `k`, the exact density of the numbers whose `k`-th iterate drops.

- `drop_iff_of_large` - past the threshold `8^k`, `T^[k] n < n` iff the residue mod `2^k` is contracting.
- `drop_density` - the set `{n | T^[k] n < n}` has natural density `contractingCount k / 2^k`.
- `drop_density_tendsto_one` - the per-`k` densities tend to 1 (already proved as `contracting_parity_density_tendsto_one`).

**Part 5 - The 2-adic Collatz conjugacy** ([`Collatz/TwoAdic.lean`](Collatz/TwoAdic.lean)).
The parity sequence gives a homeomorphism `ℤ_[2] ≃ₜ (ℕ → Bool)` under which the Collatz map becomes the shift map.

- `paritySeq_eq_parityVec` - the first `m` bits of the 2-adic parity sequence are the finite parity vector of `x mod 2^m`.
- `paritySeq_bijective` - the parity-sequence map `ℤ_[2] → (ℕ → Bool)` is bijective (inverse limit of the finite bijection in Part 1).
- `paritySeq_T₂` - `paritySeq (T₂ x) = shift (paritySeq x)`: the Collatz map corresponds to the shift.
- `continuous_paritySeq` - the parity-sequence map is continuous (each coordinate is locally constant).
- `exists_homeomorph_paritySeq` - the parity-sequence map is a homeomorphism.

**Part 6 - Tao 2019: distribution of the Syracuse valuation** ([`Collatz/TaoSyracuse.lean`](Collatz/TaoSyracuse.lean)).
First slice of Tao's "Almost all orbits of the Collatz map attain almost bounded values" (arXiv:1909.03562): the `n`-Syracuse valuation of a typical odd `N` behaves like independent geometric random variables. All proved, no `sorry`; `prop_1_9` on [propext, Classical.choice, Quot.sound]. Explicit decay rates: tail `C = 1, c = 1/5`, geometric tail `C = 3, c = 1/5`, Prop 1.9 `C = 5, c = 1/5`.

- `syr_iterate_formula` - `Syr^n(N) = 3^n * 2^(-|a|) * N + F_n(a)` (Tao (1.7)).
- `syrValList_eq_iff_pos` - the valuation is the unique *positive* tuple with `Aff_a(N)` odd (Lemma 2.1, corrected: the naive form without the positivity hypothesis is false — `N = 1`, `n = 2`, `a = [1, 0]` gives `Aff_a(1) = 7` odd while the valuation is `[2, 2]`).
- `count_syrValList` - each positive tuple `a` with `|a| < n'` occurs for exactly `2^(n'-1-|a|)` odd residues mod `2^n'`.
- `syrValList_tail` - only an exponentially small fraction of residues have `|a^(n)(N)| ≥ n'` (Lemma 4.1).
- `prop_1_9` - the valuation is exponentially close in total variation to `Geom(2)^n` (Proposition 1.9).

**Part 7 - Tao 2019: fine-scale mixing of Syracuse offsets** ([`Collatz/TaoMixing.lean`](Collatz/TaoMixing.lean)).
Second slice of Tao's paper: the Syracuse random variable `Syrac(Z/3^nZ)` is near-uniform at fine `3`-adic scales. The §6 machinery is fully proved (12 theorems, no `sorry`) — the Corollary 6.3 / collision pair in the paper's large-`C` form (`C ≥ 10`; the all-`C` form is stronger than the paper and the size estimate fails for small `C`, an all-ones run pushing the offset past `3^n`), and the good-event bound (Tao (6.3)) via the union bound plus `geomChernoffTail`. Proposition 1.17, Proposition 1.14 and Proposition 7.1 now live in `Collatz/TaoFourier.lean` (Slice 3).

- `syracProb` - the distribution of `Syrac(Z/3^nZ)`, as a `∑'` over positive tuples of the geometric weight.
- `osc` - the oscillation `Osc_{m,n}` (Tao (1.27)).
- `syrOffset_injective` - the offset map `F_n` is injective on positive tuples (Lemma 6.2).
- `plancherel_osc` - finite Plancherel for the oscillation (Tao (6.10)).
- `syracVal_prefix_injective` - the low-part residues are distinct on the good set (Corollary 6.3).
- `collision_bound` - the Rényi-2 bound for the low part.
- `good_event_compl` - the good event has nearly full probability (Tao (6.3)); proved via the union bound plus `geomChernoffTail`.

**Part 8 - Tao 2019: Fourier decay via the two-dimensional renewal process** ([`Collatz/TaoFourier.lean`](Collatz/TaoFourier.lean), [`Collatz/TaoChernoff.lean`](Collatz/TaoChernoff.lean)).
Third slice of Tao's paper (§7, the hard core): the Fourier decay estimate Proposition 7.1, hence Proposition 1.17, hence Proposition 1.14. Mostly sketch (`sorry`) — proved so far: Lemma 7.2 (white-point cancellation), `geomChernoffTail` (the `Geom(2)` tail bound, C=2, c=1/10, via the MGF/Chernoff route), `geomChernoffLocal` (the `Geom(2)` local bound, C=4, c=1/10, via the exact binomial closed form plus peak/decay), and the angle-step identities `chiVal_step_j` (with the paper's `1 ≤ j` hypothesis — the unhypothesised form is false at `j = 0`) and `chiVal_step_l`, and Lemma 7.6 (the Hold renewal process: total mass 1, mean (4, 16), exponential tail with a leading constant — the unadorned tail bound is false, since Hold always has J + L ≥ 4). The paper's `ε` is fixed at `1/100`; expectations over the renewal process are `∑'`s over exit-truncated Hold paths. Lemma 2.2 is not stated in full generality (its proof is complex analysis); its two consumed `Geom(2)` instances are both proved, and `holdChernoff` (for `Hold` sums) remains.

- `theta` / `isBlack` / `isWhite` - the angle `θ(j, l)` and the black/white points (Tao (7.7)–(7.9)).
- `lemma_7_2` - white-point cancellation, `|f(x, 3)| = cos πθ ≤ exp(-ε²)` (proved, with the helper `chiVal_eq_exp_theta`).
- `lemma_7_4` - the black set is a disjoint union of separated triangles.
- `holdProb` / `lemma_7_6` - the holding time `Hold`, mean `(4, 16)`, exponential tail.
- `lemma_7_7` - first-passage location distribution.
- `Q` / `Q_recursion` / `prop_7_8` / `Q_bound` - the renewal functional and its monotonicity (Tao (7.34)–(7.38)).
- `lemma_7_9` - many triangles imply many white points.
- `lemma_7_10` - large triangles are rarely encountered.
- `prop_7_1` - the §7 key estimate `S_χ(n) ≪ n^-A` (Proposition 7.1).
- `prop_1_17` - Fourier decay `|E e^{-2πiξ·Syrac/3^n}| ≪ n^-A` (Proposition 1.17).
- `prop_1_14` - fine-scale mixing `Osc_{m,n} ≪ m^-A` (Proposition 1.14).

## Building

Requires Lean 4.36.0 and Mathlib `v4.36.0` (pinned in `lake-manifest.json` and `lean-toolchain`).

```bash
lake exe cache get   # fetch precompiled Mathlib oleans
lake env lean Collatz.lean
lake env lean Collatz/Terras.lean
lake env lean Collatz/TerrasDistribution.lean
lake env lean Collatz/TwoAdic.lean  # work in progress: sorry warnings, no errors
lake env lean Collatz/TaoSyracuse.lean
lake env lean Collatz/TaoMixing.lean  # 0 errors, 0 sorry warnings
lake env lean Collatz/TaoChernoff.lean  # 0 errors, 0 sorry warnings
lake env lean Collatz/TaoFourier.lean  # 13 sorry warnings, no errors
```

The files in Parts 1-4 check with no errors and no warnings. A full `lake build` (which is
what CI runs) additionally shows only benign warnings - module-system import
notes and style-linter notes on the frozen files; the build still succeeds. The `#print axioms` commands at
the end of each file report the theorems' axiom dependencies.

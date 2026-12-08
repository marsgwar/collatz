# Collatz

Classical Collatz results, formalized and machine-checked in Lean 4 with Mathlib.

The headline result is a complete formalization of Terence Tao's theorem
"Almost all orbits of the Collatz map attain almost bounded values"
([arXiv:1909.03562](https://arxiv.org/abs/1909.03562), *Forum of Mathematics,
Pi* 10 (2022)): for any `f : ℕ → ℝ` with `f → ∞`, almost all positive integers
`N` (in logarithmic density) have a Collatz orbit attaining a value below
`f(N)` — e.g. below `log log log N`. This is `thm_1_3` in
[`Collatz/TaoMain.lean`](Collatz/TaoMain.lean).

The whole repository — 60,022 lines across 10 files — compiles with **zero
`sorry`**, and every headline theorem depends only on the standard axioms
`[propext, Classical.choice, Quot.sound]`. The Tao formalization was developed
independently, from the paper and Mathlib only, with explicit constants
throughout (the paper's `ε` is fixed at `1/100`, `α = 1001/1000`, and the
decay rates in the early sections are concrete numbers such as `C = 5`,
`c = 1/5`).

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

**Part 6 - Tao 2019, §4: distribution of the Syracuse valuation** ([`Collatz/TaoSyracuse.lean`](Collatz/TaoSyracuse.lean)).
The `n`-Syracuse valuation of a typical odd `N` behaves like independent
geometric random variables. Explicit decay rates: tail `C = 1, c = 1/5`,
geometric tail `C = 3, c = 1/5`, Prop 1.9 `C = 5, c = 1/5`.

- `syr_iterate_formula` - `Syr^n(N) = 3^n * 2^(-|a|) * N + F_n(a)` (Tao (1.7)).
- `syrValList_eq_iff_pos` - the valuation is the unique *positive* tuple with `Aff_a(N)` odd (Lemma 2.1, corrected: the naive form without the positivity hypothesis is false — `N = 1`, `n = 2`, `a = [1, 0]` gives `Aff_a(1) = 7` odd while the valuation is `[2, 2]`).
- `count_syrValList` - each positive tuple `a` with `|a| < n'` occurs for exactly `2^(n'-1-|a|)` odd residues mod `2^n'`.
- `syrValList_tail` - only an exponentially small fraction of residues have `|a^(n)(N)| ≥ n'` (Lemma 4.1).
- `prop_1_9` - the valuation is exponentially close in total variation to `Geom(2)^n` (Proposition 1.9).

**Part 7 - Tao 2019, §6: fine-scale mixing of Syracuse offsets** ([`Collatz/TaoMixing.lean`](Collatz/TaoMixing.lean)).
The Syracuse random variable `Syrac(Z/3^nZ)` is near-uniform at fine `3`-adic
scales. Corollary 6.3 is proved in the paper's large-`C` form (`C ≥ 10`; the
all-`C` form is stronger than the paper and the size estimate fails for small
`C`, an all-ones run pushing the offset past `3^n`).

- `syracProb` - the distribution of `Syrac(Z/3^nZ)`, as a `∑'` over positive tuples of the geometric weight.
- `osc` - the oscillation `Osc_{m,n}` (Tao (1.27)).
- `syrOffset_injective` - the offset map `F_n` is injective on positive tuples (Lemma 6.2).
- `plancherel_osc` - finite Plancherel for the oscillation (Tao (6.10)).
- `syracVal_prefix_injective` - the low-part residues are distinct on the good set (Corollary 6.3).
- `collision_bound` - the Rényi-2 bound for the low part.
- `good_event_compl` - the good event has nearly full probability (Tao (6.3)).

**Part 8 - Tao 2019, §7: Fourier decay via the two-dimensional renewal process** ([`Collatz/TaoFourier.lean`](Collatz/TaoFourier.lean), [`Collatz/TaoChernoff.lean`](Collatz/TaoChernoff.lean)).
The hard core of the paper: the Fourier decay estimate Proposition 7.1, hence
Proposition 1.17, hence Proposition 1.14. The paper's `ε` is fixed at
`1/100`; expectations over the renewal process are `∑'`s over exit-truncated
Hold paths. Lemma 2.2 is not stated in full generality (its proof is complex
analysis); its two consumed `Geom(2)` instances are proved directly
(`geomChernoffTail` with `C = 2, c = 1/10` via the MGF/Chernoff route, and
`geomChernoffLocal` with `C = 4, c = 1/10` via the exact binomial closed form).
At roughly 700 lines of Lean per page of paper, this is by far the largest
file (40,976 lines).

- `theta` / `isBlack` / `isWhite` - the angle `θ(j, l)` and the black/white points (Tao (7.7)–(7.9)).
- `lemma_7_2` - white-point cancellation, `|f(x, 3)| = cos πθ ≤ exp(-ε²)`.
- `lemma_7_4` - the black set is a disjoint union of separated triangles. (Formalized with the triangle family as a `Set`, not a `Finset`: `θ` is periodic in `l`, so no finite family can cover the infinitely repeating black points.)
- `holdProb` / `lemma_7_6` - the holding time `Hold`, mean `(4, 16)`, exponential tail (with a leading constant — the unadorned tail bound is false, since Hold always has `J + L ≥ 4`).
- `lemma_7_7` - first-passage location distribution.
- `Q` / `Q_recursion` / `prop_7_8` / `Q_bound` - the renewal functional and its monotonicity (Tao (7.34)–(7.38)).
- `lemma_7_9` - many triangles imply many white points.
- `lemma_7_10` - large triangles are rarely encountered.
- `prop_7_1` - the §7 key estimate `S_χ(n) ≪ n^-A` (Proposition 7.1).
- `prop_1_17` - Fourier decay `|E e^{-2πiξ·Syrac/3^n}| ≪ n^-A` (Proposition 1.17). (A six-line proof once `prop_7_1` is in hand.)
- `prop_1_14` - fine-scale mixing `Osc_{m,n} ≪ m^-A` (Proposition 1.14), via a telescoping potential-function argument over scales.

**Part 9 - Tao 2019, §5: first-passage stabilization** ([`Collatz/TaoFirstPassage.lean`](Collatz/TaoFirstPassage.lean)).
Proposition 1.11: for log-uniform `N` in `[y, y^α]`, the first passage below
`x` lands in a distribution that is stable (total variation
`O((log x)^{-c})`) as the scale changes, and the orbit almost surely passes
below `x` at all. The proof follows the paper's route (good tuples, orbit
tracking, the stepback map of Proposition 5.2, affine evaluation, Lemma 5.3,
and equation (5.20) from Proposition 1.14), with two corrections to the paper
found along the way: the final sum in Lemma 5.3's proof is miscomputed
(`∑ 2^{-|b|/2}` grows like `2.414^{m₀}`, not `O(1)`; fixed by tilting), and
the additive strip claim in (5.16) is false as stated (fixed with
multiplicative strips). Neither affects the paper's conclusions.

- `prop_1_11` - first-passage stabilization (Proposition 1.11), both (1.19) and (1.20).
- `prop_5_2` - the stepback map is near-measure-preserving.
- `lemma_5_3` - the normalizing constant `c_N` is `O(1)`.

**Part 10 - Tao 2019, §3 and headline assembly** ([`Collatz/TaoMain.lean`](Collatz/TaoMain.lean)).
Theorem 3.1 by telescoping Proposition 1.11 over scales `x^{α^{-j}}` and
covering `[1, x]` by intervals `[y, y^α]` (each integer lies in at most two
covering intervals, which replaces the paper's harmonic-mass summation); the
Collatz (as opposed to Syracuse) statement follows from
`colMin N ≤ syrMin (oddPart N)` plus a harmonic fiber bound
(`∑_{oddPart N = M} 1/N ≤ 2/M`). "Almost all" is formalized in the paper's
equivalent form: log-uniform probability over `[1, x]` tends to 1.

- `thm_3_1_syr` / `thm_3_1_col` - `P(min orbit value > N₀) ≤ C (log N₀)^{-c}`, uniformly in `N₀` and `x` (Theorem 3.1).
- `thm_1_6` - almost all odd `N` have `Syr_min(N) < f(N)` for any `f → ∞`.
- `thm_1_3` - almost all `N` have `Col_min(N) < f(N)` for any `f → ∞` (the headline theorem).

## Notes from the formalization

- **Eight sketched statements turned out false or vacuous as first written**
  and had to be restated (each time with a concrete counterexample or a
  uniformity diagnosis): Lemma 2.1 without positivity, Corollary 6.3 for all
  `C`, the angle-step identity at `j = 0`, the Hold tail without a leading
  constant, a first-passage probability that was identically zero, Lemma 7.4
  with a finite triangle family, the `Q` recursion with the gain evaluated at
  the wrong endpoint, and Propositions 7.8/7.3 with the constant `C`
  quantified after `n` and `ξ` (true but empty — the uniformity is the entire
  content).
- **Two errors in the paper's §5** (Lemma 5.3's final sum, the (5.16) strip
  claim) were found by constant-level auditing; both have
  conclusion-preserving fixes, described in Part 9.
- The result does **not** prove the Collatz conjecture: it is a statement
  about almost all orbits, and the method is blind to any single exceptional
  orbit. What it rules out is a positive-log-density set of orbits staying
  large.

## Building

Requires Lean 4.36.0 and Mathlib `v4.36.0` (pinned in `lake-manifest.json` and `lean-toolchain`).

```bash
lake exe cache get   # fetch precompiled Mathlib oleans
lake build           # full build: zero errors, zero sorry warnings
```

Individual files can be checked with e.g. `lake env lean Collatz/TaoMain.lean`.
The `#print axioms` commands report the headline theorems' axiom dependencies;
all are `[propext, Classical.choice, Quot.sound]`.

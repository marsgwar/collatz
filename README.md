# Collatz

Classical results on the Collatz map, formalized and machine-checked in
Lean 4 with Mathlib.

The principal result is a complete formalization of Tao's theorem [1]: for
every $`f : \mathbb{N} \to \mathbb{R}`$ with $`f(N) \to \infty`$ as $`N \to \infty`$,
almost all positive integers $`N`$ — in the sense of logarithmic density —
satisfy $`\mathrm{Col}_{\min}(N) < f(N)`$, where
$`\mathrm{Col}_{\min}(N)`$ is the minimum of the orbit
$`N, \mathrm{Col}(N), \mathrm{Col}^2(N), \ldots`$ and $`\mathrm{Col}(N) = 3N+1`$ for $`N`$ odd and $`\mathrm{Col}(N) = N/2`$ for $`N`$
even. In particular, for almost all $`N`$ the orbit attains a value below
$`\log\log\log N`$. This is `thm_1_3` in
[`Collatz/TaoMain.lean`](Collatz/TaoMain.lean); the quantitative form,
$`\mathbb{P}(\mathrm{Col}_{\min}(\mathrm{Log}[1,x]) > N_0) \ll (\log N_0)^{-c}`$
uniformly in $`N_0 \ge 2`$ and $`x \ge 2`$, is `thm_3_1_col`.

The repository — 60,022 lines in 10 files — compiles with no `sorry`, and
every headline theorem depends only on the standard axioms
`[propext, Classical.choice, Quot.sound]`. The formalization of [1] was
carried out independently, from the paper and Mathlib alone. It is not the
first: an earlier formalization of Theorems 1.3 and 3.1 is
[gotrevor/tao-collatz](https://github.com/gotrevor/tao-collatz) (2026),
which this project did not consult. with all
implied constants made explicit: the paper's $`\varepsilon`$ is fixed at
$`1/100`$, $`\alpha = 1001/1000`$, and the early decay estimates carry concrete
constants (e.g. Proposition 1.9 with $`C = 5`$, $`c = 1/5`$).

[1] T. Tao, *Almost all orbits of the Collatz map attain almost bounded
values*, Forum of Mathematics, Pi **10** (2022), e12;
[arXiv:1909.03562](https://arxiv.org/abs/1909.03562) (numbering follows arXiv v7).

## Contents

**Part 1 - Compressed Collatz map and the parity-vector bijection.**
The compressed map $`C(n) = n/2`$ for $`n`$ even, $`C(n) = (3n+1)/2`$ for $`n`$ odd,
and the parity vector of its first $`m`$ iterates.

- `C_mod_step` - congruence mod $`2^{k+1}`$ steps down to congruence mod $`2^k`$.
- `C_iter_parity_eq` - congruence mod $`2^m`$ determines the parity at each step $`i < m`$.
- `parityVec_bijective` - the parity-vector map $`\mathbb{Z}/2^m\mathbb{Z} \to (\mathrm{Fin}\ m \to \mathrm{Bool})`$ is bijective.

**Part 1B - Terras's affine formula.**

- `oddCount` - number of odd iterates among the first $`m`$ steps from $`r`$.
- `C_iter_affine` - $`C^m(2^m q + r) = 3^{\mathrm{oddCount}\ m\ r} q + C^m(r)`$ (Terras, 1976).
- `terras_contraction` - if $`3^{\mathrm{oddCount}\ m\ r} < 2^m`$, the iterate contracts for large enough $`q`$.

**Part 2 - Accelerated Syracuse map and the trailing-ones lemma.**
With $`T(n) = (3n+1)/2^{v_2(3n+1)}`$:

- `trailing_ones_iter` - for $`n = 2^m q - 1`$ with $`q`$ odd, $`T^j(n) = 2^{m-j} 3^j q - 1`$ for $`j \le m-1`$.
- `trailing_ones_exit` - at step $`m`$, $`v_2(3T^{m-1}(n)+1) \ge 2`$ and $`T^m(n) = (3^m q - 1)/2^{v_2(3^m q - 1)}`$.

**Part 3 - Terras's stopping-time density theorem** ([`Collatz/Terras.lean`](Collatz/Terras.lean)).
The set of positive integers with finite stopping time has natural density 1 (Terras, 1976).

- `parityVec_bijective` - the $`k`$-step parity-vector map on $`\mathrm{Fin}\ (2^k)`$ is bijective (transferred from Part 1).
- `card_residues_with_oddSteps` - exactly $`\binom{k}{c}`$ residues below $`2^k`$ have $`c`$ odd steps.
- `affine_drop_implies_stopping` - if $`3^{\mathrm{oddSteps}\ k\ r} < 2^k`$ and $`8^k \le n`$, then $`n`$ has finite stopping time.
- `contracting_parity_density_tendsto_one` - the proportion of contracting parity vectors tends to 1.
- `terras_density_theorem` - the set $`\{n : \text{HasFiniteStoppingTime}\ n\}`$ has natural density 1.

**Part 4 - Stopping-time distribution** ([`Collatz/TerrasDistribution.lean`](Collatz/TerrasDistribution.lean)).
For each fixed $`k`$, the exact density of the integers whose $`k`$-th iterate drops.

- `drop_iff_of_large` - past the threshold $`8^k`$, $`T^k n < n`$ iff the residue mod $`2^k`$ is contracting.
- `drop_density` - the set $`\{n : T^k n < n\}`$ has natural density $`\mathrm{contractingCount}\ k / 2^k`$.
- `drop_density_tendsto_one` - the per-$`k`$ densities tend to 1.

**Part 5 - The 2-adic Collatz conjugacy** ([`Collatz/TwoAdic.lean`](Collatz/TwoAdic.lean)).
The parity sequence gives a homeomorphism $`\mathbb{Z}_2 \simeq (\mathbb{N} \to \mathrm{Bool})`$ under which the Collatz map becomes the shift.

- `paritySeq_eq_parityVec` - the first $`m`$ bits of the 2-adic parity sequence are the finite parity vector of $`x \bmod 2^m`$.
- `paritySeq_bijective` - the parity-sequence map $`\mathbb{Z}_2 \to (\mathbb{N} \to \mathrm{Bool})`$ is bijective (inverse limit of Part 1).
- `paritySeq_T₂` - $`\mathrm{paritySeq}(T_2 x) = \mathrm{shift}(\mathrm{paritySeq}\ x)`$.
- `continuous_paritySeq` - the parity-sequence map is continuous (each coordinate is locally constant).
- `exists_homeomorph_paritySeq` - the parity-sequence map is a homeomorphism.

**Part 6 - Tao [1], §4: distribution of the Syracuse valuation** ([`Collatz/TaoSyracuse.lean`](Collatz/TaoSyracuse.lean)).
The $`n`$-Syracuse valuation of a typical odd $`N`$ is exponentially close in
total variation to a vector of independent $`\mathrm{Geom}(2)`$ variables.
Explicit constants: tail $`C = 1`$, $`c = 1/5`$; geometric tail $`C = 3`$,
$`c = 1/5`$; Proposition 1.9 with $`C = 5`$, $`c = 1/5`$.

- `syr_iterate_formula` - $`\mathrm{Syr}^n(N) = 3^n 2^{-|a|} N + F_n(a)`$ (equation (1.7) of [1]).
- `syrValList_eq_iff_pos` - the valuation is the unique *positive* tuple $`a`$ with $`\mathrm{Aff}_a(N)`$ odd (Lemma 2.1; positivity is essential — without it the statement is false, e.g. $`N = 1`$, $`n = 2`$, $`a = [1,0]`$ gives $`\mathrm{Aff}_a(1) = 7`$ odd while the valuation is $`[2,2]`$).
- `count_syrValList` - each positive tuple $`a`$ with $`|a| < n'`$ occurs for exactly $`2^{n'-1-|a|}`$ odd residues mod $`2^{n'}`$.
- `syrValList_tail` - only an exponentially small fraction of residues have $`|a^{(n)}(N)| \ge n'`$ (Lemma 4.1).
- `prop_1_9` - Proposition 1.9 of [1].

**Part 7 - Tao [1], §6: fine-scale mixing of Syracuse offsets** ([`Collatz/TaoMixing.lean`](Collatz/TaoMixing.lean)).
The Syracuse random variable $`\mathrm{Syrac}(\mathbb{Z}/3^n\mathbb{Z})`$ is
near-uniform at fine $`3`$-adic scales. Corollary 6.3 is proved in the
large-$`C`$ form of [1] ($`C \ge 10`$); the all-$`C`$ strengthening is false, an
all-ones valuation run pushing the offset past $`3^n`$.

- `syracProb` - the law of $`\mathrm{Syrac}(\mathbb{Z}/3^n\mathbb{Z})`$, as a $`\sum'`$ over positive tuples of the geometric weight.
- `osc` - the oscillation $`\mathrm{Osc}_{m,n}`$ (equation (1.27) of [1]).
- `syrOffset_injective` - the offset map $`F_n`$ is injective on positive tuples (Lemma 6.2).
- `plancherel_osc` - finite Plancherel identity for the oscillation (equation (6.10)).
- `syracVal_prefix_injective` - the low-part residues are distinct on the good set (Corollary 6.3).
- `collision_bound` - the Rényi-2 (collision) bound for the low part.
- `good_event_compl` - the good event has nearly full probability (equation (6.3)).

**Part 8 - Tao [1], §7: Fourier decay via the two-dimensional renewal process** ([`Collatz/TaoFourier.lean`](Collatz/TaoFourier.lean), [`Collatz/TaoChernoff.lean`](Collatz/TaoChernoff.lean)).
The core of [1]: the Fourier decay estimate Proposition 7.1, hence
Proposition 1.17, hence Proposition 1.14. Here $`\varepsilon = 1/100`$ is
fixed, and expectations over the renewal process are $`\sum'`$ over
exit-truncated Hold paths. Lemma 2.2 of [1] is not formalized in full
generality (its proof is complex-analytic); the two consumed
$`\mathrm{Geom}(2)`$ instances are proved directly: `geomChernoffTail`
($`C = 2`$, $`c = 1/10`$, by the moment-generating function) and
`geomChernoffLocal` ($`C = 4`$, $`c = 1/10`$, from the exact binomial closed
form). At roughly 700 lines of Lean per page of [1], this is the largest
component (40,976 lines).

- `theta` / `isBlack` / `isWhite` - the angle $`\theta(j,\ell)`$ and the black/white lattice points (equations (7.7)–(7.9)).
- `lemma_7_2` - white-point cancellation: $`|f(x,3)| = \cos\pi\theta \le e^{-\varepsilon^2}`$.
- `lemma_7_4` - the black set is a disjoint union of separated triangles. (The triangle family is a `Set`, not a `Finset`: $`\theta`$ is periodic in $`\ell`$, so no finite family covers the infinitely recurring black points.)
- `holdProb` / `lemma_7_6` - the holding time $`\mathrm{Hold}`$, of mean $`(4,16)`$, with exponential tail. (A leading constant is necessary: $`J + L \ge 4`$ almost surely, so the unadorned bound fails.)
- `lemma_7_7` - first-passage location distribution for the renewal process.
- `Q` / `Q_recursion` / `prop_7_8` / `Q_bound` - the renewal functional $`Q`$ and its monotonicity (equations (7.34)–(7.38)).
- `lemma_7_9` - many triangles imply many white points.
- `lemma_7_10` - large triangles are rarely encountered.
- `prop_7_1` - $`S_\chi(n) \ll n^{-A}`$ (Proposition 7.1).
- `prop_1_17` - Fourier decay $`|\mathbb{E} e^{-2\pi i \xi \cdot \mathrm{Syrac}/3^n}| \ll n^{-A}`$ (Proposition 1.17); six lines given `prop_7_1`.
- `prop_1_14` - fine-scale mixing $`\mathrm{Osc}_{m,n} \ll m^{-A}`$ (Proposition 1.14), by a telescoping potential-function argument over scales.

**Part 9 - Tao [1], §5: first-passage stabilization** ([`Collatz/TaoFirstPassage.lean`](Collatz/TaoFirstPassage.lean)).
Proposition 1.11: for $`N`$ log-uniform in $`[y, y^\alpha]`$, the first passage
below $`x`$ has a law stable in total variation, $`O((\log x)^{-c})`$, under
change of scale, and passage occurs with probability $`1 - O(x^{-c})`$. The
argument follows [1] — good tuples, orbit tracking, the stepback map
(Proposition 5.2), affine evaluation, Lemma 5.3, and equation (5.20) via
Proposition 1.14 — with two corrections: the closing sum in the proof of
Lemma 5.3 is miscomputed in [1] ($`\sum 2^{-|b|/2}`$ grows like $`2.414^{m_0}`$,
not $`O(1)`$; repaired by exponential tilting), and the additive strip claim
in (5.16) is false as stated (repaired with multiplicative strips). Neither
affects the conclusions of [1].

- `prop_1_11` - Proposition 1.11 of [1], both (1.19) and (1.20).
- `prop_5_2` - the stepback map is near-measure-preserving.
- `lemma_5_3` - the normalizing constant $`c_N`$ is $`O(1)`$.

**Part 10 - Tao [1], §3 and assembly** ([`Collatz/TaoMain.lean`](Collatz/TaoMain.lean)).
Theorem 3.1 is obtained by telescoping Proposition 1.11 over the scales
$`x^{\alpha^{-j}}`$ and covering $`[1,x]`$ by intervals $`[y, y^\alpha]`$; since
each integer lies in at most two covering intervals, the harmonic-mass
summation in [1] is unnecessary. The passage from Syracuse to Collatz uses
$`\mathrm{Col}_{\min}(N) \le \mathrm{Syr}_{\min}(\mathrm{oddPart}\ N)`$ and the
fiber estimate $`\sum 1/N \le 2/M`$, the sum over $`N`$ with $`\mathrm{oddPart}(N) = M`$. "Almost all" is
formalized in the equivalent form of Definition 1.2 of [1]: the log-uniform
probability over $`[1,x]`$ tends to $`1`$ as $`x \to \infty`$.

- `thm_3_1_syr` / `thm_3_1_col` - $`\mathbb{P}(\min\text{-orbit value} > N_0) \le C(\log N_0)^{-c}`$, uniformly in $`N_0, x \ge 2`$ (Theorem 3.1).
- `thm_1_6` - $`\mathrm{Syr}_{\min}(N) < f(N)`$ for almost all odd $`N`$, any $`f \to \infty`$.
- `thm_1_3` - $`\mathrm{Col}_{\min}(N) < f(N)`$ for almost all $`N`$, any $`f \to \infty`$.

## Remarks

- Eight statements, as first transcribed, were false or vacuous and required
  restatement, each diagnosed by a counterexample or a quantifier-order
  defect: Lemma 2.1 without positivity; Corollary 6.3 for all $`C`$; the
  angle-step identity at $`j = 0`$; the Hold tail without a leading constant;
  a first-passage probability defined so as to vanish identically; Lemma 7.4
  with a finite triangle family; the $`Q`$ recursion with the gain evaluated
  at the wrong endpoint; and Propositions 7.8/7.3 with $`C`$ quantified after
  $`n`$ and $`\xi`$ — true, but empty, the uniformity being the entire content.
- Two errors in §5 of [1] (the closing sum of Lemma 5.3; the strip claim in
  (5.16)) were located by auditing the argument at the level of constants;
  both admit conclusion-preserving repairs, as described in Part 9.
- The theorem does not resolve the Collatz conjecture. It excludes a set of
  orbits of positive logarithmic density remaining large, and is silent on
  any individual orbit.

## Building

Requires Lean 4.36.0 and Mathlib `v4.36.0` (pinned in `lake-manifest.json`
and `lean-toolchain`).

```bash
lake exe cache get   # fetch precompiled Mathlib oleans
lake build           # zero errors, zero sorry warnings
```

Individual components may be checked with, e.g.,
`lake env lean Collatz/TaoMain.lean`. The `#print axioms` declarations
report the axiom dependencies of the headline theorems; each is exactly
`[propext, Classical.choice, Quot.sound]`.

import Collatz.TaoSyracuse

open Collatz.TaoSyracuse
open scoped BigOperators

/-!
# Chernoff-type bounds for geometric sums (Tao 2019, Lemma 2.2, specialised)

The paper's Lemma 2.2 is a general `d`-dimensional Chernoff-type local limit
bound for sums of iid random variables, proved by Fourier inversion and
contour shifting. We only ever need two instances of it:

* the one-dimensional case for sums of `Geom(2)` variables (used for the good
  event (6.3) in `Collatz.TaoMixing`, and for the `Geom(4)` first-component
  tails in §7);
* the two-dimensional case for sums of the §7 holding time `Hold` (used for
  Lemma 7.7 in `Collatz.TaoFourier`).

The general `d`-dimensional statement is *not* attempted: its proof is complex
analysis (moment generating functions, contour shifting), and the two
instances above are the only ones the paper actually consumes. Both are
stated here with explicit constants (`∃ C, ∃ c > 0`), in the paper's
envelope form `G_n(y) = exp(-min(y^2/n, |y|))`.

The sums are written in the repo's counting style: a `∑'` over positive
`List ℕ` tuples of the geometric weight `(1/2)^a.sum`, never a measure.
-/

namespace Collatz.TaoChernoff

/-- The paper's Gaussian-exponential envelope `G_n(y) = exp(-min(y^2/n, |y|))`
(2.2): quadratic (Gaussian) decay for `|y| ≤ n`, linear (exponential) decay
beyond. -/
noncomputable def chernoffEnv (n : ℝ) (y : ℝ) : ℝ :=
  Real.exp (-min (y ^ 2 / n) |y|)

/-- Lemma 2.2(i), specialised to `Geom(2)`: the local limit bound for the sum
of `m` iid `Geom(2)` variables. The sum `a.sum` of a positive length-`m`
tuple has mean `2m`; the probability it equals `L` is at most a constant
times the envelope `G_m(c(L - 2m))` over `√m`. -/
theorem geomChernoffLocal :
    ∃ C : ℝ, ∃ c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ L : ℤ,
      (∑' a : List ℕ,
        if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ (a.sum : ℤ) = L
        then (1 / 2 : ℝ) ^ a.sum
        else 0)
        ≤ C * chernoffEnv m (c * ((L : ℝ) - 2 * m)) / Real.sqrt m := by
  sorry

/-- Lemma 2.2(ii), specialised to `Geom(2)`: the tail bound for the sum of
`m` iid `Geom(2)` variables. -/
theorem geomChernoffTail :
    ∃ C : ℝ, ∃ c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ lam : ℝ, 0 ≤ lam →
      (∑' a : List ℕ,
        if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(a.sum : ℝ) - 2 * m| ≥ lam
        then (1 / 2 : ℝ) ^ a.sum
        else 0)
        ≤ C * chernoffEnv m (c * lam) := by
  sorry

end Collatz.TaoChernoff

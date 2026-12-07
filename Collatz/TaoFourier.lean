import Collatz.TaoMixing
import Collatz.TaoChernoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

open Classical
open Collatz.TaoSyracuse
open Collatz.TaoMixing
open Collatz.TaoChernoff
open scoped BigOperators

/-!
# Tao 2019, slice 3: Fourier decay via the two-dimensional renewal process (§7)

All theorems stated, proofs pending (`sorry`). Check with
`lake env lean Collatz/TaoFourier.lean` — 0 errors, only `sorry` warnings.

## What this is

The third slice of Tao's "Almost all orbits of the Collatz map attain almost
bounded values" (arXiv:1909.03562): the Fourier decay estimate
Proposition 7.1, hence Proposition 1.17, hence (with the §6 machinery of
`Collatz.TaoMixing`) Proposition 1.14. This is the hard core of the paper —
roughly 40% of it — and the last block before the §3/§5 first-passage
assembly (Proposition 1.11, Theorem 3.1, Theorem 1.6, Theorem 1.3).

## Paper references (arXiv v7)

- (7.1): the character `χ(x) = e^{-2πiξ(x mod 3^n)/3^n}` for `ξ` not
  divisible by 3. (7.2)/(7.3): Proposition 7.1, `S_χ(n) ≪_A n^{-A}`.
- §7.1: pairing `b_j = a_{2j-1} + a_{2j}` (iid Pascal), the conditional
  expectation `f(x, b)` (7.4), the bound `|S_χ(n)| ≤ E ∏_j |f(...)|` (7.5),
  the angle `θ(j, l)` (7.7)/(7.8), black/white points (7.9),
  Lemma 7.2 (white-point cancellation, `|f(x, 3)| = cos πθ`),
  Proposition 7.3 (the renewal process hits many white points, (7.10)).
- §7.2: Lemma 7.4, the black set is a disjoint union of separated triangles
  (7.11), via the identities `θ(j+1, l) = 9θ(j, l)`,
  `θ(j, l-1) = 2θ(j, l)` (7.13)/(7.14) and the propagation claims (i)–(iii).
- §7.3: the holding time `Hold` (7.25)–(7.27), Lemma 7.6 (mean `(4, 16)`,
  exponential tail, non-degeneracy — so Lemma 2.2 applies to it).
- §7.4: Lemma 7.7 (first-passage location), the functional `Q(j, l)` (7.34)
  and its recursion (7.35), the target bound (7.37), `Q_m` (7.38),
  Proposition 7.8 (monotonicity, (7.40)/(7.41)), Lemma 7.9 (many triangles
  imply many white points, (7.57)), Lemma 7.10 (large triangles are rarely
  encountered).

## Design choices

- The paper's `ε` (a small absolute constant, `0 < ε < 1/100`, "to be chosen
  later") is **fixed at `1/100`** here. Every "for `ε` small enough" step in
  the paper is a concrete numeric check at this value (e.g. Lemma 7.2's
  `cos(πε) ≤ exp(-ε²)` holds at `ε = 1/100`), so fixing it removes a
  parameter with no loss.
- `θ(j, l)` is the signed fractional part of `ξ·3^{2j-2}·2^{-l+1}/3^n`
  (the value of the character's argument in `(-1/2, 1/2]`), defined via
  `signedFract`. Black is `|θ| ≤ ε`. The character identity (7.7) is the
  lemma `chiVal_eq_exp_theta`.
- Everything probabilistic is in the repo's counting style: expectations over
  the renewal process are `∑'`s over finite `List (ℕ × ℕ)` paths of Hold
  draws, weighted by `∏ holdProb`. The `∑'` is over *exit-truncated* paths
  (see `exitsAtEnd`): paths whose points leave the strip `[n/2] × ℤ` exactly
  at the last step. Every infinite renewal path has a unique exit-truncated
  prefix, and all the integrands here depend only on that prefix (after exit
  the gain is 1), so the truncated `∑'` is the honest expectation. (A `∑'`
  over *all* finite lists would diverge: each length-`k` slice has total
  weight 1.)
- `Q` is that path-`∑'` with the white-gain product; its recursion (7.35)
  is a *theorem* (`Q_recursion`), not the definition.
- Lemma 7.4's triangle family is a `Finset`: there are only finitely many
  black points in the strip (the angle is periodic in `l` with period
  `2·3^{n-1}`), hence finitely many triangles.
- The four theorems Proposition 7.1, Proposition 1.17, Proposition 1.14
  (narrow) and Proposition 1.14 are stated *here*, not in
  `Collatz.TaoMixing`: their proofs need the §7 machinery, and
  `TaoMixing` cannot import this file (it would be circular). Their
  statements are byte-identical to the ones removed from `TaoMixing`.
- Lemma 2.2 itself is not stated in full `d`-dimensional generality (its
  proof is complex analysis). Its two consumed instances live elsewhere:
  the `Geom(2)` instance is `geomChernoffLocal`/`geomChernoffTail` in
  `Collatz.TaoChernoff`; the `Hold` instance is `holdChernoff` below.
-/

namespace Collatz.TaoFourier

/-- The paper's `ε`, fixed at `1/100` (see the header: every "for `ε` small
enough" step is a concrete check at this value). -/
noncomputable def fourierEps : ℝ := 1 / 100

/-- Signed fractional part: the unique element of the coset `r + ℤ` lying in
`(-1/2, 1/2]`. -/
noncomputable def signedFract (r : ℚ) : ℚ :=
  if Int.fract r ≤ 1 / 2 then Int.fract r else Int.fract r - 1

/-- `2 ^ k` in `ZMod (3 ^ n)` for `k : ℤ`, via the inverse when `k < 0`
(2 is a unit mod `3 ^ n`). -/
noncomputable def twoZPow (n : ℕ) (k : ℤ) : ZMod (3 ^ n) :=
  if 0 ≤ k then (2 : ZMod (3 ^ n)) ^ k.natAbs
  else (2 : ZMod (3 ^ n))⁻¹ ^ k.natAbs

/-- The character value `χ(3^{2j-2}·2^{-l+1})` (7.7): `χ` is `stdAddChar(-·)`
(the paper's `e^{-2πiξ·/3^n}`), evaluated at the ring element
`ξ·3^{2j-2}·2^{-l+1}` of `ZMod (3^n)`. -/
noncomputable def chiVal (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℂ :=
  ZMod.stdAddChar (-(ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) *
    twoZPow n (-(l - 1)))))

/-- The angle `θ(j, l)` (7.8): the signed fractional part of
`ξ·3^{2j-2}·2^{-l+1}/3^n`. -/
noncomputable def theta (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℚ :=
  signedFract ((((ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) *
    twoZPow n (-(l - 1))))).val : ℚ) / (3 ^ n : ℚ))

/-- (7.7): the character value is `e^{-2πiθ(j,l)}`. -/
theorem chiVal_eq_exp_theta (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    chiVal n ξ j l =
      Complex.exp (-2 * Real.pi * Complex.I * (theta n ξ j l : ℂ)) := by
  set v : ZMod (3 ^ n) :=
    ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1))) with hvdef
  have hNpos : 0 < 3 ^ n := by positivity
  have hNne : ((3 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
  have key : ∃ k : ℤ, (((-v).val : ℚ) / ((3 ^ n : ℕ) : ℚ)) = -(theta n ξ j l) + k := by
    by_cases hv0 : v = 0
    · refine ⟨0, ?_⟩
      have htheta0 : theta n ξ j l = 0 := by
        show signedFract (((ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1)))).val : ℚ) / (3 ^ n : ℚ)) = 0
        rw [← hvdef, hv0]
        have h1 : (((0 : ZMod (3 ^ n)).val : ℚ) / (3 ^ n : ℚ)) = 0 := by simp
        rw [h1]
        unfold signedFract
        rw [Int.fract_zero, ite_eq_left (by norm_num : (0 : ℚ) ≤ 1 / 2)]
      rw [htheta0, hv0]
      simp
    · have hneg : (-v).val = 3 ^ n - v.val := by
        rw [ZMod.neg_val, ite_eq_right hv0]
      have hlt : v.val < 3 ^ n := ZMod.val_lt v
      have htheta : theta n ξ j l = signedFract (((v.val : ℚ)) / (3 ^ n : ℚ)) := by
        unfold theta
        rw [← hvdef]
      rw [htheta]
      by_cases hf : Int.fract (((v.val : ℚ)) / (3 ^ n : ℚ)) ≤ 1 / 2
      · refine ⟨1 - ⌊((v.val : ℚ) / (3 ^ n : ℚ))⌋, ?_⟩
        have hs : signedFract (((v.val : ℚ)) / (3 ^ n : ℚ))
            = Int.fract (((v.val : ℚ)) / (3 ^ n : ℚ)) := by
          unfold signedFract
          rw [ite_eq_left hf]
        rw [hs, hneg]
        have hcast : (((3 ^ n - v.val : ℕ) : ℚ)) = ((3 ^ n : ℕ) : ℚ) - (v.val : ℚ) :=
          Nat.cast_sub hlt.le
        rw [hcast, sub_div, div_self hNne]
        have hff := Int.fract_add_floor (((v.val : ℚ) / (3 ^ n : ℚ)))
        push_cast
        linarith
      · refine ⟨-⌊((v.val : ℚ) / (3 ^ n : ℚ))⌋, ?_⟩
        have hs : signedFract (((v.val : ℚ)) / (3 ^ n : ℚ))
            = Int.fract (((v.val : ℚ)) / (3 ^ n : ℚ)) - 1 := by
          unfold signedFract
          rw [ite_eq_right hf]
        rw [hs, hneg]
        have hcast : (((3 ^ n - v.val : ℕ) : ℚ)) = ((3 ^ n : ℕ) : ℚ) - (v.val : ℚ) :=
          Nat.cast_sub hlt.le
        rw [hcast, sub_div, div_self hNne]
        have hff := Int.fract_add_floor (((v.val : ℚ) / (3 ^ n : ℚ)))
        push_cast
        linarith
  obtain ⟨k, hk⟩ := key
  have hchi : chiVal n ξ j l
      = Complex.exp (2 * Real.pi * Complex.I * (((-v).val : ℂ)) / ((3 ^ n : ℕ) : ℂ)) := by
    rw [chiVal, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← hvdef]
  rw [hchi, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have hkC : (((-v).val : ℂ) / (3 ^ n : ℂ)) = -(theta n ξ j l : ℂ) + (k : ℂ) := by
    have h := congrArg (fun q : ℚ => (q : ℂ)) hk
    push_cast at h
    exact h
  push_cast
  have hfac : 2 * Real.pi * Complex.I * (((-v).val : ℂ)) / (3 ^ n : ℂ)
      = (2 * Real.pi * Complex.I) * (((( -v).val : ℂ) / (3 ^ n : ℂ))) := by ring
  rw [hfac, hkC]
  ring

/-- (7.13): stepping `j` multiplies the angle by 9 (mod `ℤ`), hence the
character value is raised to the 9th power. The `1 ≤ j` hypothesis is the
paper's range and is load-bearing: at `j = 0` the truncated subtraction
`2 * j - 2` is `0` on both sides, so the stated identity is false
(`n = 1, ξ = 1, l = 1` gives both angles `1 / 3`). -/
theorem chiVal_step_j (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) (hj : 1 ≤ j) :
    chiVal n ξ (j + 1) l = (chiVal n ξ j l) ^ 9 := by
  set v : ZMod (3 ^ n) :=
    ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1))) with hvdef
  have h9 : (3 : ZMod (3 ^ n)) ^ (2 * (j + 1) - 2)
      = 9 * (3 : ZMod (3 ^ n)) ^ (2 * j - 2) := by
    have he : 2 * (j + 1) - 2 = (2 * j - 2) + 2 := by omega
    rw [he, pow_add, show (3 : ZMod (3 ^ n)) ^ 2 = 9 by norm_num]
    ring
  have hv : ξ * ((3 : ZMod (3 ^ n)) ^ (2 * (j + 1) - 2) * twoZPow n (-(l - 1)))
      = 9 * v := by
    rw [h9, hvdef]
    ring
  have hneg : -(9 * v) = 9 • (-v) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  unfold chiVal
  rw [hv, hneg, AddChar.map_nsmul_eq_pow, hvdef]

/-- (7.14): stepping `l` down multiplies the angle by 2 (mod `ℤ`), hence the
character value is squared. -/
theorem chiVal_step_l (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    chiVal n ξ j (l - 1) = (chiVal n ξ j l) ^ 2 := by
  -- `twoZPow` steps up by one factor of 2 (2 is a unit mod `3 ^ n`).
  have hsucc : ∀ k : ℤ, twoZPow n (k + 1) = 2 * twoZPow n k := by
    intro k
    have h2unit : IsUnit (2 : ZMod (3 ^ n)) := by
      rw [show (2 : ZMod (3 ^ n)) = ((2 : ℕ) : ZMod (3 ^ n)) by norm_cast]
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.coprime_two_right.mpr (Odd.pow (by decide : Odd 3))).symm
    have h2inv : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ h2unit
    by_cases hk : 0 ≤ k
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1]
      unfold twoZPow
      rw [ite_eq_left (by exact_mod_cast Nat.zero_le (m + 1)),
        ite_eq_left (by exact_mod_cast Nat.zero_le m),
        Int.natAbs_natCast, Int.natAbs_natCast, pow_succ]
      ring
    · by_cases hk1 : k = -1
      · subst hk1
        have e0 : twoZPow n ((-1 : ℤ) + 1) = 1 := by
          have h01 : (-1 : ℤ) + 1 = 0 := by norm_num
          rw [h01]
          unfold twoZPow
          rw [ite_eq_left (le_refl (0 : ℤ))]
          simp
        have e1 : twoZPow n (-1 : ℤ) = (2 : ZMod (3 ^ n))⁻¹ := by
          unfold twoZPow
          rw [ite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1)]
          simp
        rw [e0, e1]
        exact h2inv.symm
      · obtain ⟨m, rfl, hm2⟩ : ∃ m : ℕ, k = -((m : ℤ)) ∧ 2 ≤ m := by
          refine ⟨(-k).toNat, by omega, by omega⟩
        have h1 : (-((m : ℤ)) + 1) = -(((m - 1 : ℕ) : ℤ)) := by
          omega
        rw [h1]
        unfold twoZPow
        rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(((m - 1 : ℕ) : ℤ))),
          ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((m : ℤ)))]
        rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
        have hpow : (2 : ZMod (3 ^ n))⁻¹ ^ m
            = (2 : ZMod (3 ^ n))⁻¹ ^ (m - 1) * (2 : ZMod (3 ^ n))⁻¹ := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [hpow, show (2 : ZMod (3 ^ n)) * ((2 : ZMod (3 ^ n))⁻¹ ^ (m - 1) * (2 : ZMod (3 ^ n))⁻¹)
            = (2 : ZMod (3 ^ n))⁻¹ ^ (m - 1) * ((2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹) by ring,
          h2inv, mul_one]
  set v : ZMod (3 ^ n) :=
    ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1))) with hvdef
  have hv : ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-((l - 1) - 1)))
      = 2 * v := by
    have h1 : (-((l - 1) - 1) : ℤ) = -(l - 1) + 1 := by ring
    rw [h1, hsucc, hvdef]
    ring
  have hneg : -(2 * v) = (-v) + (-v) := by ring
  unfold chiVal
  rw [hv, hneg, AddChar.map_add_eq_mul, hvdef, pow_two]

/-- (7.9): a point is black if `|θ(j, l)| ≤ ε`. -/
def isBlack (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : Prop :=
  |theta n ξ j l| ≤ fourierEps

/-- A point is white if it is not black. -/
def isWhite (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : Prop :=
  ¬ isBlack n ξ j l

/-- A triangle (7.11): points `(j, l)` with `j ≥ j₀`, `l ≤ l₀`, and
`(j - j₀)·log 9 + (l₀ - l)·log 2 ≤ s`. (The `log 9`, `log 2` are natural
logs; the inequality is `9^{j-j₀}·2^{l₀-l} ≤ e^s`.) -/
def triangle (j₀ : ℕ) (l₀ : ℤ) (s : ℝ) : Set (ℕ × ℤ) :=
  {p | j₀ ≤ p.1 ∧ p.2 ≤ l₀ ∧
    ((p.1 : ℝ) - j₀) * Real.log 9 + ((l₀ : ℝ) - p.2) * Real.log 2 ≤ s}

/-- The Pascal (negative binomial) distribution: `P(Pascal = b) = (b-1)/2^b`
for `b ≥ 2`, the distribution of `a₁ + a₂` for iid `Geom(2)` variables. -/
noncomputable def pascalProb (b : ℕ) : ℝ :=
  if 2 ≤ b then ((b : ℝ) - 1) / 2 ^ b else 0

/-- The holding time `Hold` (7.25)–(7.27): `Hold = (j, b_[1,j])` where `j` is
the least index with `b_j = 3`. Its PMF: the first `j - 1` Pascal draws are
all `≠ 3` (and sum to `l - 3`), and the `j`-th draw is 3 (probability
`1/4`). -/
noncomputable def holdProb (j l : ℕ) : ℝ :=
  if 1 ≤ j then
    ∑' bs : List ℕ,
      if bs.length = j - 1 ∧ (∀ b ∈ bs, 2 ≤ b ∧ b ≠ 3) ∧
        (bs.sum : ℤ) = (l : ℤ) - 3
      then ((bs.map pascalProb).prod) * (1 / 4 : ℝ)
      else 0
  else 0

/-- Partial sums of a Hold path, shifted by the starting point `(j, l)`:
the points `(j, l) + v_[1,k]` for `k = 1, …, vs.length`. -/
def pathPoints (j : ℕ) (l : ℤ) (vs : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  ((vs.scanl (fun acc v => (acc.1 + v.1, acc.2 + v.2)) ((0, 0) : ℕ × ℕ)).tail).map
    (fun p => (j + p.1, l + (p.2 : ℤ)))

/-- A Hold path (starting at first coordinate `j`) is exit-truncated: its
points stay inside the strip `[n/2] × ℤ` until the last step, which leaves
it. Every infinite renewal path has a unique exit-truncated prefix. -/
def exitsAtEnd (n : ℕ) (j : ℕ) (vs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ (pathPoints j 0 vs).dropLast, p.1 ≤ n / 2) ∧
    ∃ p, (pathPoints j 0 vs).getLast? = some p ∧ n / 2 < p.1

/-- The white-point gain at a single point, strip-restricted (paper:
`W ⊂ [n/2] × ℤ`): `exp(-ε³)` at white strip points, `1` elsewhere.
(Redefined 2026-12-06 under approved Option A: the original unrestricted
gain made the sketched `Q_recursion` false — seventh false sketch.) -/
noncomputable def whiteGain (n : ℕ) (ξ : ZMod (3 ^ n)) (p : ℕ × ℤ) : ℝ :=
  if p.1 ≤ n / 2 ∧ isWhite n ξ p.1 p.2 then Real.exp (-(fourierEps ^ 3)) else 1

/-- The renewal expectation of a path functional `F`: the `∑'` over
exit-truncated Hold paths, weighted by `∏ holdProb`. -/
noncomputable def renewalExp (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (F : List (ℕ × ℕ) → ℝ) : ℝ :=
  ∑' vs : List (ℕ × ℕ),
    if exitsAtEnd n j vs
    then ((vs.map (fun v => holdProb v.1 v.2)).prod) * F vs
    else 0

/-- The functional `Q(j, l)` (7.34): starting-point gain times the
expected white-gain product over strip points of the renewal process.
The paper's infinite product `E ∏_{k∈ℕ} exp(-ε³1_W((j,l)+v_[1,k]))`
equals this exit-truncated form since gains outside the strip are `1`;
the exiting point contributes factor `1` (it is the `dropLast`
complement). `Q(j, l) = 1` for `j > n / 2`. (Redefined 2026-12-06 under
approved Option A; the original sketch excluded the starting gain and
included the exiting point's, making `Q_recursion` false.) -/
noncomputable def Q (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℝ :=
  whiteGain n ξ (j, l) *
    renewalExp n ξ j l
      (fun vs => ((pathPoints j l vs).dropLast.map (whiteGain n ξ)).prod)

/-- The two-dimensional Chernoff envelope for `Hold` sums (the Lemma 2.2
instance for `Hold`, via Lemma 7.6): `exp(-min((x²+y²)/n, √(x²+y²)))`. -/
noncomputable def chernoffEnv2 (n : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-min ((x ^ 2 + y ^ 2) / n) (Real.sqrt (x ^ 2 + y ^ 2)))

/-! ### Helpers for `lemma_7_6` (total mass, means, exponential tail) -/

/-- `2 * (n+2).choose 2 = (n+2)(n+1)` over ℝ. -/
lemma two_mul_choose_two (n : ℕ) :
    2 * (((n + 2 : ℕ).choose 2 : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_two_right (n + 2))
  rw [h]
  have hdvd : 2 ∣ (n + 2) * (n + 2 - 1) := by
    have hev : Even ((n + 1) * (n + 2)) := Nat.even_mul_succ_self (n + 1)
    rw [mul_comm] at hev
    exact Even.two_dvd hev
  rw [Nat.cast_div hdvd (by norm_num : (2:ℝ) ≠ 0)]
  have e1 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have e2 : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    have hh : n + 2 - 1 = n + 1 := by omega
    rw [hh]; push_cast; ring
  rw [Nat.cast_mul, e1, e2]
  norm_num
  ring

/-- Shifted series: `∑_{b≥2} (b-1) x^b = x^2/(1-x)^2` for `0 < x < 1`. -/
lemma tsum_shift_one (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' b : ℕ, if 2 ≤ b then ((b : ℝ) - 1) * x ^ b else 0) = x ^ 2 / (1 - x) ^ 2 := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hchoose : (∑' n : ℕ, ((n : ℝ) + 1) * x ^ n) = 1 / (1 - x) ^ 2 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    simpa [Nat.choose_one_right] using h
  have hshift : (∑' b : ℕ, if 2 ≤ b then ((b : ℝ) - 1) * x ^ b else 0)
      = ∑' n : ℕ, ((n : ℝ) + 1) * x ^ (n + 2) := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun n : ℕ => ((n : ℝ) + 1) * x ^ (n + 2)) => (p : ℕ) + 2)
    · intro ⟨a, _⟩ ⟨b, _⟩ h
      have h2 : a + 2 = b + 2 := h
      have hab : a = b := by omega
      exact Subtype.ext hab
    · intro b hb
      have hb2 : 2 ≤ b := by
        by_contra hcon
        exact hb (by simp [hcon])
      refine ⟨⟨b - 2, ?_⟩, Nat.sub_add_cancel hb2⟩
      have hx : x ^ (b - 2 + 2) ≠ 0 := pow_ne_zero _ hx0.ne'
      have h1 : ((b - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero h1 hx
    · intro ⟨n, _⟩
      show (if 2 ≤ n + 2 then (((n + 2 : ℕ) : ℝ) - 1) * x ^ (n + 2) else 0)
        = ((n : ℝ) + 1) * x ^ (n + 2)
      rw [ite_eq_left (by omega : 2 ≤ n + 2)]
      congr 1
      push_cast
      ring
  rw [hshift]
  have hmul : (∑' n : ℕ, ((n : ℝ) + 1) * x ^ (n + 2))
      = x ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) * x ^ n := by
    calc (∑' n : ℕ, ((n : ℝ) + 1) * x ^ (n + 2))
        = ∑' n : ℕ, x ^ 2 * (((n : ℝ) + 1) * x ^ n) := by
          apply tsum_congr; intro n; rw [pow_add]; ring
      _ = x ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) * x ^ n := tsum_mul_left
  rw [hmul, hchoose]
  ring

/-- Shifted series: `∑_{b≥2} b(b-1) x^b = 2x^2/(1-x)^3` for `0 < x < 1`. -/
lemma tsum_shift_two (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' b : ℕ, if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * x ^ b else 0)
      = 2 * x ^ 2 / (1 - x) ^ 3 := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hchoose : (∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n) = 2 / (1 - x) ^ 3 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hnorm
    have h2 : (∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n)
        = 2 * ∑' n : ℕ, ((n + 2 : ℕ).choose 2 : ℝ) * x ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← two_mul_choose_two n]
      ring
    rw [h2, h]
    ring
  have hshift : (∑' b : ℕ, if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * x ^ b else 0)
      = ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 2) := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 2)) => (p : ℕ) + 2)
    · intro ⟨a, _⟩ ⟨b, _⟩ h
      have h2 : a + 2 = b + 2 := h
      have hab : a = b := by omega
      exact Subtype.ext hab
    · intro b hb
      have hb2 : 2 ≤ b := by
        by_contra hcon
        exact hb (by simp [hcon])
      refine ⟨⟨b - 2, ?_⟩, Nat.sub_add_cancel hb2⟩
      have hx : x ^ (b - 2 + 2) ≠ 0 := pow_ne_zero _ hx0.ne'
      have h1 : ((b - 2 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have h2 : ((b - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero h1 h2) hx
    · intro ⟨n, _⟩
      show (if 2 ≤ n + 2 then ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * x ^ (n + 2) else 0)
        = ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 2)
      rw [ite_eq_left (by omega : 2 ≤ n + 2)]
      congr 1
      push_cast
      ring
  rw [hshift]
  have hmul : (∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 2))
      = x ^ 2 * ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n := by
    calc (∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 2))
        = ∑' n : ℕ, x ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n) := by
          apply tsum_congr; intro n; rw [pow_add]; ring
      _ = x ^ 2 * ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n := tsum_mul_left
  rw [hmul, hchoose]
  ring

/-- `pascalProb` is nonnegative. -/
lemma pascalProb_nonneg (b : ℕ) : 0 ≤ pascalProb b := by
  unfold pascalProb
  split_ifs with hb
  · have h1 : (0:ℝ) ≤ (b : ℝ) - 1 := by
      have : (2:ℝ) ≤ b := by exact_mod_cast hb
      linarith
    have h2 : (0:ℝ) < (2:ℝ) ^ b := by positivity
    exact div_nonneg h1 h2.le
  · exact le_refl 0

/-- Summability of the shifted `(b-1) x^b` series. -/
lemma summable_shift_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun b : ℕ => if 2 ≤ b then ((b : ℝ) - 1) * x ^ b else 0) := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have hsum : Summable (fun b : ℕ => (b : ℝ) * x ^ b) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    simpa using h
  apply Summable.of_nonneg_of_le (f := fun b : ℕ => (b : ℝ) * x ^ b) _ _ hsum
  · intro b
    split_ifs with hb
    · have : (0:ℝ) ≤ ((b : ℝ) - 1) := by
        have : (2:ℝ) ≤ b := by exact_mod_cast hb
        linarith
      exact mul_nonneg this (pow_nonneg hx0 _)
    · exact le_refl 0
  · intro b
    split_ifs with hb
    · have hx : (0:ℝ) ≤ x ^ b := pow_nonneg hx0 _
      have h1 : ((b : ℝ) - 1) ≤ (b : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h1 hx
    · have : (0:ℝ) ≤ (b : ℝ) * x ^ b := mul_nonneg (by positivity) (pow_nonneg hx0 _)
      exact this

/-- Summability of the shifted `b(b-1) x^b` series. -/
lemma summable_shift_two (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun b : ℕ => if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * x ^ b else 0) := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have hsum : Summable (fun b : ℕ => (b : ℝ) ^ 2 * x ^ b) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hnorm
    simpa using h
  apply Summable.of_nonneg_of_le (f := fun b : ℕ => (b : ℝ) ^ 2 * x ^ b) _ _ hsum
  · intro b
    split_ifs with hb
    · have h1 : (0:ℝ) ≤ (b : ℝ) := by positivity
      have h2 : (0:ℝ) ≤ ((b : ℝ) - 1) := by
        have : (2:ℝ) ≤ b := by exact_mod_cast hb
        linarith
      exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg hx0 _)
    · exact le_refl 0
  · intro b
    split_ifs with hb
    · have hx : (0:ℝ) ≤ x ^ b := pow_nonneg hx0 _
      have h1 : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) ^ 2 := by
        have hb0 : (0:ℝ) ≤ (b : ℝ) := by positivity
        nlinarith [hb0]
      exact mul_le_mul_of_nonneg_right h1 hx
    · have : (0:ℝ) ≤ (b : ℝ) ^ 2 * x ^ b :=
        mul_nonneg (by positivity) (pow_nonneg hx0 _)
      exact this

/-- The conditioned-Pascal weight: `pascalProb b` for `b ≥ 2, b ≠ 3`, else `0`. -/
noncomputable def g76 (b : ℕ) : ℝ := if 2 ≤ b ∧ b ≠ 3 then pascalProb b else 0

/-- `pascalProb` as a shifted series term. -/
lemma pascalProb_eq (b : ℕ) :
    pascalProb b = if 2 ≤ b then ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0 := by
  unfold pascalProb
  split_ifs with hb
  · rw [div_eq_mul_inv, ← inv_pow]
    norm_num
  · rfl

/-- Total mass of `pascalProb`: `∑' b, pascalProb b = 1`. -/
lemma tsum_pascalProb : (∑' b : ℕ, pascalProb b) = 1 := by
  have h := tsum_shift_one (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have heq : (fun b : ℕ => if 2 ≤ b then ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0)
      = pascalProb := by
    funext b
    rw [pascalProb_eq]
  rw [heq] at h
  rw [h]
  norm_num

/-- Summability of `pascalProb`. -/
lemma summable_pascalProb : Summable pascalProb := by
  have h := summable_shift_one (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have heq : (fun b : ℕ => if 2 ≤ b then ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0)
      = pascalProb := by
    funext b
    rw [pascalProb_eq]
  rwa [heq] at h

/-- Point mass summability: a function supported at one point is summable. -/
lemma summable_point (f : ℕ → ℝ) (c : ℕ) :
    Summable (fun b : ℕ => if b = c then f b else 0) := by
  apply summable_of_ne_finset_zero (s := {c})
  intro b hb
  simp only [Finset.mem_singleton] at hb
  exact ite_eq_right hb

/-- `g76 b ≤ pascalProb b` pointwise. -/
lemma g76_le (b : ℕ) : g76 b ≤ pascalProb b := by
  unfold g76
  split_ifs with h
  · exact le_refl _
  · exact pascalProb_nonneg b

/-- `g76` is nonnegative. -/
lemma g76_nonneg (b : ℕ) : 0 ≤ g76 b := by
  unfold g76
  split_ifs with h
  · exact pascalProb_nonneg b
  · exact le_refl 0

/-- Summability of `g76`. -/
lemma summable_g76 : Summable g76 :=
  Summable.of_nonneg_of_le g76_nonneg g76_le summable_pascalProb

/-- Pointwise: `g76 b = pascalProb b` unless `b = 3`, where it is `0`. -/
lemma g76_eq (b : ℕ) :
    g76 b = pascalProb b - (if b = 3 then pascalProb b else 0) := by
  by_cases hb3 : b = 3
  · subst hb3
    unfold g76
    simp
  · have e : g76 b = pascalProb b := by
      by_cases hb2 : 2 ≤ b
      · unfold g76
        rw [ite_eq_left ⟨hb2, hb3⟩]
      · unfold g76
        rw [ite_eq_right (show ¬ (2 ≤ b ∧ b ≠ 3) from fun hcon => hb2 hcon.1)]
        rw [pascalProb_eq, ite_eq_right hb2]
    rw [e, ite_eq_right hb3]
    simp

/-- `∑' b, g76 b = 3/4`: the conditioned Pascal total mass. -/
lemma tsum_g76 : (∑' b : ℕ, g76 b) = 3 / 4 := by
  have hsub : (∑' b : ℕ, g76 b)
      = (∑' b : ℕ, pascalProb b) - (∑' b : ℕ, if b = 3 then pascalProb b else 0) := by
    rw [← Summable.tsum_sub summable_pascalProb (summable_point pascalProb 3)]
    exact tsum_congr g76_eq
  rw [hsub, tsum_pascalProb]
  have h3 : (∑' b : ℕ, if b = 3 then pascalProb b else 0) = 1 / 4 := by
    rw [tsum_eq_single 3]
    · rw [ite_eq_left rfl]
      unfold pascalProb
      norm_num
    · intro b hb
      exact ite_eq_right hb
  rw [h3]
  norm_num

/-- `(b:ℝ) * pascalProb b` as a shifted series term. -/
lemma b_pascalProb_eq (b : ℕ) :
    (b : ℝ) * pascalProb b
      = if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0 := by
  by_cases hb : 2 ≤ b
  · rw [ite_eq_left hb, pascalProb_eq, ite_eq_left hb]
    field_simp
  · rw [pascalProb_eq, ite_eq_right hb, ite_eq_right hb]
    simp

/-- `∑' b, b * pascalProb b = 4`. -/
lemma tsum_b_pascalProb : (∑' b : ℕ, (b : ℝ) * pascalProb b) = 4 := by
  have h := tsum_shift_two (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have heq : (fun b : ℕ => (b : ℝ) * pascalProb b)
      = fun b : ℕ => if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0 :=
    funext b_pascalProb_eq
  rw [heq, h]
  norm_num

/-- Summability of `b * pascalProb b`. -/
lemma summable_b_pascalProb : Summable (fun b : ℕ => (b : ℝ) * pascalProb b) := by
  have h := summable_shift_two (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have heq : (fun b : ℕ => (b : ℝ) * pascalProb b)
      = fun b : ℕ => if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0 :=
    funext b_pascalProb_eq
  rw [heq]
  exact h

/-- `∑' b, b * g76 b = 13/4`: the conditioned Pascal mean. -/
lemma tsum_b_g76 : (∑' b : ℕ, (b : ℝ) * g76 b) = 13 / 4 := by
  have hsum : Summable (fun b : ℕ => (b : ℝ) * g76 b) :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (by positivity) (g76_nonneg b))
      (fun b => mul_le_mul_of_nonneg_left (g76_le b) (by positivity))
      summable_b_pascalProb
  have hpoint : ∀ b : ℕ, (b : ℝ) * g76 b
      = (b : ℝ) * pascalProb b - (if b = 3 then (b : ℝ) * pascalProb b else 0) := by
    intro b
    by_cases hb3 : b = 3
    · subst hb3
      simp [g76]
    · rw [g76_eq b, ite_eq_right hb3, ite_eq_right hb3]
      simp
  have hsub : (∑' b : ℕ, (b : ℝ) * g76 b)
      = (∑' b : ℕ, (b : ℝ) * pascalProb b)
        - (∑' b : ℕ, if b = 3 then (b : ℝ) * pascalProb b else 0) := by
    rw [← Summable.tsum_sub summable_b_pascalProb (summable_point _ 3)]
    exact tsum_congr hpoint
  rw [hsub, tsum_b_pascalProb]
  have h3 : (∑' b : ℕ, if b = 3 then (b : ℝ) * pascalProb b else 0) = 3 / 4 := by
    rw [tsum_eq_single 3]
    · rw [ite_eq_left rfl]
      unfold pascalProb
      norm_num
    · intro b hb
      exact ite_eq_right hb
  rw [h3]
  norm_num

/-- Summability of `b * g76 b`. -/
lemma summable_b_g76 : Summable (fun b : ℕ => (b : ℝ) * g76 b) :=
  Summable.of_nonneg_of_le
    (fun b => mul_nonneg (by positivity) (g76_nonneg b))
    (fun b => mul_le_mul_of_nonneg_left (g76_le b) (by positivity))
    summable_b_pascalProb

/-- `pascalProb b * r^b` as a shifted series term. -/
lemma pascalProb_r_eq (b : ℕ) (r : ℝ) :
    pascalProb b * r ^ b
      = if 2 ≤ b then ((b : ℝ) - 1) * (r / 2) ^ b else 0 := by
  rw [pascalProb_eq]
  by_cases hb : 2 ≤ b
  · rw [ite_eq_left hb, ite_eq_left hb, div_pow, one_pow]
    field_simp
    have h2 : (r / 2) ^ b * 2 ^ b = r ^ b := by
      rw [← mul_pow, div_mul_cancel₀ r (two_ne_zero)]
    rw [mul_assoc, mul_comm ((2:ℝ) ^ b) ((r / 2) ^ b), h2]
  · rw [ite_eq_right hb, ite_eq_right hb]
    simp

/-- Summability of `pascalProb b * r^b` for `0 < r < 2`. -/
lemma summable_pascalProb_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 2) :
    Summable (fun b : ℕ => pascalProb b * r ^ b) := by
  have hx0 : (0:ℝ) < r / 2 := by linarith
  have hx1 : r / 2 < 1 := by linarith
  have h := summable_shift_one (r / 2) hx0.le hx1
  have heq : (fun b : ℕ => pascalProb b * r ^ b)
      = fun b : ℕ => if 2 ≤ b then ((b : ℝ) - 1) * (r / 2) ^ b else 0 :=
    funext (fun b => pascalProb_r_eq b r)
  rw [heq]
  exact h

/-- MGF of the conditioned Pascal: `∑' b, g76 b * r^b = (r/2)^2/(1-r/2)^2 - r^3/4`. -/
lemma tsum_g76_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 2) :
    (∑' b : ℕ, g76 b * r ^ b) = (r / 2) ^ 2 / (1 - r / 2) ^ 2 - r ^ 3 / 4 := by
  have hmain : (∑' b : ℕ, pascalProb b * r ^ b) = (r / 2) ^ 2 / (1 - r / 2) ^ 2 := by
    have h := tsum_shift_one (r / 2) (by linarith) (by linarith)
    have heq : (fun b : ℕ => pascalProb b * r ^ b)
        = fun b : ℕ => if 2 ≤ b then ((b : ℝ) - 1) * (r / 2) ^ b else 0 :=
      funext (fun b => pascalProb_r_eq b r)
    rw [heq, h]
  have hsum : Summable (fun b : ℕ => g76 b * r ^ b) :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (g76_nonneg b) (pow_nonneg hr0.le _))
      (fun b => mul_le_mul_of_nonneg_right (g76_le b) (pow_nonneg hr0.le _))
      (summable_pascalProb_r r hr0 hr1)
  have hpoint : ∀ b : ℕ, g76 b * r ^ b
      = pascalProb b * r ^ b - (if b = 3 then pascalProb b * r ^ b else 0) := by
    intro b
    by_cases hb3 : b = 3
    · subst hb3
      simp [g76]
    · rw [g76_eq b, ite_eq_right hb3, ite_eq_right hb3]
      simp
  have hsub : (∑' b : ℕ, g76 b * r ^ b)
      = (∑' b : ℕ, pascalProb b * r ^ b)
        - (∑' b : ℕ, if b = 3 then pascalProb b * r ^ b else 0) := by
    rw [← Summable.tsum_sub (summable_pascalProb_r r hr0 hr1) (summable_point _ 3)]
    exact tsum_congr hpoint
  rw [hsub, hmain]
  have h3 : (∑' b : ℕ, if b = 3 then pascalProb b * r ^ b else 0) = r ^ 3 / 4 := by
    rw [tsum_eq_single 3]
    · rw [ite_eq_left rfl]
      unfold pascalProb
      norm_num
      ring
    · intro b hb
      exact ite_eq_right hb
  rw [h3]

/-- H1: tsum over fixed-length lists of a product = power of the single tsum. -/
lemma list_tsum_prod (g : ℕ → ℝ) (hgn : ∀ b, 0 ≤ g b) (hg : Summable g) :
    ∀ m : ℕ, Summable (fun bs : List ℕ => if bs.length = m then (bs.map g).prod else 0) ∧
      (∑' bs : List ℕ, (if bs.length = m then (bs.map g).prod else 0))
        = (∑' b : ℕ, g b) ^ m := by
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := {[]})
      intro bs hbs
      simp only [Finset.mem_singleton] at hbs
      by_cases hbl : bs.length = 0
      · exact absurd (List.length_eq_zero_iff.mp hbl) hbs
      · simp [hbl]
    · rw [tsum_eq_single []]
      · simp
      · intro bs hbs
        by_cases hbl : bs.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hbl) hbs
        · simp [hbl]
  | succ m ih =>
    have hgnorm : (fun x : ℕ => ‖g x‖) = g := by
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn x)]
    have hsumG : Summable (fun p : ℕ × List ℕ => g p.1 *
        (if p.2.length = m then (p.2.map g).prod else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun x : ℕ => g x)
        (g := fun bs : List ℕ => if bs.length = m then (bs.map g).prod else 0)
      · rw [hgnorm]
        exact hg
      · have heq : (fun bs : List ℕ => ‖if bs.length = m then (bs.map g).prod else 0‖)
            = (fun bs : List ℕ => if bs.length = m then (bs.map g).prod else 0) := by
          funext bs
          by_cases hb : bs.length = m
          · rw [ite_eq_left hb, Real.norm_eq_abs,
              abs_of_nonneg (List.prod_nonneg (fun x hx => by
                simp only [List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact hgn y))]
          · rw [ite_eq_right hb, norm_zero]
        rw [heq]
        exact ih.1
    have hi : Function.Injective
        (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) => p.1.1 :: p.1.2) := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ h
      dsimp only at h
      injection h with h1 h2
      exact Subtype.ext (Prod.ext h1 h2)
    have hf : Function.support (fun a : List ℕ => if a.length = m + 1 then (a.map g).prod else 0) ⊆
        Set.range (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) => p.1.1 :: p.1.2) := by
      intro a ha
      have hne : (if a.length = m + 1 then (a.map g).prod else 0) ≠ 0 := ha
      by_cases hlen : a.length = m + 1
      · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
          cases a with
          | nil => simp at hlen
          | cons x b => exact ⟨x, b, rfl⟩
        have hb : b.length = m := by
          have h2 : (x :: b).length = m + 1 := hlen
          simpa using h2
        have hprod : g x * (b.map g).prod ≠ 0 := by
          have h2 : ((x :: b).map g).prod ≠ 0 := by
            rw [ite_eq_left hlen] at hne
            exact hne
          simpa [List.map_cons, List.prod_cons] using h2
        have hGne : g x *
            (if b.length = m then (b.map g).prod else 0) ≠ 0 := by
          rw [ite_eq_left hb]
          exact hprod
        exact ⟨⟨(x, b), hGne⟩, rfl⟩
      · exact absurd (ite_eq_right hlen) hne
    have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)),
        (if ((fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) => p.1.1 :: p.1.2) x).length = m + 1
          then ((fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) => p.1.1 :: p.1.2) x).map g |>.prod else 0)
        = g x.1.1 *
          (if x.1.2.length = m then (x.1.2.map g).prod else 0) := by
      intro ⟨p, hp⟩
      have hpne : g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0) ≠ 0 := hp
      have hplen : p.2.length = m := by
        by_contra hcon
        apply hpne
        rw [ite_eq_right hcon, mul_zero]
      show (if (p.1 :: p.2).length = m + 1 then ((p.1 :: p.2).map g).prod else 0) =
        g p.1 * (if p.2.length = m then (p.2.map g).prod else 0)
      rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.map_cons, List.prod_cons]
    have hval : (∑' a : List ℕ, (if a.length = m + 1 then (a.map g).prod else 0))
        = ∑' p : ℕ × List ℕ, (g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) :=
      tsum_eq_tsum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) => p.1.1 :: p.1.2) hi hf hfg
    have hsumF : Summable (fun a : List ℕ => if a.length = m + 1 then (a.map g).prod else 0) := by
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
    have hprod : (∑' p : ℕ × List ℕ, (g p.1 *
          (if p.2.length = m then (p.2.map g).prod else 0)))
        = (∑' b : ℕ, g b) * (∑' b : ℕ, g b) ^ m := by
      have htsum : (∑' p : ℕ × List ℕ, (g p.1 *
            (if p.2.length = m then (p.2.map g).prod else 0)))
          = (∑' x : ℕ, g x) *
            (∑' bs : List ℕ, (if bs.length = m then (bs.map g).prod else 0)) :=
        (Summable.tsum_mul_tsum hg ih.1 hsumG).symm
      rw [htsum, ih.2]
    refine ⟨hsumF, ?_⟩
    rw [hval, hprod, pow_succ, mul_comm]

/-- H2: sum-weighted tsum over fixed-length lists. -/
lemma list_tsum_prod_sum (g : ℕ → ℝ) (hgn : ∀ b, 0 ≤ g b) (hg : Summable g)
    (hbg : Summable (fun b : ℕ => (b : ℝ) * g b)) :
    ∀ m : ℕ, Summable (fun bs : List ℕ => if bs.length = m then (bs.map g).prod * (bs.sum : ℝ) else 0) ∧
      (∑' bs : List ℕ, (if bs.length = m then (bs.map g).prod * (bs.sum : ℝ) else 0))
        = (m : ℝ) * (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ (m - 1) := by
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := {[]})
      intro bs hbs
      simp only [Finset.mem_singleton] at hbs
      by_cases hbl : bs.length = 0
      · exact absurd (List.length_eq_zero_iff.mp hbl) hbs
      · simp [hbl]
    · rw [tsum_eq_single []]
      · simp
      · intro bs hbs
        by_cases hbl : bs.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hbl) hbs
        · simp [hbl]
  | succ m ih =>
    have hgnorm : (fun x : ℕ => ‖g x‖) = g := by
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn x)]
    have hF1 : Summable (fun p : ℕ × List ℕ => ((p.1 : ℝ) * g p.1) *
        (if p.2.length = m then (p.2.map g).prod else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun x : ℕ => (x : ℝ) * g x)
        (g := fun bs : List ℕ => if bs.length = m then (bs.map g).prod else 0)
      · have heq : (fun x : ℕ => ‖(x : ℝ) * g x‖) = (fun x : ℕ => (x : ℝ) * g x) := by
          funext x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hgn x))]
        rw [heq]
        exact hbg
      · have heq : (fun bs : List ℕ => ‖if bs.length = m then (bs.map g).prod else 0‖)
            = (fun bs : List ℕ => if bs.length = m then (bs.map g).prod else 0) := by
          funext bs
          by_cases hb : bs.length = m
          · rw [ite_eq_left hb, Real.norm_eq_abs,
              abs_of_nonneg (List.prod_nonneg (fun x hx => by
                simp only [List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact hgn y))]
          · rw [ite_eq_right hb, norm_zero]
        rw [heq]
        exact (list_tsum_prod g hgn hg m).1
    have hF2 : Summable (fun p : ℕ × List ℕ => g p.1 *
        (if p.2.length = m then (p.2.map g).prod * (p.2.sum : ℝ) else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun x : ℕ => g x)
        (g := fun bs : List ℕ => if bs.length = m then (bs.map g).prod * (bs.sum : ℝ) else 0)
      · rw [hgnorm]
        exact hg
      · have heq : (fun bs : List ℕ => ‖if bs.length = m then (bs.map g).prod * (bs.sum : ℝ) else 0‖)
            = (fun bs : List ℕ => if bs.length = m then (bs.map g).prod * (bs.sum : ℝ) else 0) := by
          funext bs
          by_cases hb : bs.length = m
          · rw [ite_eq_left hb, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (List.prod_nonneg (fun x hx => by
                simp only [List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact hgn y)) (by positivity))]
          · rw [ite_eq_right hb, norm_zero]
        rw [heq]
        exact ih.1
    have hpair : (fun p : ℕ × List ℕ => g p.1 *
        (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0))
        = (fun p : ℕ × List ℕ => ((p.1 : ℝ) * g p.1) *
            (if p.2.length = m then (p.2.map g).prod else 0))
          + (fun p : ℕ × List ℕ => g p.1 *
            (if p.2.length = m then (p.2.map g).prod * (p.2.sum : ℝ) else 0)) := by
      funext p
      simp only [Pi.add_apply]
      by_cases hb : p.2.length = m
      · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
        ring
      · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
        simp
    have hsumG : Summable (fun p : ℕ × List ℕ => g p.1 *
        (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)) := by
      rw [hpair]
      exact Summable.add hF1 hF2
    have hi : Function.Injective
        (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)) => p.1.1 :: p.1.2) := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ h
      dsimp only at h
      injection h with h1 h2
      exact Subtype.ext (Prod.ext h1 h2)
    have hf : Function.support (fun a : List ℕ => if a.length = m + 1 then (a.map g).prod * (a.sum : ℝ) else 0) ⊆
        Set.range (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)) => p.1.1 :: p.1.2) := by
      intro a ha
      have hne : (if a.length = m + 1 then (a.map g).prod * (a.sum : ℝ) else 0) ≠ 0 := ha
      by_cases hlen : a.length = m + 1
      · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
          cases a with
          | nil => simp at hlen
          | cons x b => exact ⟨x, b, rfl⟩
        have hb : b.length = m := by
          have h2 : (x :: b).length = m + 1 := hlen
          simpa using h2
        have hval : ((x :: b).map g).prod * ((x :: b).sum : ℝ) ≠ 0 := by
          rw [ite_eq_left hlen] at hne
          exact hne
        rw [List.map_cons, List.prod_cons, List.sum_cons] at hval
        have h1 : g x * (b.map g).prod ≠ 0 := (mul_ne_zero_iff.mp hval).1
        have h2 : ((x : ℝ) + (b.sum : ℝ)) ≠ 0 := by
          have h2' := (mul_ne_zero_iff.mp hval).2
          rwa [Nat.cast_add] at h2'
        have hGne : g x *
            (if b.length = m then (b.map g).prod * ((x : ℝ) + (b.sum : ℝ)) else 0) ≠ 0 := by
          rw [ite_eq_left hb, ← mul_assoc]
          exact mul_ne_zero h1 h2
        exact ⟨⟨(x, b), hGne⟩, rfl⟩
      · exact absurd (ite_eq_right hlen) hne
    have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)),
        (if (x.1.1 :: x.1.2).length = m + 1
          then ((x.1.1 :: x.1.2).map g).prod * (((x.1.1 :: x.1.2).sum : ℕ) : ℝ) else 0)
        = g x.1.1 *
          (if x.1.2.length = m then (x.1.2.map g).prod * ((x.1.1 : ℝ) + (x.1.2.sum : ℝ)) else 0) := by
      intro ⟨p, hp⟩
      have hpne : g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0) ≠ 0 := hp
      have hplen : p.2.length = m := by
        by_contra hcon
        apply hpne
        rw [ite_eq_right hcon, mul_zero]
      show (if (p.1 :: p.2).length = m + 1 then ((p.1 :: p.2).map g).prod * ((p.1 :: p.2).sum : ℝ) else 0) =
        g p.1 * (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)
      rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.map_cons, List.prod_cons,
        List.sum_cons, Nat.cast_add]
      ring
    have hval : (∑' a : List ℕ, (if a.length = m + 1 then (a.map g).prod * (a.sum : ℝ) else 0))
        = ∑' p : ℕ × List ℕ, (g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)) :=
      tsum_eq_tsum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)) => p.1.1 :: p.1.2) hi hf hfg
    have hsumF : Summable (fun a : List ℕ => if a.length = m + 1 then (a.map g).prod * (a.sum : ℝ) else 0) := by
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
    have htsum1 : (∑' p : ℕ × List ℕ, ((p.1 : ℝ) * g p.1) *
        (if p.2.length = m then (p.2.map g).prod else 0))
        = (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ m := by
      rw [(Summable.tsum_mul_tsum hbg (list_tsum_prod g hgn hg m).1 hF1).symm,
        (list_tsum_prod g hgn hg m).2]
    have htsum2 : (∑' p : ℕ × List ℕ, g p.1 *
        (if p.2.length = m then (p.2.map g).prod * (p.2.sum : ℝ) else 0))
        = (∑' b : ℕ, g b) * ((m : ℝ) * (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ (m - 1)) := by
      rw [(Summable.tsum_mul_tsum hg ih.1 hF2).symm, ih.2]
    have hvalpair : (∑' p : ℕ × List ℕ, g p.1 *
        (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0))
        = (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ m
          + (∑' b : ℕ, g b) * ((m : ℝ) * (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ (m - 1)) := by
      have h1 : (∑' p : ℕ × List ℕ, g p.1 *
          (if p.2.length = m then (p.2.map g).prod * ((p.1 : ℝ) + (p.2.sum : ℝ)) else 0))
          = (∑' p : ℕ × List ℕ, ((p.1 : ℝ) * g p.1) *
              (if p.2.length = m then (p.2.map g).prod else 0))
            + (∑' p : ℕ × List ℕ, g p.1 *
              (if p.2.length = m then (p.2.map g).prod * (p.2.sum : ℝ) else 0)) := by
        rw [hpair]
        exact Summable.tsum_add hF1 hF2
      rw [h1, htsum1, htsum2]
    refine ⟨hsumF, ?_⟩
    rw [hval, hvalpair]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hE : (∑' b : ℕ, g b) ^ (m - 1) * (∑' b : ℕ, g b) = (∑' b : ℕ, g b) ^ m := by
        conv_lhs => rw [← pow_succ, Nat.sub_add_cancel hm1]
      have h2 : (∑' b : ℕ, g b) * ((m : ℝ) * (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ (m - 1))
          = (m : ℝ) * (∑' b : ℕ, (b : ℝ) * g b) * (∑' b : ℕ, g b) ^ m := by
        rw [← hE]
        ring
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [h2]
      ring

/-- `g76 b = pascalProb b` when `2 ≤ b` and `b ≠ 3`. -/
lemma g76_eq_pascalProb (b : ℕ) (h : 2 ≤ b ∧ b ≠ 3) : g76 b = pascalProb b := by
  unfold g76
  rw [ite_eq_left h]

/-- `g76 b = 0` when the condition fails. -/
lemma g76_eq_zero (b : ℕ) (h : ¬ (2 ≤ b ∧ b ≠ 3)) : g76 b = 0 := by
  unfold g76
  rw [ite_eq_right h]

/-- Summability of the `g76` list function (H1 applied). -/
lemma summable_g76_list (m : ℕ) :
    Summable (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod else 0) :=
  (list_tsum_prod g76 g76_nonneg summable_g76 m).1

/-- Summability of the `g76` list function with a sum constraint. -/
lemma summable_g76_list_sum (m : ℕ) (l : ℕ) :
    Summable (fun bs : List ℕ =>
      if bs.length = m ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0) := by
  apply Summable.of_nonneg_of_le
    (fun bs => by
      split_ifs with h
      · exact List.prod_nonneg (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact g76_nonneg y)
      · exact le_refl 0)
    (fun bs => by
      by_cases h : bs.length = m ∧ (bs.sum : ℤ) = (l : ℤ) - 3
      · rw [ite_eq_left h, ite_eq_left h.1]
      · rw [ite_eq_right h]
        by_cases hm : bs.length = m
        · rw [ite_eq_left hm]
          exact List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact g76_nonneg y)
        · rw [ite_eq_right hm])
    (summable_g76_list m)

/-- Product equality when every entry satisfies the `g76` condition. -/
lemma prod_pascalProb_eq_g76 (bs : List ℕ) (hall : ∀ b ∈ bs, 2 ≤ b ∧ b ≠ 3) :
    (bs.map pascalProb).prod = (bs.map g76).prod := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    have hx : pascalProb x = g76 x := (g76_eq_pascalProb x (hall x (by simp))).symm
    have hxs : ∀ b ∈ xs, 2 ≤ b ∧ b ≠ 3 := fun b hb => hall b (List.mem_cons_of_mem x hb)
    simp only [List.map_cons, List.prod_cons, hx, ih hxs]

/-- Step A: `holdProb` in terms of `g76` lists. -/
lemma holdProb_eq_g76 (j l : ℕ) (hj : 1 ≤ j) :
    holdProb j l = (1 / 4) * ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0) := by
  unfold holdProb
  rw [ite_eq_left hj]
  rw [← Summable.tsum_mul_left (1 / 4 : ℝ) (summable_g76_list_sum (j - 1) l)]
  apply tsum_congr
  intro bs
  by_cases hlen : bs.length = j - 1
  · by_cases hsum : (bs.sum : ℤ) = (l : ℤ) - 3
    · by_cases hall : ∀ b ∈ bs, 2 ≤ b ∧ b ≠ 3
      · rw [ite_eq_left ⟨hlen, hall, hsum⟩, ite_eq_left ⟨hlen, hsum⟩]
        rw [prod_pascalProb_eq_g76 bs hall]
        ring
      · push_neg at hall
        obtain ⟨b, hb, hbad⟩ := hall
        have hzero : (bs.map g76).prod = 0 :=
          List.prod_eq_zero_iff.mpr
            (List.mem_map.mpr ⟨b, hb, g76_eq_zero b (fun hcon => hcon.2 (hbad hcon.1))⟩)
        have hnot : ¬ (bs.length = j - 1 ∧ (∀ b ∈ bs, 2 ≤ b ∧ b ≠ 3) ∧
            (bs.sum : ℤ) = (l : ℤ) - 3) := by
          intro hcon
          have h1 := hcon.2.1 b hb
          exact h1.2 (hbad h1.1)
        rw [ite_eq_right hnot, ite_eq_left ⟨hlen, hsum⟩, hzero]
        simp
    · rw [ite_eq_right (by intro hcon; exact hsum hcon.2.2),
        ite_eq_right (by intro hcon; exact hsum hcon.2)]
      simp
  · rw [ite_eq_right (by intro hcon; exact hlen hcon.1),
      ite_eq_right (by intro hcon; exact hlen hcon.1)]
    simp

/-- Fiber swap: the uncurried fiber function is summable and its tsum equals the list tsum. -/
lemma fiber_tsum (m : ℕ) (w : ℕ → ℝ)
    (hw : Summable (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0)) :
    Summable (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * w p.1 else 0) ∧
    (∑' p : ℕ × List ℕ,
      if p.2.length = m ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * w p.1 else 0)
      = ∑' bs : List ℕ, if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0 := by
  obtain ⟨S, hS⟩ := hw
  have hi : Function.Injective
      (fun bs : Function.support (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0) =>
        (bs.1.sum + 3, bs.1)) := by
    intro ⟨bs, _⟩ ⟨bs', _⟩ h
    dsimp only at h
    have h2 : bs = bs' := congrArg Prod.snd h
    exact Subtype.ext h2
  have hf : Function.support (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * w p.1 else 0) ⊆
      Set.range (fun bs : Function.support (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0) =>
        (bs.1.sum + 3, bs.1)) := by
    intro ⟨l, bs⟩ hmem
    have hne : (if bs.length = m ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * w l else 0) ≠ 0 := hmem
    by_cases hcond : bs.length = m ∧ (bs.sum : ℤ) = (l : ℤ) - 3
    · have hl : l = bs.sum + 3 := by
        have h2 := hcond.2
        omega
      have hprod : (bs.map g76).prod * w l ≠ 0 := by
        rw [ite_eq_left hcond] at hne
        exact hne
      have hmem2 : (if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0) ≠ 0 := by
        rw [ite_eq_left hcond.1, ← hl]
        exact hprod
      exact ⟨⟨bs, hmem2⟩, by rw [hl]⟩
    · rw [ite_eq_right hcond] at hne
      exact (hne rfl).elim
  have hfg : ∀ x : Function.support (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0),
      (if (x.1.sum + 3, x.1).2.length = m ∧ ((x.1.sum + 3, x.1).2.sum : ℤ) = (((x.1.sum + 3, x.1).1 : ℕ) : ℤ) - 3
        then ((x.1.sum + 3, x.1).2.map g76).prod * w (x.1.sum + 3, x.1).1 else 0)
      = (if x.1.length = m then (x.1.map g76).prod * w (x.1.sum + 3) else 0) := by
    intro ⟨bs, hbs⟩
    have hlen : bs.length = m := by
      by_contra hcon
      apply hbs
      show (if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0) = 0
      rw [ite_eq_right hcon]
    show (if bs.length = m ∧ (bs.sum : ℤ) = ((bs.sum + 3 : ℕ) : ℤ) - 3 then (bs.map g76).prod * w (bs.sum + 3) else 0)
        = (if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0)
    rw [ite_eq_left ⟨hlen, by omega⟩, ite_eq_left hlen]
  have hHas : HasSum (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * w p.1 else 0)
      (∑' bs : List ℕ, if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0) := by
    have hiff : HasSum (fun p : ℕ × List ℕ =>
        if p.2.length = m ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * w p.1 else 0) S
        ↔ HasSum (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * w (bs.sum + 3) else 0) S :=
      hasSum_iff_hasSum_of_ne_zero_bij _ hi hf hfg
    rw [hS.tsum_eq]
    exact hiff.mpr hS
  exact ⟨hHas.summable, hHas.tsum_eq⟩

/-- Per-`j` total mass of `holdProb`. -/
lemma holdProb_mass_j (j : ℕ) (hj : 1 ≤ j) :
    (∑' l : ℕ, holdProb j l) = (1 / 4) * (3 / 4 : ℝ) ^ (j - 1) := by
  have hpt : ∀ l : ℕ, holdProb j l = ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * (1 / 4 : ℝ) else 0) := by
    intro l
    rw [holdProb_eq_g76 j l hj, ← Summable.tsum_mul_left (1 / 4 : ℝ) (summable_g76_list_sum (j - 1) l)]
    apply tsum_congr
    intro bs
    by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  have hw : Summable (fun bs : List ℕ => if bs.length = j - 1 then (bs.map g76).prod * (1 / 4 : ℝ) else 0) := by
    have h := (summable_g76_list (j - 1)).mul_right (1 / 4 : ℝ)
    refine h.congr (fun bs => ?_)
    by_cases hb : bs.length = j - 1
    · rw [ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb]
      simp
  have hfib := fiber_tsum (j - 1) (fun _ => (1 / 4 : ℝ)) hw
  have hval : (∑' bs : List ℕ, if bs.length = j - 1 then (bs.map g76).prod * (1 / 4 : ℝ) else 0)
      = (1 / 4) * (3 / 4 : ℝ) ^ (j - 1) := by
    have heq : (fun bs : List ℕ => if bs.length = j - 1 then (bs.map g76).prod * (1 / 4 : ℝ) else 0)
        = (fun bs : List ℕ => (if bs.length = j - 1 then (bs.map g76).prod else 0) * (1 / 4 : ℝ)) := by
      funext bs
      by_cases hb : bs.length = j - 1
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
        simp
    rw [heq, Summable.tsum_mul_right (1 / 4 : ℝ) (summable_g76_list (j - 1)),
      (list_tsum_prod g76 g76_nonneg summable_g76 (j - 1)).2, tsum_g76]
    ring
  have hstep : (∑' l : ℕ, holdProb j l)
      = ∑' p : ℕ × List ℕ, (if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * (1 / 4 : ℝ) else 0) := by
    show (∑' l : ℕ, holdProb j l)
      = ∑' p : ℕ × List ℕ, (if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * (fun _ : ℕ => (1 / 4 : ℝ)) p.1 else 0)
    rw [Summable.tsum_prod hfib.1]
    exact tsum_congr hpt
  rw [hstep, hfib.2]
  exact hval

/-- Per-`j` first moment of the second component. -/
lemma holdProb_weighted_j (j : ℕ) (hj : 1 ≤ j) :
    (∑' l : ℕ, holdProb j l * (l : ℝ))
      = (1 / 4) * (((j - 1 : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ ((j - 1) - 1) + 3 * (3 / 4 : ℝ) ^ (j - 1)) := by
  have hpt : ∀ l : ℕ, holdProb j l * (l : ℝ) = ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * (l : ℝ)) else 0) := by
    intro l
    have h1 : holdProb j l * (l : ℝ) = ((1 / 4 : ℝ) * (l : ℝ)) * ∑' bs : List ℕ,
        (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0) := by
      rw [holdProb_eq_g76 j l hj]
      ring
    rw [h1, ← Summable.tsum_mul_left ((1 / 4 : ℝ) * (l : ℝ)) (summable_g76_list_sum (j - 1) l)]
    apply tsum_congr
    intro bs
    by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  have hw : Summable (fun bs : List ℕ => if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * ((bs.sum + 3 : ℕ) : ℝ)) else 0) := by
    have hsum : Summable (fun bs : List ℕ => (1 / 4 : ℝ) * ((if bs.length = j - 1 then (bs.map g76).prod * (bs.sum : ℝ) else 0)
        + 3 * (if bs.length = j - 1 then (bs.map g76).prod else 0))) :=
      ((list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 (j - 1)).1.add
        ((summable_g76_list (j - 1)).mul_left (3 : ℝ))).mul_left (1 / 4 : ℝ)
    refine hsum.congr (fun bs => ?_)
    by_cases hb : bs.length = j - 1
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, Nat.cast_add, Nat.cast_ofNat]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
      simp
  have hfib := fiber_tsum (j - 1) (fun l => (1 / 4 : ℝ) * (l : ℝ)) hw
  have hval : (∑' bs : List ℕ, if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * ((bs.sum + 3 : ℕ) : ℝ)) else 0)
      = (1 / 4) * (((j - 1 : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ ((j - 1) - 1) + 3 * (3 / 4 : ℝ) ^ (j - 1)) := by
    have heq : (fun bs : List ℕ => if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * ((bs.sum + 3 : ℕ) : ℝ)) else 0)
        = (fun bs : List ℕ => (1 / 4 : ℝ) * ((if bs.length = j - 1 then (bs.map g76).prod * (bs.sum : ℝ) else 0)
            + 3 * (if bs.length = j - 1 then (bs.map g76).prod else 0))) := by
      funext bs
      by_cases hb : bs.length = j - 1
      · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, Nat.cast_add, Nat.cast_ofNat]
        ring
      · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
        simp
    rw [heq, Summable.tsum_mul_left (1 / 4 : ℝ)
      (((list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 (j - 1)).1.add
        ((summable_g76_list (j - 1)).mul_left (3 : ℝ))))]
    rw [Summable.tsum_add (list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 (j - 1)).1
      ((summable_g76_list (j - 1)).mul_left (3 : ℝ)),
      (list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 (j - 1)).2,
      Summable.tsum_mul_left (3 : ℝ) (summable_g76_list (j - 1)),
      (list_tsum_prod g76 g76_nonneg summable_g76 (j - 1)).2, tsum_b_g76, tsum_g76]
  have hstep : (∑' l : ℕ, holdProb j l * (l : ℝ))
      = ∑' p : ℕ × List ℕ, (if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * ((1 / 4 : ℝ) * (p.1 : ℝ)) else 0) := by
    show (∑' l : ℕ, holdProb j l * (l : ℝ))
      = ∑' p : ℕ × List ℕ, (if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * (fun l => (1 / 4 : ℝ) * (l : ℝ)) p.1 else 0)
    rw [Summable.tsum_prod hfib.1]
    exact tsum_congr hpt
  rw [hstep, hfib.2]
  exact hval

/-- Geometric series shifted: `∑' j≥1, r^(j-1) = 1/(1-r)`. -/
lemma tsum_geom_shift (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∑' j : ℕ, if 1 ≤ j then r ^ (j - 1) else 0) = 1 / (1 - r) := by
  have hshift : (∑' j : ℕ, if 1 ≤ j then r ^ (j - 1) else 0)
      = ∑' n : ℕ, r ^ n := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun n : ℕ => r ^ n) => (p : ℕ) + 1)
    · intro ⟨a, _⟩ ⟨b, _⟩ h
      have h2 : a + 1 = b + 1 := h
      have hab : a = b := by omega
      exact Subtype.ext hab
    · intro b hb
      have hb1 : 1 ≤ b := by
        by_contra hcon
        exact hb (by simp [hcon])
      refine ⟨⟨b - 1, ?_⟩, Nat.sub_add_cancel hb1⟩
      exact pow_ne_zero _ hr0.ne'
    · intro ⟨n, _⟩
      show (if 1 ≤ n + 1 then r ^ (n + 1 - 1) else 0) = r ^ n
      rw [ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
  rw [hshift, tsum_geometric_of_lt_one hr0.le hr1, one_div]

/-- `∑' j≥1, j * r^(j-1) = 1/(1-r)^2`. -/
lemma tsum_geom_shift_j (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∑' j : ℕ, if 1 ≤ j then (j : ℝ) * r ^ (j - 1) else 0) = 1 / (1 - r) ^ 2 := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hchoose : (∑' n : ℕ, ((n : ℝ) + 1) * r ^ n) = 1 / (1 - r) ^ 2 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    simpa [Nat.choose_one_right] using h
  have hshift : (∑' j : ℕ, if 1 ≤ j then (j : ℝ) * r ^ (j - 1) else 0)
      = ∑' n : ℕ, ((n : ℝ) + 1) * r ^ n := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) => (p : ℕ) + 1)
    · intro ⟨a, _⟩ ⟨b, _⟩ h
      have h2 : a + 1 = b + 1 := h
      have hab : a = b := by omega
      exact Subtype.ext hab
    · intro b hb
      have hb1 : 1 ≤ b := by
        by_contra hcon
        exact hb (by simp [hcon])
      refine ⟨⟨b - 1, ?_⟩, Nat.sub_add_cancel hb1⟩
      have hr : r ^ (b - 1) ≠ 0 := pow_ne_zero _ hr0.ne'
      have h1 : ((b - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero h1 hr
    · intro ⟨n, _⟩
      show (if 1 ≤ n + 1 then ((n + 1 : ℕ) : ℝ) * r ^ (n + 1 - 1) else 0)
        = ((n : ℝ) + 1) * r ^ n
      rw [ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [hshift, hchoose]

/-- Summability of the `g76` list function times a constant. -/
lemma summable_g76_list_const (m : ℕ) (c : ℝ) :
    Summable (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * c else 0) := by
  have h := (summable_g76_list m).mul_right c
  refine h.congr (fun bs => ?_)
  by_cases hb : bs.length = m
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]
    simp

/-- Value of the `g76` list function times a constant. -/
lemma tsum_g76_list_const (m : ℕ) (c : ℝ) :
    (∑' bs : List ℕ, if bs.length = m then (bs.map g76).prod * c else 0) = c * (3 / 4 : ℝ) ^ m := by
  have heq : (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * c else 0)
      = (fun bs : List ℕ => (if bs.length = m then (bs.map g76).prod else 0) * c) := by
    funext bs
    by_cases hb : bs.length = m
    · rw [ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb]
      simp
  rw [heq, Summable.tsum_mul_right c (summable_g76_list m),
    (list_tsum_prod g76 g76_nonneg summable_g76 m).2, tsum_g76]
  ring

/-- Fiber equality for `holdProb` (standalone). -/
lemma holdProb_fiber_eq (j l : ℕ) (hj : 1 ≤ j) :
    holdProb j l = ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * (1 / 4 : ℝ) else 0) := by
  rw [holdProb_eq_g76 j l hj, ← Summable.tsum_mul_left (1 / 4 : ℝ) (summable_g76_list_sum (j - 1) l)]
  apply tsum_congr
  intro bs
  by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

/-- Weighted fiber equality for `holdProb` (standalone). -/
lemma holdProb_fiber_eq_w (j l : ℕ) (hj : 1 ≤ j) :
    holdProb j l * (l : ℝ) = ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * (l : ℝ)) else 0) := by
  have h1 : holdProb j l * (l : ℝ) = ((1 / 4 : ℝ) * (l : ℝ)) * ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0) := by
    rw [holdProb_eq_g76 j l hj]
    ring
  rw [h1, ← Summable.tsum_mul_left ((1 / 4 : ℝ) * (l : ℝ)) (summable_g76_list_sum (j - 1) l)]
  apply tsum_congr
  intro bs
  by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

/-- Per-`j` summability of `holdProb`. -/
lemma holdProb_summable_j (j : ℕ) (hj : 1 ≤ j) : Summable (fun l : ℕ => holdProb j l) := by
  have hfib := fiber_tsum (j - 1) (fun _ => (1 / 4 : ℝ)) (summable_g76_list_const (j - 1) (1 / 4 : ℝ))
  have hHasU : HasSum (fun p : ℕ × List ℕ =>
      if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * (1 / 4 : ℝ) else 0)
      ((1 / 4) * (3 / 4 : ℝ) ^ (j - 1)) := by
    rw [← tsum_g76_list_const (j - 1) (1 / 4 : ℝ), ← hfib.2]
    exact hfib.1.hasSum
  have hfibU : ∀ l : ℕ, HasSum (fun bs : List ℕ =>
      if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * (1 / 4 : ℝ) else 0)
      (holdProb j l) := by
    intro l
    have hs : Summable (fun bs : List ℕ =>
        if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * (1 / 4 : ℝ) else 0) := by
      have h := (summable_g76_list_sum (j - 1) l).mul_right (1 / 4 : ℝ)
      refine h.congr (fun bs => ?_)
      by_cases hb : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
        simp
    rw [holdProb_fiber_eq j l hj]
    exact hs.hasSum
  exact (HasSum.prod_fiberwise hHasU hfibU).summable

/-- Value of the weighted `g76` list tsum. -/
lemma tsum_g76_list_weighted (m : ℕ) :
    (∑' bs : List ℕ, if bs.length = m then (bs.map g76).prod * ((1 / 4 : ℝ) * ((bs.sum + 3 : ℕ) : ℝ)) else 0)
      = (1 / 4) * (((m : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ (m - 1) + 3 * (3 / 4 : ℝ) ^ m) := by
  have heq : (fun bs : List ℕ => if bs.length = m then (bs.map g76).prod * ((1 / 4 : ℝ) * ((bs.sum + 3 : ℕ) : ℝ)) else 0)
      = (fun bs : List ℕ => (1 / 4 : ℝ) * ((if bs.length = m then (bs.map g76).prod * (bs.sum : ℝ) else 0)
          + 3 * (if bs.length = m then (bs.map g76).prod else 0))) := by
    funext bs
    by_cases hb : bs.length = m
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, Nat.cast_add, Nat.cast_ofNat]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
      simp
  rw [heq, Summable.tsum_mul_left (1 / 4 : ℝ)
    (((list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 m).1.add
      ((summable_g76_list m).mul_left (3 : ℝ))))]
  rw [Summable.tsum_add (list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 m).1
    ((summable_g76_list m).mul_left (3 : ℝ)),
    (list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 m).2,
    Summable.tsum_mul_left (3 : ℝ) (summable_g76_list m),
    (list_tsum_prod g76 g76_nonneg summable_g76 m).2, tsum_b_g76, tsum_g76]

/-- Per-`j` summability of the weighted `holdProb`. -/
lemma holdProb_summable_j_w (j : ℕ) (hj : 1 ≤ j) :
    Summable (fun l : ℕ => holdProb j l * (l : ℝ)) := by
  have hw : Summable (fun bs : List ℕ => if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * ((bs.sum + 3 : ℕ) : ℝ)) else 0) := by
    have hsum : Summable (fun bs : List ℕ => (1 / 4 : ℝ) * ((if bs.length = j - 1 then (bs.map g76).prod * (bs.sum : ℝ) else 0)
        + 3 * (if bs.length = j - 1 then (bs.map g76).prod else 0))) :=
      ((list_tsum_prod_sum g76 g76_nonneg summable_g76 summable_b_g76 (j - 1)).1.add
        ((summable_g76_list (j - 1)).mul_left (3 : ℝ))).mul_left (1 / 4 : ℝ)
    refine hsum.congr (fun bs => ?_)
    by_cases hb : bs.length = j - 1
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, Nat.cast_add, Nat.cast_ofNat]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
      simp
  have hfib := fiber_tsum (j - 1) (fun l => (1 / 4 : ℝ) * (l : ℝ)) hw
  have hHasU : HasSum (fun p : ℕ × List ℕ =>
      if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * ((1 / 4 : ℝ) * (p.1 : ℝ)) else 0)
      ((1 / 4) * (((j - 1 : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ ((j - 1) - 1) + 3 * (3 / 4 : ℝ) ^ (j - 1))) := by
    rw [← tsum_g76_list_weighted (j - 1), ← hfib.2]
    exact hfib.1.hasSum
  have hfibU : ∀ l : ℕ, HasSum (fun bs : List ℕ =>
      if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * (l : ℝ)) else 0)
      (holdProb j l * (l : ℝ)) := by
    intro l
    have hs : Summable (fun bs : List ℕ =>
        if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * (l : ℝ)) else 0) := by
      have h := (summable_g76_list_sum (j - 1) l).mul_right ((1 / 4 : ℝ) * (l : ℝ))
      refine h.congr (fun bs => ?_)
      by_cases hb : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
        simp
    rw [holdProb_fiber_eq_w j l hj]
    exact hs.hasSum
  exact (HasSum.prod_fiberwise hHasU hfibU).summable

/-- `holdProb` is nonnegative. -/
lemma holdProb_nonneg (j l : ℕ) : 0 ≤ holdProb j l := by
  by_cases hj : 1 ≤ j
  · rw [holdProb_eq_g76 j l hj]
    apply mul_nonneg (by norm_num)
    apply tsum_nonneg
    intro bs
    split_ifs with h
    · exact List.prod_nonneg (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact g76_nonneg y)
    · exact le_refl 0
  · have h0 : holdProb j l = 0 := by
      unfold holdProb
      rw [ite_eq_right hj]
    rw [h0]

/-- `holdProb 0 l = 0`. -/
lemma holdProb_zero (l : ℕ) : holdProb 0 l = 0 := by
  unfold holdProb
  rw [ite_eq_right (by omega : ¬ (1 : ℕ) ≤ 0)]

/-- Summability of the shifted geometric series. -/
lemma summable_geom_shift (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ => if 1 ≤ j then r ^ (j - 1) else 0) := by
  by_contra hcon
  have h0 := tsum_eq_zero_of_not_summable hcon
  rw [tsum_geom_shift r hr0 hr1] at h0
  have hne : (1 : ℝ) / (1 - r) ≠ 0 := div_ne_zero (by norm_num) (by linarith)
  exact hne h0

/-- Summability of the shifted `j`-weighted geometric series. -/
lemma summable_geom_shift_j (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ => if 1 ≤ j then (j : ℝ) * r ^ (j - 1) else 0) := by
  by_contra hcon
  have h0 := tsum_eq_zero_of_not_summable hcon
  rw [tsum_geom_shift_j r hr0 hr1] at h0
  have hne : (1 : ℝ) / (1 - r) ^ 2 ≠ 0 := by
    apply div_ne_zero (by norm_num)
    exact pow_ne_zero 2 (by linarith)
  exact hne h0

/-- `∑' j≥1, (j-1) * r^((j-1)-1) = 1/(1-r)^2`. -/
lemma tsum_geom_shift_j_sub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∑' j : ℕ, if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * r ^ ((j - 1) - 1) else 0) = 1 / (1 - r) ^ 2 := by
  have hshift : (∑' j : ℕ, if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * r ^ ((j - 1) - 1) else 0)
      = ∑' k : ℕ, (k : ℝ) * r ^ (k - 1) := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun k : ℕ => (k : ℝ) * r ^ (k - 1)) => (p : ℕ) + 1)
    · intro ⟨a, _⟩ ⟨b, _⟩ h
      have h2 : a + 1 = b + 1 := h
      have hab : a = b := by omega
      exact Subtype.ext hab
    · intro b hb
      have hb2 : 2 ≤ b := by
        by_contra hcon
        apply hb
        by_cases hb1 : 1 ≤ b
        · have hb1' : b = 1 := by omega
          rw [hb1']
          simp
        · simp [hb1]
      refine ⟨⟨b - 1, ?_⟩, Nat.sub_add_cancel (by omega : 1 ≤ b)⟩
      have hr : r ^ ((b - 1) - 1) ≠ 0 := pow_ne_zero _ hr0.ne'
      have h1 : ((b - 1 : ℕ) : ℝ) ≠ 0 := by
        have : (1:ℕ) ≤ b - 1 := by omega
        positivity
      exact mul_ne_zero h1 hr
    · intro ⟨n, _⟩
      show (if 1 ≤ n + 1 then (((n + 1 - 1 : ℕ)) : ℝ) * r ^ ((n + 1 - 1) - 1) else 0)
        = (n : ℝ) * r ^ (n - 1)
      rw [ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
  rw [hshift]
  have heq : (fun k : ℕ => (k : ℝ) * r ^ (k - 1))
      = (fun k : ℕ => if 1 ≤ k then (k : ℝ) * r ^ (k - 1) else 0) := by
    funext k
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk]
      have hk0 : k = 0 := by omega
      rw [hk0]
      simp
  rw [heq, tsum_geom_shift_j r hr0 hr1]

/-- Summability of the shifted `(j-1)`-weighted geometric series. -/
lemma summable_geom_shift_j_sub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ => if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * r ^ ((j - 1) - 1) else 0) := by
  by_contra hcon
  have h0 := tsum_eq_zero_of_not_summable hcon
  rw [tsum_geom_shift_j_sub r hr0 hr1] at h0
  have hne : (1 : ℝ) / (1 - r) ^ 2 ≠ 0 := by
    apply div_ne_zero (by norm_num)
    exact pow_ne_zero 2 (by linarith)
  exact hne h0

/-- General joint computation via ENNReal. -/
lemma holdProb_joint (w : ℕ × ℕ → ℝ) (hw0 : ∀ v, 0 ≤ w v)
    (hper : ∀ j : ℕ, Summable (fun l : ℕ => holdProb j l * w (j, l)))
    (hS : Summable (fun j : ℕ => ∑' l : ℕ, holdProb j l * w (j, l))) :
    (∑' v : ℕ × ℕ, holdProb v.1 v.2 * w v)
      = ∑' j : ℕ, ∑' l : ℕ, holdProb j l * w (j, l) := by
  have henn : (∑' v : ℕ × ℕ, ENNReal.ofReal (holdProb v.1 v.2 * w v))
      = ENNReal.ofReal (∑' j : ℕ, ∑' l : ℕ, holdProb j l * w (j, l)) := by
    rw [tsum_prod']
    have hinner : ∀ j : ℕ, (∑' l : ℕ, ENNReal.ofReal (holdProb j l * w (j, l)))
        = ENNReal.ofReal (∑' l : ℕ, holdProb j l * w (j, l)) := by
      intro j
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun l => mul_nonneg (holdProb_nonneg j l) (hw0 (j, l))) (hper j)).symm
    rw [tsum_congr hinner]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun j => tsum_nonneg (fun l => mul_nonneg (holdProb_nonneg j l) (hw0 (j, l)))) hS).symm
  have hsum : Summable (fun v : ℕ × ℕ => holdProb v.1 v.2 * w v) := by
    have h := ENNReal.summable_toReal (f := fun v : ℕ × ℕ => ENNReal.ofReal (holdProb v.1 v.2 * w v)) (by
      rw [henn]
      exact ENNReal.ofReal_ne_top)
    refine h.congr (fun v => ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (holdProb_nonneg v.1 v.2) (hw0 v))
  have hval : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * w v)
      = (∑' v : ℕ × ℕ, ENNReal.ofReal (holdProb v.1 v.2 * w v)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun v => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro v
    exact (ENNReal.toReal_ofReal (mul_nonneg (holdProb_nonneg v.1 v.2) (hw0 v))).symm
  rw [hval, henn]
  exact ENNReal.toReal_ofReal (tsum_nonneg (fun j => tsum_nonneg (fun l => mul_nonneg (holdProb_nonneg j l) (hw0 (j, l)))))

/-- Conjunct 1: total mass `= 1`. -/
lemma holdProb_total_mass : (∑' v : ℕ × ℕ, holdProb v.1 v.2) = 1 := by
  have hper : ∀ j : ℕ, Summable (fun l : ℕ => holdProb j l * (1 : ℝ)) := by
    intro j
    by_cases hj : 1 ≤ j
    · simpa using holdProb_summable_j j hj
    · have hj0 : j = 0 := by omega
      subst hj0
      have h0 : (fun l : ℕ => holdProb 0 l * (1 : ℝ)) = fun _ => (0 : ℝ) := by
        funext l
        rw [holdProb_zero l]
        simp
      rw [h0]
      exact summable_zero
  have hS : Summable (fun j : ℕ => ∑' l : ℕ, holdProb j l * (1 : ℝ)) := by
    have heq : (fun j : ℕ => ∑' l : ℕ, holdProb j l * (1 : ℝ))
        = (fun j : ℕ => if 1 ≤ j then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      funext j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj]
        have h1 : (∑' l : ℕ, holdProb j l * (1 : ℝ)) = ∑' l : ℕ, holdProb j l := by
          apply tsum_congr; intro l; rw [mul_one]
        rw [h1, holdProb_mass_j j hj]
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [heq]
    have h2 := (summable_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
    refine h2.congr (fun j => ?_)
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp
  have hjoint : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * (1 : ℝ))
      = ∑' j : ℕ, ∑' l : ℕ, holdProb j l * (1 : ℝ) :=
    holdProb_joint (fun _ => (1 : ℝ)) (fun _ => by norm_num) hper hS
  have hval : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * (1 : ℝ)) = 1 := by
    have h1 : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * (1 : ℝ))
        = ∑' j : ℕ, (if 1 ≤ j then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj]
        have h2 : (∑' l : ℕ, holdProb j l * (1 : ℝ)) = ∑' l : ℕ, holdProb j l := by
          apply tsum_congr; intro l; rw [mul_one]
        rw [h2, holdProb_mass_j j hj]
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [h1]
    have h2 : (∑' j : ℕ, (if 1 ≤ j then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0))
        = (1 / 4) * ∑' j : ℕ, (if 1 ≤ j then (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      rw [← Summable.tsum_mul_left (1 / 4 : ℝ) (summable_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num))]
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj]
        simp
    rw [h2, tsum_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  have h2 : (∑' v : ℕ × ℕ, holdProb v.1 v.2) = ∑' v : ℕ × ℕ, holdProb v.1 v.2 * (1 : ℝ) := by
    apply tsum_congr; intro v; rw [mul_one]
  rw [h2, hjoint, hval]

/-- Conjunct 2: mean first component `= 4`. -/
lemma holdProb_mean_j : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * (v.1 : ℝ)) = 4 := by
  have hper : ∀ j : ℕ, Summable (fun l : ℕ => holdProb j l * ((j, l).1 : ℝ)) := by
    intro j
    by_cases hj : 1 ≤ j
    · exact (holdProb_summable_j j hj).mul_right ((j : ℝ))
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [holdProb_zero, zero_mul]
      exact summable_zero
  have hS : Summable (fun j : ℕ => ∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ)) := by
    have heq : (fun j : ℕ => ∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ))
        = (fun j : ℕ => if 1 ≤ j then (j : ℝ) * (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      funext j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj]
        have h1 : (∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ)) = (j : ℝ) * ∑' l : ℕ, holdProb j l := by
          rw [← Summable.tsum_mul_left ((j : ℝ)) (holdProb_summable_j j hj)]
          apply tsum_congr
          intro l
          exact mul_comm _ _
        rw [h1, holdProb_mass_j j hj]
        ring
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [heq]
    have h2 := (summable_geom_shift_j (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
    refine h2.congr (fun j => ?_)
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp
  have hjoint : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * (v.1 : ℝ))
      = ∑' j : ℕ, ∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ) :=
    holdProb_joint (fun v => (v.1 : ℝ)) (fun _ => by positivity) hper hS
  have hval : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ)) = 4 := by
    have h1 : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ))
        = ∑' j : ℕ, (if 1 ≤ j then (j : ℝ) * (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj]
        have h2 : (∑' l : ℕ, holdProb j l * ((j, l).1 : ℝ)) = (j : ℝ) * ∑' l : ℕ, holdProb j l := by
          rw [← Summable.tsum_mul_left ((j : ℝ)) (holdProb_summable_j j hj)]
          apply tsum_congr
          intro l
          exact mul_comm _ _
        rw [h2, holdProb_mass_j j hj]
        ring
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [h1]
    have h2 : (∑' j : ℕ, (if 1 ≤ j then (j : ℝ) * (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0))
        = (1 / 4) * ∑' j : ℕ, (if 1 ≤ j then (j : ℝ) * (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      rw [← Summable.tsum_mul_left (1 / 4 : ℝ) (summable_geom_shift_j (3 / 4 : ℝ) (by norm_num) (by norm_num))]
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, ite_eq_left hj]
        ring
      · rw [ite_eq_right hj, ite_eq_right hj]
        simp
    rw [h2, tsum_geom_shift_j (3 / 4 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  rw [hjoint, hval]

/-- Conjunct 3: mean second component `= 16`. -/
lemma holdProb_mean_l : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * (v.2 : ℝ)) = 16 := by
  have hper : ∀ j : ℕ, Summable (fun l : ℕ => holdProb j l * ((j, l).2 : ℝ)) := by
    intro j
    by_cases hj : 1 ≤ j
    · exact holdProb_summable_j_w j hj
    · have hj0 : j = 0 := by omega
      subst hj0
      have h0 : ∀ l : ℕ, holdProb 0 l * ((0, l).2 : ℝ) = 0 := fun l => by
        rw [holdProb_zero l, zero_mul]
      simp only [h0]
      exact summable_zero
  have hS : Summable (fun j : ℕ => ∑' l : ℕ, holdProb j l * ((j, l).2 : ℝ)) := by
    have heq : (fun j : ℕ => ∑' l : ℕ, holdProb j l * ((j, l).2 : ℝ))
        = (fun j : ℕ => if 1 ≤ j then (1 / 4 : ℝ) * (((j - 1 : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ ((j - 1) - 1) + 3 * (3 / 4 : ℝ) ^ (j - 1)) else 0) := by
      funext j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, holdProb_weighted_j j hj]
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [heq]
    have hA := (summable_geom_shift_j_sub (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (13 / 4 : ℝ)
    have hB := (summable_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (3 : ℝ)
    have h3 := (hA.add hB).mul_left (1 / 4 : ℝ)
    refine h3.congr (fun j => ?_)
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
      simp
  have hjoint : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * (v.2 : ℝ))
      = ∑' j : ℕ, ∑' l : ℕ, holdProb j l * ((j, l).2 : ℝ) :=
    holdProb_joint (fun v => (v.2 : ℝ)) (fun _ => by positivity) hper hS
  have hval : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * ((j, l).2 : ℝ)) = 16 := by
    have h1 : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * ((j, l).2 : ℝ))
        = ∑' j : ℕ, (if 1 ≤ j then (1 / 4 : ℝ) * (((j - 1 : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ ((j - 1) - 1) + 3 * (3 / 4 : ℝ) ^ (j - 1)) else 0) := by
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, holdProb_weighted_j j hj]
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [h1]
    have hsum : Summable (fun j : ℕ => (13 / 4 : ℝ) * (if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ ((j - 1) - 1) else 0)
        + 3 * (if 1 ≤ j then (3 / 4 : ℝ) ^ (j - 1) else 0)) :=
      ((summable_geom_shift_j_sub (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (13 / 4 : ℝ)).add
        ((summable_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (3 : ℝ))
    have step1 : (∑' j : ℕ, (if 1 ≤ j then (1 / 4 : ℝ) * (((j - 1 : ℕ) : ℝ) * (13 / 4) * (3 / 4 : ℝ) ^ ((j - 1) - 1) + 3 * (3 / 4 : ℝ) ^ (j - 1)) else 0))
        = (1 / 4) * ∑' j : ℕ, ((13 / 4 : ℝ) * (if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ ((j - 1) - 1) else 0)
            + 3 * (if 1 ≤ j then (3 / 4 : ℝ) ^ (j - 1) else 0)) := by
      rw [← Summable.tsum_mul_left (1 / 4 : ℝ) hsum]
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
        ring
      · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
        simp
    have step2 : (∑' j : ℕ, ((13 / 4 : ℝ) * (if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ ((j - 1) - 1) else 0)
            + 3 * (if 1 ≤ j then (3 / 4 : ℝ) ^ (j - 1) else 0)))
        = (13 / 4) * ∑' j : ℕ, (if 1 ≤ j then ((j - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ ((j - 1) - 1) else 0)
          + 3 * ∑' j : ℕ, (if 1 ≤ j then (3 / 4 : ℝ) ^ (j - 1) else 0) := by
      rw [Summable.tsum_add
        ((summable_geom_shift_j_sub (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (13 / 4 : ℝ))
        ((summable_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num)).mul_left (3 : ℝ)),
        Summable.tsum_mul_left (13 / 4 : ℝ) (summable_geom_shift_j_sub (3 / 4 : ℝ) (by norm_num) (by norm_num)),
        Summable.tsum_mul_left (3 : ℝ) (summable_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num))]
    rw [step1, step2, tsum_geom_shift_j_sub (3 / 4 : ℝ) (by norm_num) (by norm_num),
      tsum_geom_shift (3 / 4 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  rw [hjoint, hval]

/-- Summability of the `g76` MGF (same comparison as inside `tsum_g76_r`). -/
lemma summable_g76_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 2) :
    Summable (fun b : ℕ => g76 b * r ^ b) :=
  Summable.of_nonneg_of_le
    (fun b => mul_nonneg (g76_nonneg b) (pow_nonneg hr0.le _))
    (fun b => mul_le_mul_of_nonneg_right (g76_le b) (pow_nonneg hr0.le _))
    (summable_pascalProb_r r hr0 hr1)

/-- Product of `g76 b * r^b` over a list factors as product times `r^sum`. -/
lemma list_prod_mul_rpow (bs : List ℕ) (r : ℝ) :
    (bs.map (fun b => g76 b * r ^ b)).prod = (bs.map g76).prod * r ^ bs.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

/-- `r`-weighted fiber equality for `holdProb`. -/
lemma holdProb_fiber_eq_r (r : ℝ) (j l : ℕ) (hj : 1 ≤ j) :
    holdProb j l * r ^ (j + l) = ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + l)) else 0) := by
  have h1 : holdProb j l * r ^ (j + l) = ((1 / 4 : ℝ) * r ^ (j + l)) * ∑' bs : List ℕ,
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0) := by
    rw [holdProb_eq_g76 j l hj]
    ring
  rw [h1, ← Summable.tsum_mul_left ((1 / 4 : ℝ) * r ^ (j + l)) (summable_g76_list_sum (j - 1) l)]
  apply tsum_congr
  intro bs
  by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

/-- The `g76` MGF is positive. -/
lemma g76_r_pos (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) :
    0 < ∑' b : ℕ, g76 b * r ^ b := by
  apply Summable.tsum_pos (summable_g76_r r hr0 hr2)
    (fun b => mul_nonneg (g76_nonneg b) (pow_nonneg (le_of_lt hr0) b)) 2
  have hg2 : g76 2 = 1 / 4 := by norm_num [g76, pascalProb]
  rw [hg2]
  positivity

/-- Per-`j` `r`-weighted HasSum for `holdProb`. -/
lemma holdProb_r_hasSum (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) (j : ℕ) (hj : 1 ≤ j) :
    HasSum (fun l : ℕ => holdProb j l * r ^ (j + l))
      ((r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1)) := by
  have hgr : ∀ b : ℕ, 0 ≤ g76 b * r ^ b := fun b => mul_nonneg (g76_nonneg b) (pow_nonneg (le_of_lt hr0) b)
  have hgs : Summable (fun b : ℕ => g76 b * r ^ b) := summable_g76_r r hr0 hr2
  have hlist : Summable (fun bs : List ℕ => if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + (bs.sum + 3))) else 0) := by
    have hs := (list_tsum_prod (fun b => g76 b * r ^ b) hgr hgs (j - 1)).1
    have hs2 := hs.mul_left ((1 / 4 : ℝ) * r ^ (j + 3))
    refine hs2.congr (fun bs => ?_)
    by_cases hlen : bs.length = j - 1
    · rw [ite_eq_left hlen, ite_eq_left hlen, list_prod_mul_rpow bs r]
      have hpow : r ^ (j + (bs.sum + 3)) = r ^ (j + 3) * r ^ bs.sum := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    · rw [ite_eq_right hlen, ite_eq_right hlen]
      simp
  have hfib := fiber_tsum (j - 1) (fun l => (1 / 4 : ℝ) * r ^ (j + l)) hlist
  have hlistval : (∑' bs : List ℕ, if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + (bs.sum + 3))) else 0)
      = (r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1) := by
    have h2 : (∑' bs : List ℕ, if bs.length = j - 1 then (bs.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + (bs.sum + 3))) else 0)
        = ((1 / 4 : ℝ) * r ^ (j + 3)) * ∑' bs : List ℕ, if bs.length = j - 1 then (bs.map (fun b => g76 b * r ^ b)).prod else 0 := by
      rw [← Summable.tsum_mul_left ((1 / 4 : ℝ) * r ^ (j + 3)) (list_tsum_prod (fun b => g76 b * r ^ b) hgr hgs (j - 1)).1]
      apply tsum_congr
      intro bs
      by_cases hlen : bs.length = j - 1
      · rw [ite_eq_left hlen, ite_eq_left hlen, list_prod_mul_rpow bs r]
        have hpow : r ^ (j + (bs.sum + 3)) = r ^ (j + 3) * r ^ bs.sum := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      · rw [ite_eq_right hlen, ite_eq_right hlen]
        simp
    rw [h2, (list_tsum_prod (fun b => g76 b * r ^ b) hgr hgs (j - 1)).2]
    ring
  have hHasU : HasSum (fun p : ℕ × List ℕ => if p.2.length = j - 1 ∧ (p.2.sum : ℤ) = (p.1 : ℤ) - 3 then (p.2.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + p.1)) else 0)
      ((r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1)) := by
    rw [← hlistval, ← hfib.2]
    exact hfib.1.hasSum
  have hfibU : ∀ l : ℕ, HasSum (fun bs : List ℕ => if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + l)) else 0)
      (holdProb j l * r ^ (j + l)) := by
    intro l
    have hs : Summable (fun bs : List ℕ => if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod * ((1 / 4 : ℝ) * r ^ (j + l)) else 0) := by
      have h := (summable_g76_list_sum (j - 1) l).mul_right ((1 / 4 : ℝ) * r ^ (j + l))
      refine h.congr (fun bs => ?_)
      by_cases hb : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
        simp
    rw [holdProb_fiber_eq_r r j l hj]
    exact hs.hasSum
  exact HasSum.prod_fiberwise hHasU hfibU

/-- Per-`j` `r`-weighted tsum value. -/
lemma holdProb_r_eq (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) (j : ℕ) (hj : 1 ≤ j) :
    (∑' l : ℕ, holdProb j l * r ^ (j + l))
      = (r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1) :=
  (holdProb_r_hasSum r hr0 hr2 j hj).tsum_eq

/-- Per-`j` summability of the `r`-weighted `holdProb`. -/
lemma holdProb_r_per_summable (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) :
    ∀ j : ℕ, Summable (fun l : ℕ => holdProb j l * r ^ (j + l)) := by
  intro j
  by_cases hj : 1 ≤ j
  · exact (holdProb_r_hasSum r hr0 hr2 j hj).summable
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [holdProb_zero, zero_mul]
    exact summable_zero

/-- `j`-series summability of the `r`-weighted `holdProb`. -/
lemma holdProb_r_series_summable (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2)
    (hGr : r * (∑' b : ℕ, g76 b * r ^ b) < 1) :
    Summable (fun j : ℕ => ∑' l : ℕ, holdProb j l * r ^ (j + l)) := by
  have heq : (fun j : ℕ => ∑' l : ℕ, holdProb j l * r ^ (j + l))
      = (fun j : ℕ => if 1 ≤ j then (r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1) else 0) := by
    funext j
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj, holdProb_r_eq r hr0 hr2 j hj]
    · rw [ite_eq_right hj]
      have hj0 : j = 0 := by omega
      subst hj0
      simp [holdProb_zero]
  rw [heq]
  have hgeo := summable_geom_shift (r * (∑' b : ℕ, g76 b * r ^ b))
    (mul_pos hr0 (g76_r_pos r hr0 hr2)) hGr
  have h2 := hgeo.mul_left (r ^ 4 / 4)
  refine h2.congr (fun j => ?_)
  by_cases hj : 1 ≤ j
  · rw [ite_eq_left hj, ite_eq_left hj, mul_pow]
    have hpow : r ^ (j + 3) = r ^ 4 * r ^ (j - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  · rw [ite_eq_right hj, ite_eq_right hj]
    simp

/-- Joint MGF of Hold. -/
lemma holdProb_mgf (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2)
    (hGr : r * (∑' b : ℕ, g76 b * r ^ b) < 1) :
    (∑' v : ℕ × ℕ, holdProb v.1 v.2 * r ^ (v.1 + v.2))
      = (r ^ 4 / 4) / (1 - r * (∑' b : ℕ, g76 b * r ^ b)) := by
  have hjoint : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * r ^ (v.1 + v.2))
      = ∑' j : ℕ, ∑' l : ℕ, holdProb j l * r ^ (j + l) :=
    holdProb_joint (fun v => r ^ (v.1 + v.2)) (fun _ => pow_nonneg (le_of_lt hr0) _)
      (holdProb_r_per_summable r hr0 hr2) (holdProb_r_series_summable r hr0 hr2 hGr)
  have hval : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * r ^ (j + l))
      = (r ^ 4 / 4) / (1 - r * (∑' b : ℕ, g76 b * r ^ b)) := by
    have h1 : (∑' j : ℕ, ∑' l : ℕ, holdProb j l * r ^ (j + l))
        = ∑' j : ℕ, (if 1 ≤ j then (r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1) else 0) := by
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, holdProb_r_eq r hr0 hr2 j hj]
      · rw [ite_eq_right hj]
        have hj0 : j = 0 := by omega
        subst hj0
        simp [holdProb_zero]
    rw [h1]
    have h2 : (∑' j : ℕ, (if 1 ≤ j then (r ^ (j + 3) / 4) * (∑' b : ℕ, g76 b * r ^ b) ^ (j - 1) else 0))
        = (r ^ 4 / 4) * ∑' j : ℕ, (if 1 ≤ j then (r * (∑' b : ℕ, g76 b * r ^ b)) ^ (j - 1) else 0) := by
      rw [← Summable.tsum_mul_left (r ^ 4 / 4) (summable_geom_shift (r * (∑' b : ℕ, g76 b * r ^ b)) (mul_pos hr0 (g76_r_pos r hr0 hr2)) hGr)]
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j
      · rw [ite_eq_left hj, ite_eq_left hj, mul_pow]
        have hpow : r ^ (j + 3) = r ^ 4 * r ^ (j - 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      · rw [ite_eq_right hj, ite_eq_right hj]
        simp
    rw [h2, tsum_geom_shift (r * (∑' b : ℕ, g76 b * r ^ b)) (mul_pos hr0 (g76_r_pos r hr0 hr2)) hGr]
    rw [div_eq_mul_inv]
    ring
  rw [hjoint, hval]

/-- Summability of the joint MGF (its closed form is nonzero). -/
lemma holdProb_mgf_summable (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2)
    (hGr : r * (∑' b : ℕ, g76 b * r ^ b) < 1) :
    Summable (fun v : ℕ × ℕ => holdProb v.1 v.2 * r ^ (v.1 + v.2)) := by
  by_contra hns
  have h0 := tsum_eq_zero_of_not_summable hns
  rw [holdProb_mgf r hr0 hr2 hGr] at h0
  have hpos : (0 : ℝ) < (r ^ 4 / 4) / (1 - r * (∑' b : ℕ, g76 b * r ^ b)) := by
    apply div_pos
    · positivity
    · linarith [hGr]
  exact (ne_of_gt hpos) h0

/-- `holdProb` is summable (its total mass is `1`). -/
lemma holdProb_summable : Summable (fun v : ℕ × ℕ => holdProb v.1 v.2) := by
  by_contra hns
  have h0 := tsum_eq_zero_of_not_summable hns
  rw [holdProb_total_mass] at h0
  exact one_ne_zero h0


/-- Corrected tail: exponential tail WITH a leading constant (the as-stated form is false). -/
lemma holdProb_tail_corrected :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
      (∑' v : ℕ × ℕ, if (v.1 : ℝ) + (v.2 : ℝ) ≥ lam then holdProb v.1 v.2 else 0)
        ≤ C * Real.exp (-c₀ * lam) := by
  set r : ℝ := 65 / 64 with hr
  have hr0 : 0 < r := by norm_num [hr]
  have hr1 : (1 : ℝ) < r := by norm_num [hr]
  have hr2 : r < 2 := by norm_num [hr]
  have hG : (∑' b : ℕ, g76 b * r ^ b) = (r / 2) ^ 2 / (1 - r / 2) ^ 2 - r ^ 3 / 4 :=
    tsum_g76_r r hr0 hr2
  have hGr : r * (∑' b : ℕ, g76 b * r ^ b) < 1 := by
    rw [hG]
    norm_num [hr]
  have hC0 : (0 : ℝ) < (r ^ 4 / 4) / (1 - r * (∑' b : ℕ, g76 b * r ^ b)) := by
    apply div_pos
    · positivity
    · linarith [hGr]
  refine ⟨(r ^ 4 / 4) / (1 - r * (∑' b : ℕ, g76 b * r ^ b)), Real.log r, hC0, Real.log_pos hr1, fun lam hlam => ?_⟩
  have hsumMGF := holdProb_mgf_summable r hr0 hr2 hGr
  have htailS : Summable (fun v : ℕ × ℕ => if (v.1 : ℝ) + (v.2 : ℝ) ≥ lam then holdProb v.1 v.2 else 0) := by
    apply Summable.of_nonneg_of_le
      (fun v => by
        by_cases h : (v.1 : ℝ) + (v.2 : ℝ) ≥ lam
        · rw [ite_eq_left h]
          exact holdProb_nonneg _ _
        · rw [ite_eq_right h])
      (fun v => by
        by_cases h : (v.1 : ℝ) + (v.2 : ℝ) ≥ lam
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          exact holdProb_nonneg _ _)
      holdProb_summable
  have hfactor : ∀ v : ℕ × ℕ, (v.1 : ℝ) + (v.2 : ℝ) ≥ lam →
      (1 : ℝ) ≤ r ^ (v.1 + v.2) * r ^ (-lam) := by
    intro v hv
    have h1 : r ^ (v.1 + v.2) = r ^ (((v.1 + v.2 : ℕ) : ℝ)) :=
      (Real.rpow_natCast r (v.1 + v.2)).symm
    rw [h1, ← Real.rpow_add hr0]
    apply Real.one_le_rpow hr1.le
    have hcast : ((v.1 + v.2 : ℕ) : ℝ) = (v.1 : ℝ) + (v.2 : ℝ) := by push_cast; ring
    rw [hcast]
    linarith [hv]
  have hle : (∑' v : ℕ × ℕ, if (v.1 : ℝ) + (v.2 : ℝ) ≥ lam then holdProb v.1 v.2 else 0)
      ≤ ∑' v : ℕ × ℕ, holdProb v.1 v.2 * r ^ (v.1 + v.2) * r ^ (-lam) := by
    apply Summable.tsum_le_tsum
    · intro v
      by_cases hv : (v.1 : ℝ) + (v.2 : ℝ) ≥ lam
      · rw [ite_eq_left hv]
        have hf := hfactor v hv
        calc holdProb v.1 v.2 = holdProb v.1 v.2 * 1 := (mul_one _).symm
          _ ≤ holdProb v.1 v.2 * (r ^ (v.1 + v.2) * r ^ (-lam)) :=
            mul_le_mul_of_nonneg_left hf (holdProb_nonneg _ _)
          _ = holdProb v.1 v.2 * r ^ (v.1 + v.2) * r ^ (-lam) := by ring
      · rw [ite_eq_right hv]
        exact mul_nonneg (mul_nonneg (holdProb_nonneg _ _) (pow_nonneg (le_of_lt hr0) _))
          (Real.rpow_nonneg (le_of_lt hr0) _)
    · exact htailS
    · exact hsumMGF.mul_right _
  have hRHS : (∑' v : ℕ × ℕ, holdProb v.1 v.2 * r ^ (v.1 + v.2) * r ^ (-lam))
      = (∑' v : ℕ × ℕ, holdProb v.1 v.2 * r ^ (v.1 + v.2)) * r ^ (-lam) :=
    Summable.tsum_mul_right _ hsumMGF
  rw [hRHS, holdProb_mgf r hr0 hr2 hGr] at hle
  have hexp : r ^ (-lam) = Real.exp (-Real.log r * lam) := by
    rw [Real.rpow_def_of_pos hr0]
    congr 1
    ring
  rw [hexp] at hle
  exact hle

/-- Lemma 7.6 (basic properties of the holding time): total mass 1, mean
`(4, 16)`, and an exponential tail. (The non-degeneracy — not supported in
any coset of a proper subgroup of `ℤ²` — is the remaining hypothesis of
Lemma 2.2; it is consumed only by `holdChernoff`.) -/
theorem lemma_7_6 :
    (∑' v : ℕ × ℕ, holdProb v.1 v.2) = 1 ∧
    (∑' v : ℕ × ℕ, holdProb v.1 v.2 * v.1) = 4 ∧
    (∑' v : ℕ × ℕ, holdProb v.1 v.2 * v.2) = 16 ∧
    -- The leading constant `C` is needed: `Hold` always has `J + L ≥ 4`
    -- (first component `≥ 1`, second `≥ 3`), so the tail is `1` for `λ ≤ 4`
    -- while `Real.exp (-c₀ * lam) < 1`; the unadorned form is false (at `lam = 1`).
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
      (∑' v : ℕ × ℕ,
        if (v.1 : ℝ) + (v.2 : ℝ) ≥ lam then holdProb v.1 v.2 else 0)
        ≤ C * Real.exp (-c₀ * lam) := by
  exact ⟨holdProb_total_mass, holdProb_mean_j, holdProb_mean_l, holdProb_tail_corrected⟩

/-- Lemma 7.2 (cancellation for white points): at a white point, the
conditional expectation `f(x, 3)` has norm `|cos πθ| ≤ exp(-ε²)`. Here it
is stated directly in terms of the character value: `f(x, 3)` is
`(1 + χ(2x))/2` (the two cases `(a₁, a₂) = (1, 2), (2, 1)`), and
`χ(2x) = chiVal n ξ j l` for `x = 3^{2j-2}·2^{-l}`. -/
theorem lemma_7_2 (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    1 ≤ j → j ≤ n / 2 → isWhite n ξ j l →
    ‖(1 + chiVal n ξ j l) / 2‖ ≤ Real.exp (-(fourierEps ^ 2)) := by
  intro _ _ hw
  set q : ℚ := (((ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1)))).val : ℚ) / (3 ^ n : ℚ)) with hqdef
  have hθbound : |(theta n ξ j l : ℝ)| ≤ 1 / 2 := by
    have hθ : |theta n ξ j l| ≤ 1 / 2 := by
      show |signedFract q| ≤ 1 / 2
      unfold signedFract
      split_ifs with hf
      · rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact hf
      · have h1 := Int.fract_nonneg q
        have h2 := Int.fract_lt_one q
        have h3 : Int.fract q - 1 ≤ 0 := by linarith
        rw [abs_of_nonpos h3]
        linarith
    have h2 : ((|theta n ξ j l| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hθ
    push_cast at h2
    exact h2
  have hwhite : (1 : ℝ) / 100 < |(theta n ξ j l : ℝ)| := by
    have hw' := hw
    simp only [isWhite, isBlack, fourierEps] at hw'
    have h := not_le.mp hw'
    rwa [Rat.cast_abs] at h
  have hnorm : ‖(1 + chiVal n ξ j l) / 2‖
      = |Real.cos (Real.pi * (theta n ξ j l : ℝ))| := by
    rw [chiVal_eq_exp_theta]
    have harg : (-2 * Real.pi * Complex.I * (theta n ξ j l : ℂ))
        = (((-(2 * (Real.pi * (theta n ξ j l : ℝ))) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have hform : (1 + ((Real.cos (2 * (Real.pi * (theta n ξ j l : ℝ))) : ℂ)
          + (((-Real.sin (2 * (Real.pi * (theta n ξ j l : ℝ))) : ℝ) : ℂ)) * Complex.I)) / 2
        = (((1 + Real.cos (2 * (Real.pi * (theta n ξ j l : ℝ)))) / 2 : ℝ) : ℂ)
          + (((-(Real.sin (2 * (Real.pi * (theta n ξ j l : ℝ)))) / 2 : ℝ)) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hform, Complex.norm_add_mul_I]
    have hsq : ((1 + Real.cos (2 * (Real.pi * (theta n ξ j l : ℝ)))) / 2) ^ 2
          + (-(Real.sin (2 * (Real.pi * (theta n ξ j l : ℝ)))) / 2) ^ 2
        = (Real.cos (Real.pi * (theta n ξ j l : ℝ))) ^ 2 := by
      have h1 : (1 + Real.cos (2 * (Real.pi * (theta n ξ j l : ℝ)))) / 2
          = (Real.cos (Real.pi * (theta n ξ j l : ℝ))) ^ 2 := by
        rw [Real.cos_sq]
        ring
      have h2 : Real.sin (2 * (Real.pi * (theta n ξ j l : ℝ)))
          = 2 * Real.sin (Real.pi * (theta n ξ j l : ℝ))
            * Real.cos (Real.pi * (theta n ξ j l : ℝ)) :=
        Real.sin_two_mul (Real.pi * (theta n ξ j l : ℝ))
      rw [h1, h2]
      have h3 : (Real.sin (Real.pi * (theta n ξ j l : ℝ))) ^ 2
          + (Real.cos (Real.pi * (theta n ξ j l : ℝ))) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (Real.pi * (theta n ξ j l : ℝ))
      have h4 : (-(2 * Real.sin (Real.pi * (theta n ξ j l : ℝ))
            * Real.cos (Real.pi * (theta n ξ j l : ℝ))) / 2) ^ 2
          = (Real.sin (Real.pi * (theta n ξ j l : ℝ))) ^ 2
            * (Real.cos (Real.pi * (theta n ξ j l : ℝ))) ^ 2 := by ring
      rw [h4]
      linear_combination (Real.cos (Real.pi * (theta n ξ j l : ℝ))) ^ 2 * h3
    rw [hsq, Real.sqrt_sq_eq_abs]
  rw [hnorm]
  have htbound : |Real.pi * (theta n ξ j l : ℝ)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h := mul_le_mul_of_nonneg_left hθbound Real.pi_pos.le
    have h2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [h2] at h
    exact h
  have hcosnn : 0 ≤ Real.cos (Real.pi * (theta n ξ j l : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp htbound)
  rw [abs_of_nonneg hcosnn]
  have hcosle : Real.cos (Real.pi * (theta n ξ j l : ℝ)) ≤ Real.cos (Real.pi / 100) := by
    have h1 : Real.pi * |(theta n ξ j l : ℝ)| ≤ Real.pi := by
      have h := mul_le_mul_of_nonneg_left hθbound Real.pi_pos.le
      have h2 : Real.pi * (1 / 2 : ℝ) ≤ Real.pi := by
        have := Real.pi_pos
        linarith
      linarith [h, h2]
    have h2 : Real.pi / 100 ≤ Real.pi * |(theta n ξ j l : ℝ)| := by
      have h := mul_le_mul_of_nonneg_left hwhite.le Real.pi_pos.le
      have h3 : Real.pi * (1 / 100 : ℝ) = Real.pi / 100 := by ring
      rw [h3] at h
      exact h
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 100)
      (y := Real.pi * |(theta n ξ j l : ℝ)|) (by positivity) h1 h2
    have h4 : Real.cos (Real.pi * (theta n ξ j l : ℝ))
        = Real.cos (Real.pi * |(theta n ξ j l : ℝ)|) := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
    rw [h4]
    exact h3
  have hfinal : Real.cos (Real.pi / 100) ≤ Real.exp (-(fourierEps ^ 2)) := by
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcos := Real.cos_le_one_sub_mul_cos_sq (x := Real.pi / 100) (by
      rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 100)]
      have := Real.pi_pos
      linarith)
    have heq : (2 : ℝ) / Real.pi ^ 2 * (Real.pi / 100) ^ 2 = 1 / 5000 := by
      field_simp
      ring
    rw [heq] at hcos
    have hfe : fourierEps ^ 2 = (1 : ℝ) / 10000 := by
      show ((1 : ℝ) / 100) ^ 2 = 1 / 10000
      norm_num
    have hexp : (1 : ℝ) - 1 / 5000 ≤ Real.exp (-(fourierEps ^ 2)) := by
      rw [hfe]
      have h := Real.add_one_le_exp (-(1 / 10000 : ℝ))
      linarith
    exact le_trans hcos hexp
  exact le_trans hcosle hfinal

/-! ### Helpers for `lemma_7_4` (transplanted 2026-12-06)

Proved in scratch (`Scratch74`) against the restated Option A
statement; transplanted verbatim. The block is wrapped in a
`section` so the `attribute [local instance]` below stays scoped
to these helpers. -/

section Lemma74Helpers


/-! ### `signedFract` infrastructure

`signedFract r` is the unique element of `r + ℤ` in `(-1/2, 1/2]`. -/

/-- `signedFract r > -1/2`. -/
lemma neg_half_lt_signedFract (r : ℚ) : -1 / 2 < signedFract r := by
  unfold signedFract
  by_cases h : Int.fract r ≤ 1 / 2
  · rw [ite_eq_left h]
    have := Int.fract_nonneg r
    linarith
  · rw [ite_eq_right h]
    have := Int.fract_lt_one r
    linarith

/-- `signedFract r ≤ 1/2`. -/
lemma signedFract_le_half (r : ℚ) : signedFract r ≤ 1 / 2 := by
  unfold signedFract
  by_cases h : Int.fract r ≤ 1 / 2
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]
    have := Int.fract_lt_one r
    linarith

/-- `r` differs from `signedFract r` by an integer. -/
lemma exists_int_eq_signedFract_add (r : ℚ) :
    ∃ k : ℤ, r = signedFract r + k := by
  unfold signedFract
  by_cases h : Int.fract r ≤ 1 / 2
  · rw [ite_eq_left h]
    exact ⟨⌊r⌋, by rw [Int.fract]; ring⟩
  · rw [ite_eq_right h]
    refine ⟨⌊r⌋ + 1, ?_⟩
    rw [Int.fract]; push_cast; ring

/-- Uniqueness: an element of `(-1/2, 1/2]` in the coset `r + ℤ` is
`signedFract r`. -/
lemma signedFract_eq_of_mem {r s : ℚ} (h1 : -1 / 2 < s) (h2 : s ≤ 1 / 2)
    (h : ∃ k : ℤ, r = s + k) : signedFract r = s := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := exists_int_eq_signedFract_add r
  have hkm : (k : ℚ) - m = signedFract r - s := by linarith [hm, hk]
  have hb1 := neg_half_lt_signedFract r
  have hb2 := signedFract_le_half r
  have hlt : |(k : ℚ) - m| < 1 := by
    rw [hkm, abs_lt]; constructor <;> linarith
  have hkm0 : k - m = 0 := by
    by_contra hne
    have h1' : (1 : ℚ) ≤ |(k : ℚ) - m| := by
      have h2' : (1 : ℤ) ≤ |k - m| := Int.one_le_abs hne
      have h3' : ((|k - m| : ℤ) : ℚ) = |(k : ℚ) - m| := by push_cast; ring
      rw [← h3']; exact_mod_cast h2'
    linarith
  have hkm' : (k : ℚ) = m := by exact_mod_cast sub_eq_zero.mp hkm0
  linarith [hm, hk]

/-- `signedFract r = r` for `r ∈ (-1/2, 1/2]`. -/
lemma signedFract_eq_self {r : ℚ} (h1 : -1 / 2 < r) (h2 : r ≤ 1 / 2) :
    signedFract r = r :=
  signedFract_eq_of_mem h1 h2 ⟨0, by simp⟩

/-- `signedFract` is invariant under integer shifts. -/
lemma signedFract_add_int (r : ℚ) (k : ℤ) :
    signedFract (r + k) = signedFract r := by
  obtain ⟨m, hm⟩ := exists_int_eq_signedFract_add r
  exact signedFract_eq_of_mem (neg_half_lt_signedFract r)
    (signedFract_le_half r) ⟨m + k, by push_cast; linear_combination hm⟩

/-- No-wrap: multiplying by a natural `F` does not wrap `signedFract`
provided the product stays strictly inside `(-1/2, 1/2)`.
(Natural `F` is essential: false for general rational `F`.) -/
lemma signedFract_nat_mul_of_small (F : ℕ) (r : ℚ)
    (h : |(F : ℚ) * signedFract r| < 1 / 2) :
    signedFract ((F : ℚ) * r) = (F : ℚ) * signedFract r := by
  obtain ⟨k, hk⟩ := exists_int_eq_signedFract_add r
  refine signedFract_eq_of_mem ?_ ?_ ⟨(F : ℤ) * k, ?_⟩
  · have := neg_lt_of_abs_lt h; linarith
  · have := lt_of_abs_lt h; linarith
  · push_cast
    linear_combination (F : ℚ) * hk

/-- Congruence form: `signedFract (F * r) ≡ F * signedFract r (mod ℤ)`
for natural `F`. -/
lemma signedFract_nat_mul_sub (F : ℕ) (r : ℚ) :
    ∃ k : ℤ, signedFract ((F : ℚ) * r) = (F : ℚ) * signedFract r + k := by
  obtain ⟨k, hk⟩ := exists_int_eq_signedFract_add r
  obtain ⟨m, hm⟩ := exists_int_eq_signedFract_add ((F : ℚ) * r)
  refine ⟨(F : ℤ) * k - m, ?_⟩
  have hcast : (((F : ℤ) * k - m : ℤ) : ℚ) = (F : ℚ) * (k : ℚ) - (m : ℚ) := by
    push_cast; ring
  rw [hcast]
  have hFr : (F : ℚ) * r = (F : ℚ) * signedFract r + (F : ℚ) * (k : ℚ) := by
    linear_combination (F : ℚ) * hk
  linarith [hm, hFr]

/-! ### θ step congruences -/

/-- The element of `ZMod (3^n)` whose signed angle is `theta n ξ j l`. -/
noncomputable def thetaVal (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    ZMod (3 ^ n) :=
  ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1)))

lemma theta_eq_signedFract (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    theta n ξ j l
      = signedFract (((thetaVal n ξ j l).val : ℚ) / (3 ^ n : ℚ)) := rfl

lemma neg_half_lt_theta (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    -1 / 2 < theta n ξ j l :=
  neg_half_lt_signedFract _

lemma theta_le_half (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    theta n ξ j l ≤ 1 / 2 :=
  signedFract_le_half _

/-- `twoZPow` steps up by one factor of 2 (2 is a unit mod `3 ^ n`).
(Copied from the proof of `chiVal_step_l` in TaoFourier.) -/
lemma twoZPow_succ (n : ℕ) (k : ℤ) : twoZPow n (k + 1) = 2 * twoZPow n k := by
  have h2unit : IsUnit (2 : ZMod (3 ^ n)) := by
    rw [show (2 : ZMod (3 ^ n)) = ((2 : ℕ) : ZMod (3 ^ n)) by norm_cast]
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_right.mpr (Odd.pow (by decide : Odd 3))).symm
  have h2inv : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ h2unit
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]
    unfold twoZPow
    rw [ite_eq_left (by exact_mod_cast Nat.zero_le (m + 1)),
      ite_eq_left (by exact_mod_cast Nat.zero_le m),
      Int.natAbs_natCast, Int.natAbs_natCast, pow_succ]
    ring
  · by_cases hk1 : k = -1
    · subst hk1
      have e0 : twoZPow n ((-1 : ℤ) + 1) = 1 := by
        have h01 : (-1 : ℤ) + 1 = 0 := by norm_num
        rw [h01]
        unfold twoZPow
        rw [ite_eq_left (le_refl (0 : ℤ))]
        simp
      have e1 : twoZPow n (-1 : ℤ) = (2 : ZMod (3 ^ n))⁻¹ := by
        unfold twoZPow
        rw [ite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1)]
        simp
      rw [e0, e1]
      exact h2inv.symm
    · obtain ⟨m, rfl, hm2⟩ : ∃ m : ℕ, k = -((m : ℤ)) ∧ 2 ≤ m := by
        refine ⟨(-k).toNat, by omega, by omega⟩
      have h1 : (-((m : ℤ)) + 1) = -(((m - 1 : ℕ) : ℤ)) := by
        omega
      rw [h1]
      unfold twoZPow
      rw [ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -(((m - 1 : ℕ) : ℤ))),
        ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -((m : ℤ)))]
      rw [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      have hpow : (2 : ZMod (3 ^ n))⁻¹ ^ m
          = (2 : ZMod (3 ^ n))⁻¹ ^ (m - 1) * (2 : ZMod (3 ^ n))⁻¹ := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [hpow, show (2 : ZMod (3 ^ n)) * ((2 : ZMod (3 ^ n))⁻¹ ^ (m - 1) * (2 : ZMod (3 ^ n))⁻¹)
          = (2 : ZMod (3 ^ n))⁻¹ ^ (m - 1) * ((2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹) by ring,
        h2inv, mul_one]

lemma thetaVal_succ_j (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 1 ≤ j)
    (l : ℤ) : thetaVal n ξ (j + 1) l = 9 * thetaVal n ξ j l := by
  have h9 : (3 : ZMod (3 ^ n)) ^ (2 * (j + 1) - 2)
      = 9 * (3 : ZMod (3 ^ n)) ^ (2 * j - 2) := by
    have he : 2 * (j + 1) - 2 = (2 * j - 2) + 2 := by omega
    rw [he, pow_add, show (3 : ZMod (3 ^ n)) ^ 2 = 9 by norm_num]
    ring
  unfold thetaVal
  rw [h9]; ring

lemma thetaVal_pred_l (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    thetaVal n ξ j (l - 1) = 2 * thetaVal n ξ j l := by
  have h1 : (-((l - 1) - 1) : ℤ) = -(l - 1) + 1 := by ring
  unfold thetaVal
  rw [h1, twoZPow_succ]; ring

/-- Multiplying the underlying `ZMod (3^n)` element by a natural `m`
multiplies the angle argument by `m`, up to an integer shift. -/
lemma signedFract_val_nat_mul (n m : ℕ) (v : ZMod (3 ^ n)) :
    signedFract ((((m : ZMod (3 ^ n)) * v).val : ℚ) / (3 ^ n : ℚ))
      = signedFract ((m : ℚ) * ((v.val : ℚ) / (3 ^ n : ℚ))) := by
  have hN : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  have h1 : (m : ZMod (3 ^ n)) * v = ((m * v.val : ℕ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val v]
    push_cast
    ring
  rw [h1, ZMod.val_natCast]
  have h2 : (m : ℚ) * ((v.val : ℚ) / (3 ^ n : ℚ))
      = (((m * v.val) % 3 ^ n : ℕ) : ℚ) / (3 ^ n : ℚ)
        + ((((m * v.val) / 3 ^ n : ℕ) : ℤ) : ℚ) := by
    have hN' : (3 : ℚ) ^ n ≠ 0 := by positivity
    have hdiv : ((m * v.val : ℕ) : ℚ)
        = (((m * v.val) % 3 ^ n : ℕ) : ℚ)
          + (3 ^ n : ℚ) * (((m * v.val) / 3 ^ n : ℕ) : ℚ) := by
      have h := (Nat.mod_add_div (m * v.val) (3 ^ n)).symm
      have h' : ((m * v.val : ℕ) : ℚ)
          = (((m * v.val) % 3 ^ n + 3 ^ n * ((m * v.val) / 3 ^ n) : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [h']
      push_cast
      ring
    rw [← mul_div_assoc,
      show (m : ℚ) * (v.val : ℚ) = ((m * v.val : ℕ) : ℚ) by push_cast; ring,
      hdiv]
    rw [add_div, mul_div_cancel_left₀ _ hN']
    norm_cast
  rw [h2, signedFract_add_int]

/-- (7.13) for `theta`: stepping `j` up multiplies the angle by 9 mod ℤ. -/
lemma theta_succ_j (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 1 ≤ j) (l : ℤ) :
    ∃ k : ℤ, theta n ξ (j + 1) l = 9 * theta n ξ j l + k := by
  obtain ⟨k, hk⟩ := signedFract_nat_mul_sub 9
    (((thetaVal n ξ j l).val : ℚ) / (3 ^ n : ℚ))
  refine ⟨k, ?_⟩
  rw [theta_eq_signedFract, theta_eq_signedFract, thetaVal_succ_j n ξ hj l,
    show (9 : ZMod (3 ^ n)) = ((9 : ℕ) : ZMod (3 ^ n)) by norm_cast,
    signedFract_val_nat_mul, hk]
  norm_num

/-- (7.14) for `theta`: stepping `l` down multiplies the angle by 2 mod ℤ. -/
lemma theta_pred_l (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    ∃ k : ℤ, theta n ξ j (l - 1) = 2 * theta n ξ j l + k := by
  obtain ⟨k, hk⟩ := signedFract_nat_mul_sub 2
    (((thetaVal n ξ j l).val : ℚ) / (3 ^ n : ℚ))
  refine ⟨k, ?_⟩
  rw [theta_eq_signedFract, theta_eq_signedFract, thetaVal_pred_l n ξ j l,
    show (2 : ZMod (3 ^ n)) = ((2 : ℕ) : ZMod (3 ^ n)) by norm_cast,
    signedFract_val_nat_mul, hk]
  norm_num

/-- Iterated `j`-step: `theta (j+d) ≡ 9^d · theta j (mod ℤ)`. -/
lemma theta_add_j (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 1 ≤ j) (l : ℤ)
    (d : ℕ) :
    ∃ k : ℤ, theta n ξ (j + d) l = (9 ^ d : ℚ) * theta n ξ j l + k := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := theta_succ_j n ξ (show 1 ≤ j + d by omega) l
    refine ⟨9 * k + k', ?_⟩
    have h1 : j + (d + 1) = (j + d) + 1 := by ring
    rw [h1, hk', hk, pow_succ]
    push_cast
    ring

/-- Iterated `l`-step: `theta (l-d) ≡ 2^d · theta l (mod ℤ)`. -/
lemma theta_sub_l (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) (d : ℕ) :
    ∃ k : ℤ, theta n ξ j (l - d) = (2 ^ d : ℚ) * theta n ξ j l + k := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := theta_pred_l n ξ j (l - d)
    refine ⟨2 * k + k', ?_⟩
    have h1 : l - ((d + 1 : ℕ) : ℤ) = (l - d) - 1 := by push_cast; ring
    rw [h1, hk', hk, pow_succ]
    push_cast
    ring

/-- (7.12): `theta j' l' ≡ 9^(j'-j) · 2^(l-l') · theta j l (mod ℤ)`
for `j ≤ j'`, `l' ≤ l`. -/
lemma theta_iter (n : ℕ) (ξ : ZMod (3 ^ n)) {j j' : ℕ} {l l' : ℤ}
    (hj : 1 ≤ j) (hjj : j ≤ j') (hll : l' ≤ l) :
    ∃ k : ℤ, theta n ξ j' l'
      = ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ) * theta n ξ j l + k := by
  obtain ⟨k1, hk1⟩ := theta_add_j n ξ hj l' (j' - j)
  obtain ⟨k2, hk2⟩ := theta_sub_l n ξ j l (l - l').toNat
  have hl : l - ((l - l').toNat : ℤ) = l' := by
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ l - l')]
    ring
  rw [hl] at hk2
  have hjj' : j + (j' - j) = j' := by omega
  rw [hjj'] at hk1
  refine ⟨(9 ^ (j' - j) : ℤ) * k2 + k1, ?_⟩
  rw [hk1, hk2]
  push_cast
  ring

/-! ### No-wrap corollaries -/

/-- If `s = t + k` with `s ∈ (-1/2, 1/2]`, `|t| < 1/2`, `k : ℤ`, then
`k = 0`. -/
lemma int_eq_zero_of_mem {s t : ℚ} {k : ℤ} (h : s = t + k)
    (hs1 : -1 / 2 < s) (hs2 : s ≤ 1 / 2) (ht : |t| < 1 / 2) : k = 0 := by
  by_contra hne
  have h1' : (1 : ℚ) ≤ |(k : ℚ)| := by
    have h2' : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    have h3' : ((|k| : ℤ) : ℚ) = |(k : ℚ)| := by push_cast; ring
    rw [← h3']; exact_mod_cast h2'
  have hlt : |(k : ℚ)| < 1 := by
    have e : (k : ℚ) = s - t := by linarith [h]
    rw [e]
    calc |s - t| ≤ |s| + |t| := abs_sub s t
      _ < 1 / 2 + 1 / 2 := by
          apply add_lt_add_of_le_of_lt _ ht
          rw [abs_le]; constructor <;> linarith
      _ = 1 := by norm_num
  linarith

/-- No-wrap `j`-step. Strict `< 1/18` is needed: at `theta = -1/18`,
`9 * theta = -1/2` wraps to `+1/2`. Black points (`|theta| ≤ 1/100`)
are well inside. -/
lemma theta_succ_j_of_small (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 1 ≤ j)
    (l : ℤ) (h : |theta n ξ j l| < 1 / 18) :
    theta n ξ (j + 1) l = 9 * theta n ξ j l := by
  obtain ⟨k, hk⟩ := theta_succ_j n ξ hj l
  have h9 : |9 * theta n ξ j l| < 1 / 2 := by
    rw [abs_mul]
    norm_num
    linarith [h]
  have hk0 := int_eq_zero_of_mem hk (neg_half_lt_theta n ξ (j + 1) l)
    (theta_le_half n ξ (j + 1) l) h9
  rw [hk, hk0]; simp

/-- No-wrap `l`-step. Strict `< 1/4` for the same boundary reason. -/
lemma theta_pred_l_of_small (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (h : |theta n ξ j l| < 1 / 4) :
    theta n ξ j (l - 1) = 2 * theta n ξ j l := by
  obtain ⟨k, hk⟩ := theta_pred_l n ξ j l
  have h2 : |2 * theta n ξ j l| < 1 / 2 := by
    rw [abs_mul]
    norm_num
    linarith [h]
  have hk0 := int_eq_zero_of_mem hk (neg_half_lt_theta n ξ j (l - 1))
    (theta_le_half n ξ j (l - 1)) h2
  rw [hk, hk0]; simp

/-- No-wrap iterated step (signed form): if
`F * |theta j l| < 1/2` for `F = 9^(j'-j) · 2^(l-l')`, then
`theta j' l' = F * theta j l` exactly. -/
lemma theta_iter_of_small (n : ℕ) (ξ : ZMod (3 ^ n)) {j j' : ℕ} {l l' : ℤ}
    (hj : 1 ≤ j) (hjj : j ≤ j') (hll : l' ≤ l)
    (h : ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ)
        * |theta n ξ j l| < 1 / 2) :
    theta n ξ j' l'
      = ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ) * theta n ξ j l := by
  obtain ⟨k, hk⟩ := theta_iter n ξ hj hjj hll
  have hF : (0 : ℚ)
      ≤ ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ) := by positivity
  have ht : |((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ)
      * theta n ξ j l| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hF]; exact h
  have hk0 := int_eq_zero_of_mem hk (neg_half_lt_theta n ξ j' l')
    (theta_le_half n ξ j' l') ht
  rw [hk, hk0]; simp

/-- No-wrap iterated step (absolute-value form). -/
lemma theta_abs_iter (n : ℕ) (ξ : ZMod (3 ^ n)) {j j' : ℕ} {l l' : ℤ}
    (hj : 1 ≤ j) (hjj : j ≤ j') (hll : l' ≤ l)
    (h : ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ)
        * |theta n ξ j l| < 1 / 2) :
    |theta n ξ j' l'|
      = ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ) * |theta n ξ j l| := by
  rw [theta_iter_of_small n ξ hj hjj hll h, abs_mul,
    abs_of_nonneg (by positivity)]

/-! ### Step 2: claims (i)-(iii) at `ε = 1/100` and row propagation

At `ε = 1/100` black and weakly black coincide, so claim (i) is
trivial; claims (ii) and (iii) follow from (7.15) plus the no-wrap
step lemmas. -/

lemma abs_signedFract_le_half (r : ℚ) : |signedFract r| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [neg_half_lt_signedFract r],
    signedFract_le_half r⟩

/-- `signedFract r` is the representative of `r + ℤ` closest to `0`,
so its absolute value does not exceed `|r|`. -/
lemma abs_signedFract_le (r : ℚ) : |signedFract r| ≤ |r| := by
  by_cases h : |signedFract r| ≤ |r|
  · exact h
  · push Not at h
    have hr : |r| < 1 / 2 := lt_of_lt_of_le h (abs_signedFract_le_half r)
    have hself : signedFract r = r :=
      signedFract_eq_self (by linarith [neg_lt_of_abs_lt hr])
        (le_of_abs_le (le_of_lt hr))
    rw [hself] at h
    exact absurd h (lt_irrefl _)

/-- `isBlack` in rational form: `|theta| ≤ 1/100` in `ℚ`
(the definition coerces to `ℝ` against `fourierEps = 1/100`). -/
lemma isBlack_iff {n : ℕ} {ξ : ZMod (3 ^ n)} {j : ℕ} {l : ℤ} :
    isBlack n ξ j l ↔ |theta n ξ j l| ≤ 1 / 100 := by
  unfold isBlack fourierEps
  rw [show ((1 : ℝ) / 100) = ((1 / 100 : ℚ) : ℝ) by push_cast; norm_num,
    Rat.cast_le]

/-- (7.15): `theta (j, l) ≡ theta (j+1, l) - 4 * theta (j, l-1)`
mod `ℤ` (since `9θ - 4·(2θ) = θ`), and `signedFract` only shrinks
absolute values. -/
lemma theta_abs_le_715 (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 1 ≤ j)
    (l : ℤ) :
    |theta n ξ j l|
      ≤ |theta n ξ (j + 1) l| + 4 * |theta n ξ j (l - 1)| := by
  obtain ⟨k1, hk1⟩ := theta_succ_j n ξ hj l
  obtain ⟨k2, hk2⟩ := theta_pred_l n ξ j l
  have hsf : signedFract (theta n ξ (j + 1) l - 4 * theta n ξ j (l - 1))
      = theta n ξ j l :=
    signedFract_eq_of_mem (neg_half_lt_theta n ξ j l)
      (theta_le_half n ξ j l)
      ⟨k1 - 4 * k2, by push_cast; linear_combination hk1 - 4 * hk2⟩
  have h4 : |(4 : ℚ) * theta n ξ j (l - 1)|
      = 4 * |theta n ξ j (l - 1)| := by
    rw [abs_mul]; norm_num
  calc |theta n ξ j l|
      = |signedFract (theta n ξ (j + 1) l
          - 4 * theta n ξ j (l - 1))| := by rw [hsf]
    _ ≤ |theta n ξ (j + 1) l - 4 * theta n ξ j (l - 1)| :=
        abs_signedFract_le _
    _ ≤ |theta n ξ (j + 1) l| + 4 * |theta n ξ j (l - 1)| :=
        le_trans (abs_sub _ _) (by rw [h4])

/-- Claim (ii), quantitative form: black at `(j+1, l)` and `(j, l-1)`
forces `|theta (j, l)| ≤ 1/200`. Via (7.15),
`|theta (j, l)| ≤ 1/20 < 1/4`, so the `l`-step does not wrap:
`theta (j, l-1) = 2 * theta (j, l)`. -/
lemma abs_theta_le_of_black_succ_pred (n : ℕ) (ξ : ZMod (3 ^ n))
    {j : ℕ} (hj : 1 ≤ j) (l : ℤ)
    (h1 : isBlack n ξ (j + 1) l) (h2 : isBlack n ξ j (l - 1)) :
    |theta n ξ j l| ≤ 1 / 200 := by
  have h1' := isBlack_iff.mp h1
  have h2' := isBlack_iff.mp h2
  have h715 := theta_abs_le_715 n ξ hj l
  have hsmall : |theta n ξ j l| < 1 / 4 := by linarith
  have hstep := theta_pred_l_of_small n ξ j l hsmall
  rw [hstep, abs_mul] at h2'
  norm_num at h2'
  linarith

/-- Claim (ii): `(j+1, l)` and `(j, l-1)` black implies `(j, l)`
black. -/
lemma claim_ii (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 1 ≤ j) (l : ℤ)
    (h1 : isBlack n ξ (j + 1) l) (h2 : isBlack n ξ j (l - 1)) :
    isBlack n ξ j l :=
  isBlack_iff.mpr (le_trans
    (abs_theta_le_of_black_succ_pred n ξ hj l h1 h2) (by norm_num))

/-- Claim (iii), quantitative form: black at `(j-1, l)` and
`(j, l-1)` (with `2 ≤ j`) forces `|theta (j, l)| ≤ 1/200`.
The `j`-step from `j-1` does not wrap (`1/100 < 1/18`), so
`|theta (j, l)| ≤ 9/100 < 1/4` and the `l`-step does not wrap
either. -/
lemma abs_theta_le_of_black_pred_pred (n : ℕ) (ξ : ZMod (3 ^ n))
    {j : ℕ} (hj : 2 ≤ j) (l : ℤ)
    (h1 : isBlack n ξ (j - 1) l) (h2 : isBlack n ξ j (l - 1)) :
    |theta n ξ j l| ≤ 1 / 200 := by
  have h1' := isBlack_iff.mp h1
  have h2' := isBlack_iff.mp h2
  have hstep1 : theta n ξ j l = 9 * theta n ξ (j - 1) l := by
    have h := theta_succ_j_of_small n ξ (j := j - 1) (by omega) l
      (by linarith)
    rwa [show j - 1 + 1 = j by omega] at h
  have h9 : |theta n ξ j l| = 9 * |theta n ξ (j - 1) l| := by
    rw [hstep1, abs_mul]; norm_num
  have hsmall : |theta n ξ j l| < 1 / 4 := by linarith
  have hstep2 := theta_pred_l_of_small n ξ j l hsmall
  rw [hstep2, abs_mul] at h2'
  norm_num at h2'
  linarith

/-- Claim (iii): `(j-1, l)` and `(j, l-1)` black (with `2 ≤ j`)
implies `(j, l)` black. -/
lemma claim_iii (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ} (hj : 2 ≤ j) (l : ℤ)
    (h1 : isBlack n ξ (j - 1) l) (h2 : isBlack n ξ j (l - 1)) :
    isBlack n ξ j l :=
  isBlack_iff.mpr (le_trans
    (abs_theta_le_of_black_pred_pred n ξ hj l h1 h2) (by norm_num))

/-- Row propagation leftward via claim (ii): a black seed at
`(j+d, l)` plus the row `l-1` black on `[j, j+d)` makes `(j, l)`
black. -/
lemma isBlack_propagate_left (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ}
    (hj : 1 ≤ j) (l : ℤ) (d : ℕ)
    (hseed : isBlack n ξ (j + d) l)
    (hrow : ∀ i : ℕ, i < d → isBlack n ξ (j + i) (l - 1)) :
    isBlack n ξ j l := by
  revert hseed hrow
  induction d with
  | zero =>
    intro hseed _
    simpa using hseed
  | succ d ih =>
    intro hseed hrow
    have hmid : isBlack n ξ (j + d) l := by
      refine claim_ii n ξ (j := j + d) (by omega) l ?_ (hrow d (by omega))
      rwa [show j + d + 1 = j + (d + 1) by omega]
    exact ih hmid (fun i hi => hrow i (by omega))

/-- Row propagation rightward via claim (iii): a black seed at
`(j, l)` plus the row `l-1` black on `(j, j+d]` makes `(j+d, l)`
black. -/
lemma isBlack_propagate_right (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ}
    (hj : 1 ≤ j) (l : ℤ) (d : ℕ)
    (hseed : isBlack n ξ j l)
    (hrow : ∀ i : ℕ, 1 ≤ i → i ≤ d → isBlack n ξ (j + i) (l - 1)) :
    isBlack n ξ (j + d) l := by
  revert hrow
  induction d with
  | zero =>
    intro _
    simpa using hseed
  | succ d ih =>
    intro hrow
    have hprev : isBlack n ξ (j + d) l :=
      ih (fun i hi1 hi2 => hrow i hi1 (by omega))
    have h := claim_iii n ξ (j := j + d + 1) (by omega) l ?_ ?_
    · rwa [show j + (d + 1) = j + d + 1 by omega]
    · rwa [show j + d + 1 - 1 = j + d by omega]
    · have hlast := hrow (d + 1) (by omega) (le_refl _)
      rwa [show j + (d + 1) = j + d + 1 by omega] at hlast

/-- At a black point the `l`-step does not wrap. -/
lemma theta_pred_l_of_black (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (h : isBlack n ξ j l) :
    theta n ξ j (l - 1) = 2 * theta n ξ j l :=
  theta_pred_l_of_small n ξ j l
    (by have h' := isBlack_iff.mp h; linarith)

/-- A point with `|theta| ≤ 1/200` has `(j, l-1)` black. -/
lemma isBlack_pred_l_of_abs_le (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ)
    (l : ℤ) (h : |theta n ξ j l| ≤ 1 / 200) :
    isBlack n ξ j (l - 1) := by
  have hstep := theta_pred_l_of_small n ξ j l (by linarith)
  apply isBlack_iff.mpr
  rw [hstep, abs_mul]
  norm_num
  linarith

/-- A point with `|theta| ≤ 1/900` (and `1 ≤ j`) has `(j+1, l)`
black. -/
lemma isBlack_succ_j_of_abs_le (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℕ}
    (hj : 1 ≤ j) (l : ℤ) (h : |theta n ξ j l| ≤ 1 / 900) :
    isBlack n ξ (j + 1) l := by
  have hstep := theta_succ_j_of_small n ξ hj l (by linarith)
  apply isBlack_iff.mpr
  rw [hstep, abs_mul]
  norm_num
  linarith

/-! ### Step 3: quantization (7.16) -/

/-- `val` of a natural multiple in `ZMod (3^n)`. -/
lemma val_natCast_mul (n m : ℕ) (w : ZMod (3 ^ n)) :
    (((m : ZMod (3 ^ n)) * w).val) = (m * w.val) % 3 ^ n := by
  have h2 : (m : ZMod (3 ^ n)) * w = ((m * w.val : ℕ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w]
    push_cast; ring
  haveI : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  rw [h2, ZMod.val_natCast]

/-- `val % 3` is multiplicative in `ZMod (3^n)` for `n ≥ 1`. -/
lemma val_mul_mod_three {n : ℕ} (hn : 1 ≤ n) (a b : ZMod (3 ^ n)) :
    (a * b).val % 3 = (a.val % 3) * (b.val % 3) % 3 := by
  have h1 : (a * b).val = (a.val * b.val) % 3 ^ n := by
    have h2 : a * b = ((a.val * b.val : ℕ) : ZMod (3 ^ n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
      push_cast; ring
    haveI : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
    rw [h2, ZMod.val_natCast]
  rw [h1, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : n ≠ 0)),
    Nat.mul_mod]

/-- `2` is a unit mod `3^n`. -/
lemma isUnit_two_zmod (n : ℕ) : IsUnit (2 : ZMod (3 ^ n)) := by
  rw [show (2 : ZMod (3 ^ n)) = ((2 : ℕ) : ZMod (3 ^ n)) by norm_num,
    ZMod.isUnit_iff_coprime]
  exact (by decide : Nat.Coprime 2 3).pow_right n

/-- `twoZPow n k` is a unit mod `3^n`. -/
lemma isUnit_twoZPow (n : ℕ) (k : ℤ) : IsUnit (twoZPow n k) := by
  unfold twoZPow
  split_ifs
  · exact (isUnit_two_zmod n).pow _
  · apply IsUnit.pow
    rw [isUnit_iff_exists]
    exact ⟨2, ZMod.inv_mul_of_unit 2 (isUnit_two_zmod n),
      ZMod.mul_inv_of_unit 2 (isUnit_two_zmod n)⟩

/-- A unit mod `3^n` (`n ≥ 1`) has `val % 3 ≠ 0`. -/
lemma val_mod_three_ne_zero_of_isUnit {n : ℕ} (hn : 1 ≤ n)
    {u : ZMod (3 ^ n)} (hu : IsUnit u) : u.val % 3 ≠ 0 := by
  obtain ⟨v, hv, -⟩ := isUnit_iff_exists.mp hu
  intro h0
  have h := val_mul_mod_three hn u v
  rw [hv, h0] at h
  simp only [Nat.zero_mul, Nat.zero_mod] at h
  have hval : (1 : ZMod (3 ^ n)).val = 1 := by
    rw [show (1 : ZMod (3 ^ n)) = ((1 : ℕ) : ZMod (3 ^ n)) by norm_num]
    haveI : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
    rw [ZMod.val_natCast]
    apply Nat.mod_eq_of_lt
    calc 1 < 3 := by norm_num
      _ = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rw [hval] at h
  norm_num at h

/-- Product of elements with `val % 3 ≠ 0` again has `val % 3 ≠ 0`. -/
lemma mul_val_mod_three_ne_zero {n : ℕ} (hn : 1 ≤ n) {a b : ZMod (3 ^ n)}
    (ha : a.val % 3 ≠ 0) (hb : b.val % 3 ≠ 0) : (a * b).val % 3 ≠ 0 := by
  rw [val_mul_mod_three hn a b]
  have ha3 : a.val % 3 = 1 ∨ a.val % 3 = 2 := by
    have := Nat.mod_lt a.val (by norm_num : 0 < 3); omega
  have hb3 : b.val % 3 = 1 ∨ b.val % 3 = 2 := by
    have := Nat.mod_lt b.val (by norm_num : 0 < 3); omega
  rcases ha3 with h | h <;> rcases hb3 with h' | h' <;> rw [h, h'] <;> norm_num

/-- Scaling `thetaVal` by `3^(n+1-2j)` gives `3^(n-1)` times a unit-ish
factor `ξ * twoZPow` (for `1 ≤ j`, `2j ≤ n`). -/
lemma thetaVal_scaled_eq {n : ℕ} {ξ : ZMod (3 ^ n)} {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n / 2) (l : ℤ) :
    ((3 ^ (n + 1 - 2 * j) : ℕ) : ZMod (3 ^ n)) * thetaVal n ξ j l
      = ((3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)) * (ξ * twoZPow n (-(l - 1))) := by
  have h2j : 2 * j ≤ n := by omega
  unfold thetaVal
  push_cast
  have hpow : (3 : ZMod (3 ^ n)) ^ (n + 1 - 2 * j)
        * (3 : ZMod (3 ^ n)) ^ (2 * j - 2)
      = (3 : ZMod (3 ^ n)) ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  calc (3 : ZMod (3 ^ n)) ^ (n + 1 - 2 * j)
        * (ξ * ((3 : ZMod (3 ^ n)) ^ (2 * j - 2) * twoZPow n (-(l - 1))))
      = ((3 : ZMod (3 ^ n)) ^ (n + 1 - 2 * j)
          * (3 : ZMod (3 ^ n)) ^ (2 * j - 2))
        * (ξ * twoZPow n (-(l - 1))) := by ring
    _ = (3 : ZMod (3 ^ n)) ^ (n - 1) * (ξ * twoZPow n (-(l - 1))) := by
        rw [hpow]

/-- The scaled element has `val = 3^(n-1)` or `2 * 3^(n-1)`: since
`ξ.val % 3 ≠ 0` and `twoZPow` is a unit, `(ξ * twoZPow).val % 3 ∈ {1,2}`,
and `(3^(n-1) * w.val) % 3^n = 3^(n-1) * (w.val % 3)`. -/
lemma thetaVal_scaled_val {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) (l : ℤ) :
    ∃ m : ℕ, (m = 1 ∨ m = 2) ∧
      (((3 ^ (n + 1 - 2 * j) : ℕ) : ZMod (3 ^ n)) * thetaVal n ξ j l).val
        = 3 ^ (n - 1) * m := by
  have h2j : 2 * j ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set w := ξ * twoZPow n (-(l - 1)) with hwdef
  have hw : w.val % 3 ≠ 0 :=
    mul_val_mod_three_ne_zero hn hξ
      (val_mod_three_ne_zero_of_isUnit hn (isUnit_twoZPow n _))
  have hw3 : w.val % 3 = 1 ∨ w.val % 3 = 2 := by
    have := Nat.mod_lt w.val (by norm_num : 0 < 3); omega
  refine ⟨w.val % 3, hw3, ?_⟩
  rw [thetaVal_scaled_eq hj hjn l, val_natCast_mul]
  have hdecomp : 3 ^ (n - 1) * w.val
      = 3 ^ (n - 1) * (w.val % 3) + 3 ^ n * (w.val / 3) := by
    conv_lhs => rw [← Nat.mod_add_div w.val 3]
    rw [mul_add]
    congr 1
    rw [← mul_assoc, ← pow_succ]
    congr 2
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  calc 3 ^ (n - 1) * (w.val % 3) < 3 ^ (n - 1) * 3 := by
        gcongr
        exact Nat.mod_lt _ (by norm_num)
    _ = 3 ^ n := by rw [← pow_succ]; congr 1; omega

/-- The scaled angle is `±1/3` mod `ℤ`: `|signedFract (val / 3^n)| = 1/3`
for the scaled element `3^(n+1-2j) * thetaVal`. -/
lemma abs_signedFract_scaled_thetaVal {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) (l : ℤ) :
    |signedFract
      ((((3 ^ (n + 1 - 2 * j) : ℕ) : ZMod (3 ^ n)) * thetaVal n ξ j l).val
        / (3 ^ n : ℚ))| = 1 / 3 := by
  have h2j : 2 * j ≤ n := by omega
  obtain ⟨m, hm, hval⟩ := thetaVal_scaled_val hξ hj hjn l
  have h3n : (3 : ℚ) ^ n = 3 ^ (n - 1) * 3 := by
    rw [← pow_succ]; congr 1; omega
  have hfrac : (((3 ^ (n - 1) * m : ℕ) : ℚ)) / (3 ^ n : ℚ) = (m : ℚ) / 3 := by
    push_cast
    rw [h3n, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (3 : ℚ) ≠ 0))]
  rw [hval, hfrac]
  have e1 : signedFract (1 / 3 : ℚ) = 1 / 3 :=
    signedFract_eq_self (by norm_num) (by norm_num)
  have e2 : signedFract (2 / 3 : ℚ) = -1 / 3 :=
    signedFract_eq_of_mem (by norm_num) (by norm_num) ⟨1, by norm_num⟩
  rcases hm with rfl | rfl
  · norm_num [e1]
  · norm_num [e2]

/-- Quantization (7.16), lower-bound form: for `ξ.val % 3 ≠ 0`,
`1 ≤ j`, `j ≤ n/2`, the angle `theta n ξ j l` is a nonzero multiple of
`1 / 3^(n+2-2j)` in absolute value at least that much. In particular
`theta n ξ j l ≠ 0`. -/
lemma theta_abs_ge {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) (l : ℤ) :
    (1 : ℚ) / 3 ^ (n + 2 - 2 * j) ≤ |theta n ξ j l| := by
  have h2j : 2 * j ≤ n := by omega
  set F : ℕ := 3 ^ (n + 1 - 2 * j) with hFdef
  have hFpos : (0 : ℚ) < F := by rw [hFdef]; positivity
  -- `signedFract (F * theta)` equals the scaled angle `±1/3`.
  have hchain : signedFract ((F : ℚ) * theta n ξ j l)
      = signedFract ((((F : ZMod (3 ^ n)) * thetaVal n ξ j l).val : ℚ)
          / (3 ^ n : ℚ)) := by
    rw [signedFract_val_nat_mul, theta_eq_signedFract]
    obtain ⟨k, hk⟩ := signedFract_nat_mul_sub F
      ((thetaVal n ξ j l).val / (3 ^ n : ℚ))
    have hFk : (F : ℚ) * signedFract ((thetaVal n ξ j l).val / (3 ^ n : ℚ))
        = signedFract ((F : ℚ) * ((thetaVal n ξ j l).val / (3 ^ n : ℚ)))
          - k := by linarith [hk]
    rw [hFk, show signedFract ((F : ℚ) * ((thetaVal n ξ j l).val / (3 ^ n : ℚ)))
          - (k : ℚ)
        = signedFract ((F : ℚ) * ((thetaVal n ξ j l).val / (3 ^ n : ℚ)))
          + ((-k : ℤ) : ℚ) by push_cast; ring, signedFract_add_int]
    exact signedFract_eq_self (neg_half_lt_signedFract _)
      (signedFract_le_half _)
  have h13 : (1 : ℚ) / 3 ≤ (F : ℚ) * |theta n ξ j l| := by
    have h := abs_signedFract_le ((F : ℚ) * theta n ξ j l)
    rw [hchain] at h
    have hsf := abs_signedFract_scaled_thetaVal hξ hj hjn l
    rw [← hFdef] at hsf
    rw [hsf, abs_mul, abs_of_nonneg (Nat.cast_nonneg F)] at h
    exact h
  have hFeq : (3 : ℚ) ^ (n + 2 - 2 * j) = 3 * F := by
    rw [hFdef]; push_cast; rw [← pow_succ']; congr 1; omega
  rw [hFeq, div_le_iff₀ (by positivity : (0 : ℚ) < 3 * F)]
  calc (1 : ℚ) = 3 * (1 / 3) := by norm_num
    _ ≤ 3 * ((F : ℚ) * |theta n ξ j l|) := by linarith [h13]
    _ = |theta n ξ j l| * (3 * F) := by ring

/-- `theta n ξ j l ≠ 0` in the strip (corollary of quantization). -/
lemma theta_ne_zero {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) (l : ℤ) :
    theta n ξ j l ≠ 0 := by
  have h := theta_abs_ge hξ hj hjn l
  intro h0
  rw [h0] at h
  simp at h
  linarith [pow_pos (show (0 : ℚ) < 3 by norm_num) (n + 2 - 2 * j)]

/-- Strip containment from quantization: a black point with `1 ≤ j`,
`j ≤ n/2` satisfies `2j + 3 ≤ n` (since `1/3^(n+2-2j) ≤ 1/100` forces
`3^(n+2-2j) ≥ 100 > 3^4`). -/
lemma two_mul_add_three_le_of_black {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {j : ℕ} {l : ℤ} (hblack : isBlack n ξ j l)
    (hj : 1 ≤ j) (hjn : j ≤ n / 2) : 2 * j + 3 ≤ n := by
  have h2j : 2 * j ≤ n := by omega
  have h := le_trans (theta_abs_ge hξ hj hjn l) (isBlack_iff.mp hblack)
  have h100 : (100 : ℕ) ≤ 3 ^ (n + 2 - 2 * j) := by
    have hpos : (0 : ℚ) < 3 ^ (n + 2 - 2 * j) := by positivity
    rw [div_le_iff₀ hpos] at h
    have h' : (100 : ℚ) ≤ 3 ^ (n + 2 - 2 * j) := by linarith [h]
    exact_mod_cast h'
  by_contra hcon
  push Not at hcon
  have hexp : n + 2 - 2 * j ≤ 4 := by omega
  have hle := Nat.pow_le_pow_right (by norm_num : 0 < 3) hexp
  norm_num at hle
  omega

/-- Column finiteness: in column `j` (`1 ≤ j ≤ n/2`) there is a white
point at-or-above any `l`. Otherwise blackness on `[l, l+d]` gives
`theta (j,l) = 2^d * theta (j,l+d)` by downward doubling, contradicting
quantization for `2^d > 3^(n+2-2j)`. -/
lemma exists_not_black_ge {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) (l : ℤ) :
    ∃ l' : ℤ, l ≤ l' ∧ ¬ isBlack n ξ j l' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 3 ^ (n + 2 - 2 * j) < 2 ^ d :=
    ⟨3 ^ (n + 2 - 2 * j), Nat.lt_two_pow_self⟩
  have key : ∀ d : ℕ, theta n ξ j l = (2 : ℚ) ^ d * theta n ξ j (l + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := theta_pred_l_of_black n ξ j (l + d + 1)
        (hcon (l + d + 1) (by
          have hd0 : (0 : ℤ) ≤ d := by exact_mod_cast Nat.zero_le d
          linarith))
      rw [show l + (d : ℤ) + 1 - 1 = l + d by ring] at hstep
      rw [ih, hstep]
      push_cast
      rw [pow_succ]
      ring
  have hblack_l : |theta n ξ j l| ≤ 1 / 100 :=
    isBlack_iff.mp (hcon l le_rfl)
  have hge := theta_abs_ge hξ hj hjn (l + d)
  have hle : (2 : ℚ) ^ d * (1 / 3 ^ (n + 2 - 2 * j)) ≤ 1 / 100 := by
    calc (2 : ℚ) ^ d * (1 / 3 ^ (n + 2 - 2 * j))
        ≤ (2 : ℚ) ^ d * |theta n ξ j (l + d)| :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ = |theta n ξ j l| := by
          rw [key d, abs_mul,
            abs_of_nonneg (show (0 : ℚ) ≤ 2 ^ d by positivity)]
      _ ≤ 1 / 100 := hblack_l
  have hpos : (0 : ℚ) < 3 ^ (n + 2 - 2 * j) := by positivity
  rw [mul_one_div, div_le_iff₀ hpos] at hle
  have hd' : (3 : ℚ) ^ (n + 2 - 2 * j) < 2 ^ d := by exact_mod_cast hd
  linarith [hle, hd', hpos]

/-! ### Step 4: corner construction

For a black strip point `(j, l)`, `lStar` is the maximal height
`l* ≥ l` with the column black on `[l, l*]` (so `(j, l*+1)` is
white); `jStar` is then the minimal `j* ∈ [1, j]` with the row at
height `l*` black on `[j*, j]`; `sStar` is the size
`-log(|θ(j*, l*)|/ε)`. Definitions are total (junk values off the
black strip); properties assume `ξ.val % 3 ≠ 0`, `1 ≤ j ≤ n/2`, and
blackness. -/

attribute [local instance] Classical.propDecidable

/-- Maximal black height in column `j` at or above `l`: if `d` is the
least natural with `(j, l+d)` white, `lStar = l + d - 1`. -/
noncomputable def lStar (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℤ :=
  if h : ∃ d : ℕ, ¬ isBlack n ξ j (l + d)
  then l + (Nat.find h : ℤ) - 1
  else l

lemma exists_not_black_add {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2)
    (l : ℤ) : ∃ d : ℕ, ¬ isBlack n ξ j (l + d) := by
  obtain ⟨l', hl', hnb⟩ := exists_not_black_ge hξ hj hjn l
  refine ⟨(l' - l).toNat, ?_⟩
  have hcast : l + (((l' - l).toNat : ℕ) : ℤ) = l' := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  rwa [hcast]

lemma lStar_spec {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) {l : ℤ}
    (hblack : isBlack n ξ j l) :
    l ≤ lStar n ξ j l ∧
    (∀ l' : ℤ, l ≤ l' → l' ≤ lStar n ξ j l → isBlack n ξ j l') ∧
    ¬ isBlack n ξ j (lStar n ξ j l + 1) := by
  have hex := exists_not_black_add hξ hj hjn l
  have hdef : lStar n ξ j l = l + (Nat.find hex : ℤ) - 1 := by
    unfold lStar
    exact dif_pos hex
  have hd_spec : ¬ isBlack n ξ j (l + (Nat.find hex : ℤ)) :=
    Nat.find_spec hex
  have hd_pos : 1 ≤ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0] at hd_spec
      simp at hd_spec
      exact absurd hblack hd_spec
    · exact hpos
  refine ⟨by omega, ?_, ?_⟩
  · intro l' hl1 hl2
    rw [hdef] at hl2
    have hm_cast : (((l' - l).toNat : ℕ) : ℤ) = l' - l :=
      Int.toNat_of_nonneg (by omega)
    have hm_lt : (l' - l).toNat < Nat.find hex := by omega
    have hmin := Nat.find_min hex hm_lt
    rw [show l + (((l' - l).toNat : ℕ) : ℤ) = l' by omega, not_not] at hmin
    exact hmin
  · rw [hdef, show l + (Nat.find hex : ℤ) - 1 + 1
        = l + (Nat.find hex : ℤ) by ring]
    exact hd_spec

lemma isBlack_lStar {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) {l : ℤ}
    (hblack : isBlack n ξ j l) : isBlack n ξ j (lStar n ξ j l) :=
  (lStar_spec hξ hj hjn hblack).2.1 _ (lStar_spec hξ hj hjn hblack).1 le_rfl

/-- Minimal `j* ∈ [1, j]` with the row at height `l` black on
`[j*, j]` (junk value `j` if no such `j*`, e.g. `(j, l)` white). -/
noncomputable def jStar (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℕ :=
  if h : ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ j ∧
      ∀ j'', j' ≤ j'' → j'' ≤ j → isBlack n ξ j'' l
  then Nat.find h
  else j

lemma jStar_spec {n : ℕ} {ξ : ZMod (3 ^ n)} {j : ℕ} (hj : 1 ≤ j)
    {l : ℤ} (hblack : isBlack n ξ j l) :
    1 ≤ jStar n ξ j l ∧ jStar n ξ j l ≤ j ∧
    (∀ j' : ℕ, jStar n ξ j l ≤ j' → j' ≤ j → isBlack n ξ j' l) ∧
    (jStar n ξ j l = 1 ∨ ¬ isBlack n ξ (jStar n ξ j l - 1) l) := by
  have hex : ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ j ∧
      ∀ j'', j' ≤ j'' → j'' ≤ j → isBlack n ξ j'' l :=
    ⟨j, hj, le_rfl, fun j'' h1 h2 => by
      have hjeq : j'' = j := by omega
      rwa [hjeq]⟩
  have hdef : jStar n ξ j l = Nat.find hex := by
    unfold jStar
    exact dif_pos hex
  obtain ⟨h1, h2, hrow⟩ := Nat.find_spec hex
  rw [hdef]
  refine ⟨h1, h2, hrow, ?_⟩
  by_cases hjs1 : Nat.find hex = 1
  · exact Or.inl hjs1
  · refine Or.inr (fun hblack_pred => ?_)
    have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    refine Nat.find_min hex hlt ⟨by omega, by omega, ?_⟩
    intro j'' hj1 hj2
    by_cases hcase : j'' = Nat.find hex - 1
    · rw [hcase]; exact hblack_pred
    · exact hrow j'' (by omega) hj2

lemma isBlack_jStar {n : ℕ} {ξ : ZMod (3 ^ n)} {j : ℕ} (hj : 1 ≤ j)
    {l : ℤ} (hblack : isBlack n ξ j l) :
    isBlack n ξ (jStar n ξ j l) l :=
  (jStar_spec hj hblack).2.2.1 _ le_rfl (jStar_spec hj hblack).2.1

/-- Triangle size at a corner `(j, l)`: `s* = -log(|θ(j, l)|/ε)`,
so `|θ(j, l)| = ε·e^(-s*)` (7.17). -/
noncomputable def sStar (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℝ :=
  -Real.log (|(theta n ξ j l : ℝ)| / fourierEps)

lemma sStar_spec {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n / 2) {l : ℤ}
    (hblack : isBlack n ξ j l) :
    0 ≤ sStar n ξ j l ∧
    |(theta n ξ j l : ℝ)| = fourierEps * Real.exp (-sStar n ξ j l) := by
  have hθ0 : theta n ξ j l ≠ 0 := theta_ne_zero hξ hj hjn l
  have hθle : |theta n ξ j l| ≤ 1 / 100 := isBlack_iff.mp hblack
  have heps : fourierEps = ((1 / 100 : ℚ) : ℝ) := by
    unfold fourierEps; push_cast; norm_num
  have heps_pos : (0 : ℝ) < fourierEps := by rw [heps]; positivity
  have hθpos : (0 : ℝ) < |(theta n ξ j l : ℝ)| := by
    rw [← Rat.cast_abs]
    exact_mod_cast abs_pos.mpr hθ0
  have hθleR : |(theta n ξ j l : ℝ)| ≤ fourierEps := by
    rw [heps, ← Rat.cast_abs]
    exact_mod_cast hθle
  have hratio_pos : (0 : ℝ) < |(theta n ξ j l : ℝ)| / fourierEps :=
    div_pos hθpos heps_pos
  have hratio_le : |(theta n ξ j l : ℝ)| / fourierEps ≤ 1 :=
    div_le_one_of_le₀ hθleR heps_pos.le
  have hexp : Real.exp (-sStar n ξ j l)
      = |(theta n ξ j l : ℝ)| / fourierEps := by
    unfold sStar
    rw [neg_neg, Real.exp_log hratio_pos]
  refine ⟨?_, ?_⟩
  · unfold sStar
    have hlog := Real.log_nonpos hratio_pos.le hratio_le
    linarith
  · rw [hexp, mul_comm, div_mul_cancel₀ _ heps_pos.ne']

/-- The corner triple `(j*, l*, s*)` of a point `p = (j, l)`: move up
in column `j` to `l*`, then left along row `l*` to `j*`, with size
`s* = sStar j* l*`. -/
noncomputable def cornerOf (n : ℕ) (ξ : ZMod (3 ^ n)) (p : ℕ × ℤ) :
    ℕ × ℤ × ℝ :=
  (jStar n ξ p.1 (lStar n ξ p.1 p.2), lStar n ξ p.1 p.2,
    sStar n ξ (jStar n ξ p.1 (lStar n ξ p.1 p.2)) (lStar n ξ p.1 p.2))

/-- The triangle family `T` of Lemma 7.4: image of the black strip
points under `cornerOf`. -/
noncomputable def cornerSet (n : ℕ) (ξ : ZMod (3 ^ n)) :
    Set (ℕ × ℤ × ℝ) :=
  cornerOf n ξ '' {p | 1 ≤ p.1 ∧ p.1 ≤ n / 2 ∧ isBlack n ξ p.1 p.2}

lemma cornerOf_spec {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {p : ℕ × ℤ} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2) :
    1 ≤ (cornerOf n ξ p).1 ∧ (cornerOf n ξ p).1 ≤ p.1 ∧
    p.2 ≤ (cornerOf n ξ p).2.1 ∧
    isBlack n ξ (cornerOf n ξ p).1 (cornerOf n ξ p).2.1 ∧
    (∀ j' : ℕ, (cornerOf n ξ p).1 ≤ j' → j' ≤ p.1 →
      isBlack n ξ j' (cornerOf n ξ p).2.1) ∧
    (∀ l' : ℤ, p.2 ≤ l' → l' ≤ (cornerOf n ξ p).2.1 →
      isBlack n ξ p.1 l') ∧
    ¬ isBlack n ξ p.1 ((cornerOf n ξ p).2.1 + 1) ∧
    ((cornerOf n ξ p).1 = 1 ∨
      ¬ isBlack n ξ ((cornerOf n ξ p).1 - 1) (cornerOf n ξ p).2.1) ∧
    0 ≤ (cornerOf n ξ p).2.2 ∧
    |(theta n ξ (cornerOf n ξ p).1 (cornerOf n ξ p).2.1 : ℝ)|
      = fourierEps * Real.exp (-(cornerOf n ξ p).2.2) := by
  obtain ⟨hl_ge, hl_col, hl_white⟩ := lStar_spec hξ hp1 hp2 hblack
  have hblack_jL : isBlack n ξ p.1 (lStar n ξ p.1 p.2) :=
    isBlack_lStar hξ hp1 hp2 hblack
  obtain ⟨hj_ge, hj_le, hj_row, hj_white⟩ := jStar_spec hp1 hblack_jL
  have hblack_corner :
      isBlack n ξ (jStar n ξ p.1 (lStar n ξ p.1 p.2)) (lStar n ξ p.1 p.2) :=
    isBlack_jStar hp1 hblack_jL
  obtain ⟨hs_nonneg, hs_theta⟩ :=
    sStar_spec hξ hj_ge (le_trans hj_le hp2) hblack_corner
  exact ⟨hj_ge, hj_le, hl_ge, hblack_corner, hj_row, hl_col, hl_white,
    hj_white, hs_nonneg, hs_theta⟩

lemma cornerOf_mem_cornerSet {n : ℕ} {ξ : ZMod (3 ^ n)} {p : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2) (hblack : isBlack n ξ p.1 p.2) :
    cornerOf n ξ p ∈ cornerSet n ξ :=
  ⟨p, ⟨hp1, hp2, hblack⟩, rfl⟩

/-- Every `Δ ∈ cornerSet` has a black corner in the strip with
`1 ≤ Δ.1`, nonnegative size, and the corner angle formula (7.17) —
the first clause of the restated Lemma 7.4. -/
lemma cornerSet_spec {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0)
    {Δ : ℕ × ℤ × ℝ} (hΔ : Δ ∈ cornerSet n ξ) :
    1 ≤ Δ.1 ∧ 0 ≤ Δ.2.2 ∧ isBlack n ξ Δ.1 Δ.2.1 ∧
    |(theta n ξ Δ.1 Δ.2.1 : ℝ)| = fourierEps * Real.exp (-Δ.2.2) := by
  obtain ⟨p, hp, rfl⟩ := hΔ
  obtain ⟨hp1, hp2, hblack⟩ := hp
  obtain ⟨h1, -, -, hblack_c, -, -, -, -, hs0, hθ⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  exact ⟨h1, hs0, hblack_c, hθ⟩

/-! ### Step 5: the θ-formula (7.18) and triangles ⊆ black -/

lemma nine_pow_mul_two_pow_eq_exp (a b : ℕ) :
    (9 : ℝ) ^ a * (2 : ℝ) ^ b
      = Real.exp ((a : ℝ) * Real.log 9 + (b : ℝ) * Real.log 2) := by
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)]

/-- (7.18) at a corner: if `|θ(j, l)| = ε·e^{-s}` then on the quadrant
`j' ≥ j`, `l' ≤ l`, `|θ(j', l')| = ε·e^{-s + (j'-j)log 9 + (l-l')log 2}`
as long as the right side is `< 1/2` (no wrap). -/
lemma theta_abs_eq_eps_exp {n : ℕ} {ξ : ZMod (3 ^ n)} {j j' : ℕ} {l l' : ℤ}
    {s : ℝ} (hj : 1 ≤ j) (hjj : j ≤ j') (hll : l' ≤ l)
    (hθ : |(theta n ξ j l : ℝ)| = fourierEps * Real.exp (-s))
    (hsmall : fourierEps * Real.exp (-s + ((j' : ℝ) - j) * Real.log 9
        + ((l : ℝ) - l') * Real.log 2) < 1 / 2) :
    |(theta n ξ j' l' : ℝ)|
      = fourierEps * Real.exp (-s + ((j' : ℝ) - j) * Real.log 9
          + ((l : ℝ) - l') * Real.log 2) := by
  have htoNat : (((l - l').toNat : ℕ) : ℝ) = (l : ℝ) - l' := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hll)]
    push_cast; ring
  have hF : ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℝ)
      = Real.exp (((j' : ℝ) - j) * Real.log 9
          + ((l : ℝ) - l') * Real.log 2) := by
    push_cast
    rw [nine_pow_mul_two_pow_eq_exp, Nat.cast_sub hjj, htoNat]
  have hprod : ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℝ)
        * |(theta n ξ j l : ℝ)|
      = fourierEps * Real.exp (-s + ((j' : ℝ) - j) * Real.log 9
          + ((l : ℝ) - l') * Real.log 2) := by
    have hexp : Real.exp (-s + ((j' : ℝ) - j) * Real.log 9
          + ((l : ℝ) - l') * Real.log 2)
        = Real.exp (-s) * Real.exp (((j' : ℝ) - j) * Real.log 9
            + ((l : ℝ) - l') * Real.log 2) := by
      rw [show (-s + ((j' : ℝ) - j) * Real.log 9 + ((l : ℝ) - l') * Real.log 2)
          = -s + (((j' : ℝ) - j) * Real.log 9
              + ((l : ℝ) - l') * Real.log 2) by ring]
      exact Real.exp_add _ _
    rw [hF, hθ, hexp]
    ring
  have hsmallQ : ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ)
      * |theta n ξ j l| < 1 / 2 := by
    have h : ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℝ)
        * |(theta n ξ j l : ℝ)| < 1 / 2 := by
      rw [hprod]; exact hsmall
    rw [show ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℝ)
          * |(theta n ξ j l : ℝ)|
        = ((((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℚ)
            * |theta n ξ j l| : ℚ) : ℝ) by push_cast; ring,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by push_cast; norm_num,
      Rat.cast_lt] at h
    exact h
  have hiter := theta_abs_iter n ξ hj hjj hll hsmallQ
  have hiterR : |(theta n ξ j' l' : ℝ)|
      = ((9 ^ (j' - j) * 2 ^ (l - l').toNat : ℕ) : ℝ)
        * |(theta n ξ j l : ℝ)| := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hiter
    simp only [Rat.cast_abs, Rat.cast_mul, Rat.cast_natCast] at h
    exact h
  rw [hiterR, hprod]

/-- The (7.18) θ-formula clause of restated Lemma 7.4, for
`T = cornerSet n ξ`. -/
lemma theta_abs_formula_clause {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) :
    ∀ Δ ∈ cornerSet n ξ, ∀ j' : ℕ, ∀ l' : ℤ, Δ.1 ≤ j' → l' ≤ Δ.2.1 →
      fourierEps * Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
          + ((Δ.2.1 : ℝ) - l') * Real.log 2) < 1 / 2 →
      |(theta n ξ j' l' : ℝ)| = fourierEps * Real.exp (-Δ.2.2
          + ((j' : ℝ) - Δ.1) * Real.log 9
          + ((Δ.2.1 : ℝ) - l') * Real.log 2) := by
  intro Δ hΔ j' l' hj' hl' hsmall
  obtain ⟨hΔ1, -, -, hθcorner⟩ := cornerSet_spec hξ hΔ
  exact theta_abs_eq_eps_exp hΔ1 hj' hl' hθcorner hsmall

/-- Triangles consist of black points (second clause of restated 7.4):
on a triangle the (7.18) exponent is `≤ 0`, so `|θ| ≤ ε`. -/
lemma triangle_subset_black {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) :
    ∀ Δ ∈ cornerSet n ξ, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
      isBlack n ξ p.1 p.2 := by
  intro Δ hΔ p hp
  obtain ⟨hp1, hp2, hp3⟩ : Δ.1 ≤ p.1 ∧ p.2 ≤ Δ.2.1 ∧
      ((p.1 : ℝ) - Δ.1) * Real.log 9 + ((Δ.2.1 : ℝ) - p.2) * Real.log 2
        ≤ Δ.2.2 := hp
  obtain ⟨hΔ1, -, -, hθcorner⟩ := cornerSet_spec hξ hΔ
  have hE : -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - p.2) * Real.log 2 ≤ 0 := by linarith [hp3]
  have hexp : Real.exp (-Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - p.2) * Real.log 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hE
  have hsmall : fourierEps * Real.exp (-Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - p.2) * Real.log 2) < 1 / 2 := by
    unfold fourierEps
    linarith [hexp, Real.exp_pos (-Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - p.2) * Real.log 2)]
  have hform := theta_abs_eq_eps_exp hΔ1 hp1 hp2 hθcorner hsmall
  have hle : |(theta n ξ p.1 p.2 : ℝ)| ≤ 1 / 100 := by
    rw [hform]
    unfold fourierEps
    linarith [hexp]
  rw [isBlack_iff, ← Rat.cast_le (K := ℝ)]
  push_cast
  exact hle

/-! ### Step 6: covering

Adjacent-exit argument at `ε = 1/100` replacing the paper's Claim (*):
along the black row/column segments from the corner, the (7.18)
exponent cannot cross `0`, since just past the crossing `|θ| ∈ (ε, 9ε]`
resp. `(ε, 2ε]`, contradicting blackness. -/

lemma abs_theta_real_le_of_black {n : ℕ} {ξ : ZMod (3 ^ n)} {j : ℕ} {l : ℤ}
    (h : isBlack n ξ j l) : |(theta n ξ j l : ℝ)| ≤ 1 / 100 := by
  rw [isBlack_iff, ← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  exact h

/-- If the (7.18) exponent at `(j', l')` in the corner quadrant is
positive but `≤ log 9`, then `(j', l')` is white: `|θ| = ε·e^E > ε`. -/
lemma not_black_of_exp_pos {n : ℕ} {ξ : ZMod (3 ^ n)} {Δ : ℕ × ℤ × ℝ}
    (hΔ1 : 1 ≤ Δ.1)
    (hθcorner : |(theta n ξ Δ.1 Δ.2.1 : ℝ)|
      = fourierEps * Real.exp (-Δ.2.2))
    {j' : ℕ} {l' : ℤ} (hj' : Δ.1 ≤ j') (hl' : l' ≤ Δ.2.1)
    (hE0 : 0 < -Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2)
    (hE1 : -Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2 ≤ Real.log 9) :
    ¬ isBlack n ξ j' l' := by
  intro hblack
  have hexp_le : Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2) ≤ 9 :=
    calc Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
          + ((Δ.2.1 : ℝ) - l') * Real.log 2)
        ≤ Real.exp (Real.log 9) := Real.exp_le_exp.mpr hE1
      _ = 9 := Real.exp_log (by norm_num)
  have hexp_gt : 1 < Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2) :=
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
          + ((Δ.2.1 : ℝ) - l') * Real.log 2) := Real.exp_lt_exp.mpr hE0
  have hsmall : fourierEps * Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2) < 1 / 2 := by
    unfold fourierEps
    linarith [hexp_le, Real.exp_pos (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2)]
  have hform := theta_abs_eq_eps_exp hΔ1 hj' hl' hθcorner hsmall
  have hle := abs_theta_real_le_of_black hblack
  rw [hform] at hle
  unfold fourierEps at hle
  linarith [hexp_gt]

/-- Row part of covering: the (7.18) exponent cannot cross `0` along
the black row segment `[Δ.1, p.1]` at height `Δ.2.1`; the first
crossing point would satisfy `|θ| ∈ (ε, 9ε]`. -/
lemma row_exp_le {n : ℕ} {ξ : ZMod (3 ^ n)} {p : ℕ × ℤ} {Δ : ℕ × ℤ × ℝ}
    (hΔ1 : 1 ≤ Δ.1) (hs0 : 0 ≤ Δ.2.2)
    (hrow : ∀ j' : ℕ, Δ.1 ≤ j' → j' ≤ p.1 → isBlack n ξ j' Δ.2.1)
    (hθcorner : |(theta n ξ Δ.1 Δ.2.1 : ℝ)|
      = fourierEps * Real.exp (-Δ.2.2)) :
    ((p.1 : ℝ) - Δ.1) * Real.log 9 ≤ Δ.2.2 := by
  by_contra hcon
  push_neg at hcon
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hex : ∃ j' : ℕ, Δ.2.2 < ((j' : ℝ) - Δ.1) * Real.log 9 :=
    ⟨p.1, hcon⟩
  obtain ⟨j', hj'P, hj'min⟩ : ∃ j' : ℕ,
      (Δ.2.2 < ((j' : ℝ) - Δ.1) * Real.log 9) ∧
      ∀ m : ℕ, m < j' → ¬ Δ.2.2 < ((m : ℝ) - Δ.1) * Real.log 9 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj'gt : Δ.1 < j' := by
    by_contra hle
    push_neg at hle
    have h1 : ((j' : ℝ) - Δ.1) * Real.log 9 ≤ 0 := by
      have h2 : (j' : ℝ) ≤ Δ.1 := by exact_mod_cast hle
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog9.le
    linarith
  have hj'le : j' ≤ p.1 := by
    by_contra hgt
    push_neg at hgt
    exact hj'min p.1 hgt hcon
  have hj'pred : ¬ Δ.2.2 < (((j' - 1 : ℕ) : ℝ) - Δ.1) * Real.log 9 :=
    hj'min (j' - 1) (by omega)
  push_neg at hj'pred
  have hcast : (((j' - 1 : ℕ) : ℝ)) = (j' : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j')]; push_cast; ring
  rw [hcast] at hj'pred
  have hexpand : ((j' : ℝ) - 1 - Δ.1) * Real.log 9
      = ((j' : ℝ) - Δ.1) * Real.log 9 - Real.log 9 := by ring
  rw [hexpand] at hj'pred
  have hE0 : 0 < -Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - Δ.2.1) * Real.log 2 := by
    simp only [sub_self, zero_mul, add_zero]
    linarith
  have hE1 : -Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - Δ.2.1) * Real.log 2 ≤ Real.log 9 := by
    simp only [sub_self, zero_mul, add_zero]
    linarith
  exact not_black_of_exp_pos hΔ1 hθcorner hj'gt.le le_rfl hE0 hE1
    (hrow j' hj'gt.le hj'le)

/-- Column part of covering: given the row bound, the (7.18) exponent
cannot cross `0` descending the black column segment `[p.2, Δ.2.1]`
at `j = p.1`; the first crossing point would satisfy `|θ| ∈ (ε, 2ε]`. -/
lemma col_exp_le {n : ℕ} {ξ : ZMod (3 ^ n)} {p : ℕ × ℤ} {Δ : ℕ × ℤ × ℝ}
    (hΔ1 : 1 ≤ Δ.1) (hΔle : Δ.1 ≤ p.1) (hΔge : p.2 ≤ Δ.2.1)
    (hrow_bound : ((p.1 : ℝ) - Δ.1) * Real.log 9 ≤ Δ.2.2)
    (hcol : ∀ l' : ℤ, p.2 ≤ l' → l' ≤ Δ.2.1 → isBlack n ξ p.1 l')
    (hθcorner : |(theta n ξ Δ.1 Δ.2.1 : ℝ)|
      = fourierEps * Real.exp (-Δ.2.2)) :
    ((p.1 : ℝ) - Δ.1) * Real.log 9 + ((Δ.2.1 : ℝ) - p.2) * Real.log 2
      ≤ Δ.2.2 := by
  by_contra hcon
  push_neg at hcon
  have hEp : 0 < -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - p.2) * Real.log 2 := by linarith
  have htoNat : (((Δ.2.1 - p.2).toNat : ℕ) : ℝ) = (Δ.2.1 : ℝ) - p.2 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hΔge)]
    push_cast; ring
  have hex : ∃ d : ℕ, 0 < -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + (d : ℝ) * Real.log 2 := by
    refine ⟨(Δ.2.1 - p.2).toNat, ?_⟩
    rw [htoNat]; exact hEp
  obtain ⟨d, hdP, hdmin⟩ : ∃ d : ℕ,
      (0 < -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
        + (d : ℝ) * Real.log 2) ∧
      ∀ m : ℕ, m < d → ¬ 0 < -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
        + (m : ℝ) * Real.log 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · rw [hd0] at hdP
      simp at hdP
      linarith
    · exact hd0
  have hdle : d ≤ (Δ.2.1 - p.2).toNat := by
    by_contra hgt
    push_neg at hgt
    exact hdmin _ hgt (by rw [htoNat]; exact hEp)
  have hdpred : ¬ 0 < -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((d - 1 : ℕ) : ℝ) * Real.log 2 :=
    hdmin (d - 1) (by omega)
  push_neg at hdpred
  set l' : ℤ := Δ.2.1 - (d : ℤ) with hl'def
  have hdZ : (d : ℤ) ≤ Δ.2.1 - p.2 := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hΔge)]
    exact_mod_cast hdle
  have hl'ge : p.2 ≤ l' := by omega
  have hl'le : l' ≤ Δ.2.1 := by omega
  have hdiff : ((Δ.2.1 : ℝ) - l') = (d : ℝ) := by
    rw [hl'def]; push_cast; ring
  have hE0 : 0 < -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2 := by
    rw [hdiff]; exact hdP
  have hE1 : -Δ.2.2 + ((p.1 : ℝ) - Δ.1) * Real.log 9
      + ((Δ.2.1 : ℝ) - l') * Real.log 2 ≤ Real.log 9 := by
    have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1]; push_cast; ring
    rw [h2] at hdpred
    have hexpand : ((d : ℝ) - 1) * Real.log 2
        = (d : ℝ) * Real.log 2 - Real.log 2 := by ring
    rw [hexpand] at hdpred
    have hlog29 : Real.log 2 ≤ Real.log 9 :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [hdiff]
    linarith
  exact not_black_of_exp_pos hΔ1 hθcorner hΔle hl'le hE0 hE1
    (hcol l' hl'ge hl'le)

/-- Covering, abstract form: a point `p` with corner data `Δ`
(row/column black segments + corner formula) lies in `Δ`'s triangle. -/
lemma mem_triangle_of_corner_spec {n : ℕ} {ξ : ZMod (3 ^ n)} {p : ℕ × ℤ}
    {Δ : ℕ × ℤ × ℝ}
    (hΔ1 : 1 ≤ Δ.1) (hΔle : Δ.1 ≤ p.1) (hΔge : p.2 ≤ Δ.2.1)
    (hs0 : 0 ≤ Δ.2.2)
    (hrow : ∀ j' : ℕ, Δ.1 ≤ j' → j' ≤ p.1 → isBlack n ξ j' Δ.2.1)
    (hcol : ∀ l' : ℤ, p.2 ≤ l' → l' ≤ Δ.2.1 → isBlack n ξ p.1 l')
    (hθcorner : |(theta n ξ Δ.1 Δ.2.1 : ℝ)|
      = fourierEps * Real.exp (-Δ.2.2)) :
    p ∈ triangle Δ.1 Δ.2.1 Δ.2.2 := by
  show Δ.1 ≤ p.1 ∧ p.2 ≤ Δ.2.1 ∧
    ((p.1 : ℝ) - Δ.1) * Real.log 9 + ((Δ.2.1 : ℝ) - p.2) * Real.log 2
      ≤ Δ.2.2
  exact ⟨hΔle, hΔge,
    col_exp_le hΔ1 hΔle hΔge (row_exp_le hΔ1 hs0 hrow hθcorner)
      hcol hθcorner⟩

/-- Every black strip point lies in its own corner's triangle. -/
lemma mem_triangle_cornerOf {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0)
    {p : ℕ × ℤ} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2) :
    p ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2 := by
  obtain ⟨h1, hle, hge, -, hrow, hcol, -, -, hs0, hθ⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  exact mem_triangle_of_corner_spec h1 hle hge hs0 hrow hcol hθ

/-- Covering clause of restated Lemma 7.4, for `T = cornerSet n ξ`. -/
lemma covering_clause {n : ℕ} {ξ : ZMod (3 ^ n)} (hξ : ξ.val % 3 ≠ 0) :
    ∀ j : ℕ, ∀ l : ℤ, 1 ≤ j → j ≤ n / 2 → isBlack n ξ j l →
      ∃ Δ ∈ cornerSet n ξ, (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2 := by
  intro j l hj1 hj2 hblack
  exact ⟨cornerOf n ξ (j, l), cornerOf_mem_cornerSet hj1 hj2 hblack,
    mem_triangle_cornerOf hξ hj1 hj2 hblack⟩

/-! ### Step 7: triangle containment, corner constancy, disjointness -/

/-- `log 100 ≥ 4 log 3` (since `100 ≥ 81 = 3^4`). -/
lemma four_mul_log_three_le_log_hundred :
    4 * Real.log 3 ≤ Real.log 100 := by
  have h : Real.log 81 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h81 : Real.log 81 = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- `log 100 ≤ 10` (since `100 ≤ 1024 = 2^10 ≤ e^10`). -/
lemma log_hundred_le_ten : Real.log 100 ≤ 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
  rw [h2]
  calc (100 : ℝ) ≤ 2 ^ 10 := by norm_num
    _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10

lemma inv_fourierEps : (1 : ℝ) / fourierEps = 100 := by
  unfold fourierEps
  norm_num

/-- Size bound at a corner: quantization `|θ(j₀,l₀)| ≥ 3^{-(n+2-2j₀)}`
plus `|θ(j₀,l₀)| = ε·e^{-s₀}` gives
`s₀ ≤ (n + 2 - 2j₀)·log 3 - log 100`. -/
lemma corner_size_le {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2) :
    (cornerOf n ξ p).2.2
      ≤ ((n : ℝ) + 2 - 2 * (cornerOf n ξ p).1) * Real.log 3
        - Real.log 100 := by
  obtain ⟨hΔ1ge, hΔ1le, -, -, -, -, -, -, -, hθ⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  have hj₀le : (cornerOf n ξ p).1 ≤ n / 2 := le_trans hΔ1le hp2
  have h2j₀ : 2 * (cornerOf n ξ p).1 ≤ n := by omega
  have hge := theta_abs_ge hξ hΔ1ge hj₀le (cornerOf n ξ p).2.1
  rw [← Rat.cast_le (K := ℝ)] at hge
  push_cast at hge
  rw [hθ] at hge
  have h3k : (0 : ℝ) < 3 ^ (n + 2 - 2 * (cornerOf n ξ p).1) := by
    positivity
  rw [div_le_iff₀ h3k] at hge
  have h100 : (100 : ℝ) ≤ 3 ^ (n + 2 - 2 * (cornerOf n ξ p).1)
      * Real.exp (-(cornerOf n ξ p).2.2) := by
    unfold fourierEps at hge
    linarith [hge]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 100) h100
  rw [Real.log_mul (ne_of_gt h3k) (Real.exp_ne_zero _), Real.log_pow,
    Real.log_exp] at hlog
  have hcast : ((n + 2 - 2 * (cornerOf n ξ p).1 : ℕ) : ℝ)
      = (n : ℝ) + 2 - 2 * (cornerOf n ξ p).1 := by
    have h : n + 2 - 2 * (cornerOf n ξ p).1
        + 2 * (cornerOf n ξ p).1 = n + 2 := by omega
    have h' := congrArg (fun m : ℕ => (m : ℝ)) h
    push_cast at h'
    linarith
  rw [hcast] at hlog
  linarith [hlog]

/-- Containment clause of restated Lemma 7.4: every point of every
triangle in `cornerSet` lies in `j ≤ n/2 - (1/10)·log (1/ε)`.
From `corner_size_le` and the triangle inequality,
`2·q.1·log 3 ≤ (n-2)·log 3` (using `log 100 ≥ 4·log 3`), so
`q.1 ≤ n/2 - 1 ≤ n/2 - (1/10)·log 100` (using `log 100 ≤ 10`). -/
lemma triangle_containment {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) :
    ∀ Δ ∈ cornerSet n ξ, ∀ q ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
      (q.1 : ℝ) ≤ (n : ℝ) / 2 - (1 / 10) * Real.log (1 / fourierEps) := by
  intro Δ hΔ q hq
  obtain ⟨p, hp, rfl⟩ := hΔ
  obtain ⟨hp1, hp2, hblack⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hsize := corner_size_le hξ hp1 hp2 hblack
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hterm : (0 : ℝ)
      ≤ (((cornerOf n ξ p).2.1 : ℝ) - q.2) * Real.log 2 := by
    apply mul_nonneg _ (Real.log_nonneg (by norm_num))
    have hcast : (q.2 : ℝ) ≤ (cornerOf n ξ p).2.1 := by
      exact_mod_cast hq2
    linarith
  rw [hlog9] at hq3
  have hprod : (2 * (q.1 : ℝ)) * Real.log 3
      ≤ ((n : ℝ) - 2) * Real.log 3 := by
    have h4 := four_mul_log_three_le_log_hundred
    linarith [hq3, hsize, hterm, h4]
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hq1le : (q.1 : ℝ) ≤ (n : ℝ) / 2 - 1 := by
    have h := le_of_mul_le_mul_right hprod hlog3
    linarith
  rw [inv_fourierEps]
  have h10 := log_hundred_le_ten
  linarith

/-- Corollary: triangle points lie in the strip `q.1 ≤ n / 2`. -/
lemma triangle_fst_le {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {Δ : ℕ × ℤ × ℝ} (hΔ : Δ ∈ cornerSet n ξ)
    {q : ℕ × ℤ} (hq : q ∈ triangle Δ.1 Δ.2.1 Δ.2.2) :
    q.1 ≤ n / 2 := by
  have h := triangle_containment hξ Δ hΔ q hq
  have hlog : (0 : ℝ) ≤ Real.log (1 / fourierEps) := by
    rw [inv_fourierEps]
    exact Real.log_nonneg (by norm_num)
  have h2 : 2 * q.1 ≤ n := by
    by_contra hcon
    push_neg at hcon
    have h3 : (n : ℝ) < 2 * q.1 := by exact_mod_cast hcon
    linarith
  omega

/-- If `q` lies in the triangle of `cornerOf p`, the corner row
`l₀ = (cornerOf p).2.1` is black on `[j₀, max p.1 q.1]`: on
`[j₀, p.1]` by `cornerOf_spec`, on `(p.1, q.1]` because those points
lie in the triangle. -/
lemma row_black_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p q : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2)
    (hq : q ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2) :
    ∀ j' : ℕ, (cornerOf n ξ p).1 ≤ j' → j' ≤ max p.1 q.1 →
      isBlack n ξ j' (cornerOf n ξ p).2.1 := by
  obtain ⟨-, -, -, -, hrow, -, -, -, -, -⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  obtain ⟨hq1, hq2, hq3⟩ := hq
  intro j' hj'1 hj'2
  by_cases hjp : j' ≤ p.1
  · exact hrow j' hj'1 hjp
  · push_neg at hjp
    apply triangle_subset_black hξ _
      (cornerOf_mem_cornerSet hp1 hp2 hblack)
      (j', (cornerOf n ξ p).2.1)
    refine ⟨hj'1, le_rfl, ?_⟩
    have hlog9 : (0 : ℝ) ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hj'q : j' ≤ q.1 := by omega
    have hcast : (j' : ℝ) ≤ q.1 := by exact_mod_cast hj'q
    have hterm : (0 : ℝ)
        ≤ (((cornerOf n ξ p).2.1 : ℝ) - q.2) * Real.log 2 := by
      apply mul_nonneg _ hlog2
      have hcast2 : (q.2 : ℝ) ≤ (cornerOf n ξ p).2.1 := by
        exact_mod_cast hq2
      linarith
    have hmul : ((j' : ℝ) - (cornerOf n ξ p).1) * Real.log 9
        ≤ ((q.1 : ℝ) - (cornerOf n ξ p).1) * Real.log 9 :=
      mul_le_mul_of_nonneg_right (by linarith) hlog9
    show ((j' : ℝ) - (cornerOf n ξ p).1) * Real.log 9
        + (((cornerOf n ξ p).2.1 : ℝ) - (cornerOf n ξ p).2.1)
          * Real.log 2
        ≤ (cornerOf n ξ p).2.2
    linarith [hq3, hterm, hmul]

/-- `lStar q ≤ l₀`: otherwise `(q.1, l₀+1)` is black, and row
propagation along `l₀+1` (row `l₀` black on `[j₀, max p.1 q.1]`)
makes `(p.1, l₀+1)` black, contradicting `cornerOf_spec`. -/
lemma lStar_le_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p q : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2)
    (hq : q ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2) :
    lStar n ξ q.1 q.2 ≤ (cornerOf n ξ p).2.1 := by
  obtain ⟨hΔ1ge, hΔ1le, -, -, -, -, hwhite_above, -, -, -⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  have hq' := hq
  obtain ⟨hq1ge, hq2le, -⟩ := hq'
  have hΔmem : cornerOf n ξ p ∈ cornerSet n ξ :=
    cornerOf_mem_cornerSet hp1 hp2 hblack
  have hqblack : isBlack n ξ q.1 q.2 :=
    triangle_subset_black hξ _ hΔmem q hq
  have hq1 : 1 ≤ q.1 := le_trans hΔ1ge hq1ge
  have hq2 : q.1 ≤ n / 2 := triangle_fst_le hξ hΔmem hq
  obtain ⟨-, hlq_col, -⟩ := lStar_spec hξ hq1 hq2 hqblack
  have hrow_ext := row_black_of_mem_triangle hξ hp1 hp2 hblack hq
  by_contra hcon
  push_neg at hcon
  have hseed : isBlack n ξ q.1 ((cornerOf n ξ p).2.1 + 1) :=
    hlq_col _ (by omega) (by omega)
  rcases le_total q.1 p.1 with hcase | hcase
  · have h := isBlack_propagate_right n ξ hq1
      ((cornerOf n ξ p).2.1 + 1) (p.1 - q.1) hseed (by
      intro i hi1 hi2
      rw [show (cornerOf n ξ p).2.1 + 1 - 1
        = (cornerOf n ξ p).2.1 by omega]
      exact hrow_ext (q.1 + i) (by omega) (by omega))
    rw [show q.1 + (p.1 - q.1) = p.1 by omega] at h
    exact hwhite_above h
  · have hseed' : isBlack n ξ (p.1 + (q.1 - p.1))
        ((cornerOf n ξ p).2.1 + 1) := by
      rwa [show p.1 + (q.1 - p.1) = q.1 by omega]
    have h := isBlack_propagate_left n ξ hp1
      ((cornerOf n ξ p).2.1 + 1) (q.1 - p.1) hseed' (by
      intro i hi
      rw [show (cornerOf n ξ p).2.1 + 1 - 1
        = (cornerOf n ξ p).2.1 by omega]
      exact hrow_ext (p.1 + i) (by omega) (by omega))
    exact hwhite_above h

/-- `l₀ ≤ lStar q`: otherwise `(q.1, lStar q + 1)` lies in the
triangle (its exponent is at most `q`'s), hence is black,
contradicting maximality of `lStar q`. -/
lemma le_lStar_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p q : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2)
    (hq : q ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2) :
    (cornerOf n ξ p).2.1 ≤ lStar n ξ q.1 q.2 := by
  obtain ⟨hΔ1ge, -, -, -, -, -, -, -, -, -⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  have hq' := hq
  obtain ⟨hq1ge, hq2le, hq3⟩ := hq'
  have hΔmem : cornerOf n ξ p ∈ cornerSet n ξ :=
    cornerOf_mem_cornerSet hp1 hp2 hblack
  have hqblack : isBlack n ξ q.1 q.2 :=
    triangle_subset_black hξ _ hΔmem q hq
  have hq1 : 1 ≤ q.1 := le_trans hΔ1ge hq1ge
  have hq2 : q.1 ≤ n / 2 := triangle_fst_le hξ hΔmem hq
  obtain ⟨hlq_ge, -, hlq_white⟩ := lStar_spec hξ hq1 hq2 hqblack
  by_contra hcon
  push_neg at hcon
  apply hlq_white
  apply triangle_subset_black hξ _ hΔmem
    (q.1, lStar n ξ q.1 q.2 + 1)
  refine ⟨hq1ge, by omega, ?_⟩
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcast : (q.2 : ℝ) ≤ (lStar n ξ q.1 q.2 : ℝ) + 1 := by
    have h : q.2 ≤ lStar n ξ q.1 q.2 + 1 := by omega
    have h' : (q.2 : ℝ) ≤ ((lStar n ξ q.1 q.2 + 1 : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hmul : (((cornerOf n ξ p).2.1 : ℝ)
        - ((lStar n ξ q.1 q.2 : ℝ) + 1)) * Real.log 2
      ≤ (((cornerOf n ξ p).2.1 : ℝ) - q.2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog2
  show ((q.1 : ℝ) - (cornerOf n ξ p).1) * Real.log 9
      + (((cornerOf n ξ p).2.1 : ℝ)
        - ((lStar n ξ q.1 q.2 + 1 : ℤ) : ℝ)) * Real.log 2
      ≤ (cornerOf n ξ p).2.2
  push_cast
  linarith [hq3, hmul]

/-- Corner height is constant on the triangle. -/
lemma lStar_eq_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p q : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2)
    (hq : q ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2) :
    lStar n ξ q.1 q.2 = (cornerOf n ξ p).2.1 :=
  le_antisymm (lStar_le_of_mem_triangle hξ hp1 hp2 hblack hq)
    (le_lStar_of_mem_triangle hξ hp1 hp2 hblack hq)

/-- Corner column is constant on the triangle: `jStar q.1 l₀ = j₀`.
`jStar > j₀` would make `(jStar - 1, l₀)` black by row extension,
against `jStar_spec` minimality; `jStar < j₀` would make
`(j₀ - 1, l₀)` black by the `jStar` row segment, against
`cornerOf_spec`. -/
lemma jStar_eq_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p q : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2)
    (hq : q ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2) :
    jStar n ξ q.1 (cornerOf n ξ p).2.1 = (cornerOf n ξ p).1 := by
  obtain ⟨hΔ1ge, -, -, -, -, -, -, hwhite_left, -, -⟩ :=
    cornerOf_spec hξ hp1 hp2 hblack
  have hq' := hq
  obtain ⟨hq1ge, -, -⟩ := hq'
  have hq1 : 1 ≤ q.1 := le_trans hΔ1ge hq1ge
  have hrow_ext := row_black_of_mem_triangle hξ hp1 hp2 hblack hq
  have hblack_q : isBlack n ξ q.1 (cornerOf n ξ p).2.1 :=
    hrow_ext q.1 hq1ge (le_max_right _ _)
  obtain ⟨hjq_ge, hjq_le, hjq_row, hjq_white⟩ :=
    jStar_spec hq1 hblack_q
  apply le_antisymm
  · by_contra hcon
    push_neg at hcon
    rcases hjq_white with h1 | hnb
    · omega
    · exact hnb (hrow_ext (jStar n ξ q.1 (cornerOf n ξ p).2.1 - 1)
        (by omega) (by omega))
  · by_contra hcon
    push_neg at hcon
    rcases hwhite_left with h1 | hnb
    · omega
    · exact hnb (hjq_row ((cornerOf n ξ p).1 - 1) (by omega) (by omega))

/-- Corner constancy: every point of the triangle of `cornerOf p`
has the same corner as `p`. -/
lemma cornerOf_eq_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {p q : ℕ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ n / 2)
    (hblack : isBlack n ξ p.1 p.2)
    (hq : q ∈ triangle (cornerOf n ξ p).1 (cornerOf n ξ p).2.1
      (cornerOf n ξ p).2.2) :
    cornerOf n ξ q = cornerOf n ξ p := by
  have hl := lStar_eq_of_mem_triangle hξ hp1 hp2 hblack hq
  have hj := jStar_eq_of_mem_triangle hξ hp1 hp2 hblack hq
  unfold cornerOf
  rw [hl, hj]
  rfl

/-- Disjointness clause of restated Lemma 7.4: distinct triangles
in `cornerSet` are disjoint, by corner constancy. -/
lemma cornerSet_disjoint {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) :
    ∀ Δ ∈ cornerSet n ξ, ∀ Δ' ∈ cornerSet n ξ, Δ ≠ Δ' →
      Disjoint (triangle Δ.1 Δ.2.1 Δ.2.2)
        (triangle Δ'.1 Δ'.2.1 Δ'.2.2) := by
  intro Δ hΔ Δ' hΔ' hne
  rw [Set.disjoint_left]
  intro q hq hq'
  obtain ⟨p, hp, rfl⟩ := hΔ
  obtain ⟨p', hp', rfl⟩ := hΔ'
  obtain ⟨hp1, hp2, hblack⟩ := hp
  obtain ⟨hp1', hp2', hblack'⟩ := hp'
  exact hne ((cornerOf_eq_of_mem_triangle hξ hp1 hp2 hblack hq).symm.trans
    (cornerOf_eq_of_mem_triangle hξ hp1' hp2' hblack' hq'))

/-! ### Step 8: separation and final assembly -/

/-- Separation clause: distinct triangles are disjoint, so points in
them are distinct lattice points, hence at distance `≥ 1 ≥
(1/10)·log 100`. -/
lemma separation_clause {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) :
    ∀ Δ ∈ cornerSet n ξ, ∀ Δ' ∈ cornerSet n ξ, Δ ≠ Δ' →
      ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
      ∀ p' ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2,
        (1 / 10 : ℝ) * Real.log (1 / fourierEps) ≤
          Real.sqrt (((p.1 : ℝ) - p'.1) ^ 2 +
            ((p.2 : ℝ) - p'.2) ^ 2) := by
  intro Δ hΔ Δ' hΔ' hne p hp p' hp'
  have hpp : p ≠ p' := by
    rintro rfl
    exact Set.disjoint_left.mp
      (cornerSet_disjoint hξ Δ hΔ Δ' hΔ' hne) hp hp'
  have hsq : ∀ x : ℝ, 1 ≤ |x| → (1 : ℝ) ≤ x ^ 2 := by
    intro x hx
    have h := mul_le_mul hx hx (by norm_num)
      (le_trans (by norm_num) hx)
    rwa [one_mul, ← pow_two, sq_abs] at h
  have key : ∀ a b : ℤ, a ≠ b → (1 : ℝ) ≤ ((a : ℝ) - b) ^ 2 := by
    intro a b hab
    have h1 : (1 : ℤ) ≤ |a - b| := by
      have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
      omega
    have h2 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      have hcast : ((|a - b| : ℤ) : ℝ) = |(a : ℝ) - b| := by
        simp [Int.cast_abs, Int.cast_sub]
      rw [← hcast]
      exact_mod_cast h1
    exact hsq _ h2
  have hdist : (1 : ℝ)
      ≤ ((p.1 : ℝ) - p'.1) ^ 2 + ((p.2 : ℝ) - p'.2) ^ 2 := by
    by_cases h1 : p.1 = p'.1
    · have h2 : p.2 ≠ p'.2 := fun h => hpp (Prod.ext h1 h)
      have := key p.2 p'.2 h2
      have hnonneg : (0 : ℝ) ≤ ((p.1 : ℝ) - p'.1) ^ 2 := sq_nonneg _
      linarith
    · have h1' : (p.1 : ℤ) ≠ (p'.1 : ℤ) := by exact_mod_cast h1
      have hkey := key (p.1 : ℤ) (p'.1 : ℤ) h1'
      simp only [Int.cast_natCast] at hkey
      have hnonneg : (0 : ℝ) ≤ ((p.2 : ℝ) - p'.2) ^ 2 := sq_nonneg _
      linarith
  calc (1 / 10 : ℝ) * Real.log (1 / fourierEps)
      = (1 / 10) * Real.log 100 := by rw [inv_fourierEps]
    _ ≤ 1 := by linarith [log_hundred_le_ten]
    _ = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (((p.1 : ℝ) - p'.1) ^ 2 +
          ((p.2 : ℝ) - p'.2) ^ 2) := Real.sqrt_le_sqrt hdist

theorem lemma_7_4_fixed (n : ℕ) (ξ : ZMod (3 ^ n)) :
    ξ.val % 3 ≠ 0 →
    ∃ T : Set (ℕ × ℤ × ℝ),
      -- corner and size sanity, corner angle formula (7.17)
      (∀ Δ ∈ T, 1 ≤ Δ.1 ∧ 0 ≤ Δ.2.2 ∧
        |theta n ξ Δ.1 Δ.2.1| = fourierEps * Real.exp (-Δ.2.2)) ∧
      -- triangles consist of black points
      (∀ Δ ∈ T, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        isBlack n ξ p.1 p.2) ∧
      -- covering of black points in the strip (paper range 1 ≤ j)
      (∀ j : ℕ, ∀ l : ℤ, 1 ≤ j → j ≤ n / 2 → isBlack n ξ j l →
        ∃ Δ ∈ T, (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2) ∧
      -- pairwise disjoint
      (∀ Δ ∈ T, ∀ Δ' ∈ T, Δ ≠ Δ' →
        Disjoint (triangle Δ.1 Δ.2.1 Δ.2.2)
          (triangle Δ'.1 Δ'.2.1 Δ'.2.2)) ∧
      -- strip containment, paper's constant (1/10)log(1/ε)
      (∀ Δ ∈ T, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        (p.1 : ℝ) ≤ (n : ℝ) / 2 - (1 / 10) * Real.log (1 / fourierEps)) ∧
      -- separation (automatic at ε = 1/100, kept for interface)
      (∀ Δ ∈ T, ∀ Δ' ∈ T, Δ ≠ Δ' →
        ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        ∀ p' ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2,
          (1 / 10 : ℝ) * Real.log (1 / fourierEps) ≤
            Real.sqrt (((p.1 : ℝ) - p'.1) ^ 2 +
              ((p.2 : ℝ) - p'.2) ^ 2)) ∧
      -- θ-formula on the quadrant right/below the corner (7.18),
      -- for downstream white-buffer arguments at ε = 1/100
      (∀ Δ ∈ T, ∀ j' : ℕ, ∀ l' : ℤ, Δ.1 ≤ j' → l' ≤ Δ.2.1 →
        fourierEps * Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
            + ((Δ.2.1 : ℝ) - l') * Real.log 2) < 1 / 2 →
        |theta n ξ j' l'| = fourierEps * Real.exp (-Δ.2.2
            + ((j' : ℝ) - Δ.1) * Real.log 9
            + ((Δ.2.1 : ℝ) - l') * Real.log 2)) := by
  intro hξ
  refine ⟨cornerSet n ξ, ?_, triangle_subset_black hξ, covering_clause hξ,
    cornerSet_disjoint hξ, triangle_containment hξ, separation_clause hξ, ?_⟩
  · intro Δ hΔ
    obtain ⟨h1, hs0, -, hθ⟩ := cornerSet_spec hξ hΔ
    refine ⟨h1, hs0, ?_⟩
    push_cast
    exact hθ
  · intro Δ hΔ j' l' hj' hl' hsmall
    have h := theta_abs_formula_clause hξ Δ hΔ j' l' hj' hl' hsmall
    push_cast
    exact h

end Lemma74Helpers

/-- Lemma 7.4 (structure of the black set): the black points in the strip
`1 ≤ j ≤ n/2` form a disjoint union of triangles, each contained in
`j ≤ n/2 - (1/10)·log(1/ε)`, any two separated by at least
`(1/10)·log(1/ε)` (Euclidean distance). Restated 2026-12-06 (Marshall
approved): the earlier sketch had `T : Finset` and margin
`10·log(1/ε)`, both false — `θ` is periodic in `l` with period
`2·3^(n-1)` so black points repeat infinitely often (Tao's Remark 7.5;
`T` is infinite), and the paper's margin is `(1/10)·log(1/ε)`. Also
added vs the sketch: corner data (7.17), triangles ⊆ black, `1 ≤ j`
range, and the θ-formula (7.18) for downstream use. -/
theorem lemma_7_4 (n : ℕ) (ξ : ZMod (3 ^ n)) :
    ξ.val % 3 ≠ 0 →
    ∃ T : Set (ℕ × ℤ × ℝ),
      -- corner and size sanity, corner angle formula (7.17)
      (∀ Δ ∈ T, 1 ≤ Δ.1 ∧ 0 ≤ Δ.2.2 ∧
        |theta n ξ Δ.1 Δ.2.1| = fourierEps * Real.exp (-Δ.2.2)) ∧
      -- triangles consist of black points
      (∀ Δ ∈ T, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        isBlack n ξ p.1 p.2) ∧
      -- covering of black points in the strip (paper range 1 ≤ j)
      (∀ j : ℕ, ∀ l : ℤ, 1 ≤ j → j ≤ n / 2 → isBlack n ξ j l →
        ∃ Δ ∈ T, (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2) ∧
      -- pairwise disjoint
      (∀ Δ ∈ T, ∀ Δ' ∈ T, Δ ≠ Δ' →
        Disjoint (triangle Δ.1 Δ.2.1 Δ.2.2)
          (triangle Δ'.1 Δ'.2.1 Δ'.2.2)) ∧
      -- strip containment, paper's constant (1/10)log(1/ε)
      (∀ Δ ∈ T, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        (p.1 : ℝ) ≤ (n : ℝ) / 2 - (1 / 10) * Real.log (1 / fourierEps)) ∧
      -- separation (automatic at ε = 1/100, kept for interface)
      (∀ Δ ∈ T, ∀ Δ' ∈ T, Δ ≠ Δ' →
        ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        ∀ p' ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2,
          (1 / 10 : ℝ) * Real.log (1 / fourierEps) ≤
            Real.sqrt (((p.1 : ℝ) - p'.1) ^ 2 +
              ((p.2 : ℝ) - p'.2) ^ 2)) ∧
      -- θ-formula on the quadrant right/below the corner (7.18),
      -- for downstream white-buffer arguments at ε = 1/100
      (∀ Δ ∈ T, ∀ j' : ℕ, ∀ l' : ℤ, Δ.1 ≤ j' → l' ≤ Δ.2.1 →
        fourierEps * Real.exp (-Δ.2.2 + ((j' : ℝ) - Δ.1) * Real.log 9
            + ((Δ.2.1 : ℝ) - l') * Real.log 2) < 1 / 2 →
        |theta n ξ j' l'| = fourierEps * Real.exp (-Δ.2.2
            + ((j' : ℝ) - Δ.1) * Real.log 9
            + ((Δ.2.1 : ℝ) - l') * Real.log 2)) :=
  lemma_7_4_fixed n ξ

/-- The first-passage index: the least `k` such that the second coordinate
of the `k`-th partial sum of `vs` exceeds `s` (`none` if it never does). -/
noncomputable def firstPassIdx (s : ℕ) (vs : List (ℕ × ℕ)) : Option ℕ :=
  (List.range (vs.length + 1)).find?
    (fun k => s < (vs.take k).sum.2) |>.map id

/-- The first-passage location: the partial sum at `firstPassIdx`. -/
noncomputable def firstPassLoc (s : ℕ) (vs : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  firstPassIdx s vs |>.map (fun k => (vs.take k).sum)

/-- The first-passage location distribution: the probability (as a path
`∑'`) that the first-passage location for level `s` is exactly `(j, l)`.
Paths are restricted to those ending exactly at first passage
(`firstPassIdx s w = some w.length`); the earlier form summed over all
paths with `firstPassLoc s vs = some (j, l)`, which is identically `0`
(free tails make the family non-summable), so it was vacuous. -/
noncomputable def firstPassProb (s : ℕ) (j l : ℕ) : ℝ :=
  ∑' w : List (ℕ × ℕ),
    if firstPassIdx s w = some w.length ∧ w.sum = (j, l)
    then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0

/-! ### Helpers for `holdChernoff` (transplanted 2026-11-29)

The transitive dependency closure of the `holdChernoff` proof from
`~/workspace/scratch_holdchernoff.lean` (258 declarations, proved on the
standard axioms with `C = 10^11`, `c = 1/10^7`). `holdChernoff` itself was
moved here from its sketched position above: its proof needs the `g76` /
`holdProb` helpers defined in the `lemma_7_6` section above, so the closure
and the theorem live here, immediately before their consumer `lemma_7_7`. -/

/-- The conditioned-Pascal PMF: `B' ~ Pascal(2, 1/2) | B' ≠ 3`. -/
noncomputable def muB (b : ℕ) : ℝ := (4 / 3) * g76 b

/-- The two-atom smoothing law: uniform on `{4, 5}`. -/
noncomputable def nuB (b : ℕ) : ℝ :=
  (1 / 2) * (if b = 4 then 1 else 0) + (1 / 2) * (if b = 5 then 1 else 0)

/-- The remainder law in the mixture `muB = (1/3) * nuB + (2/3) * tauB`. -/
noncomputable def tauB (b : ℕ) : ℝ :=
  (muB b - (1 / 6) * (if b = 4 then 1 else 0) - (1 / 6) * (if b = 5 then 1 else 0)) * (3 / 2)

lemma muB_apply (b : ℕ) : muB b = (4 / 3) * g76 b := rfl

lemma muB_nonneg (b : ℕ) : 0 ≤ muB b := by
  rw [muB_apply]
  exact mul_nonneg (by norm_num) (g76_nonneg b)

lemma muB_four : muB 4 = 1 / 4 := by
  norm_num [muB, g76, pascalProb]

lemma muB_five : muB 5 = 1 / 6 := by
  norm_num [muB, g76, pascalProb]

lemma summable_muB : Summable muB := by
  have h : muB = fun b => (4 / 3 : ℝ) * g76 b := rfl
  rw [h]
  exact summable_g76.mul_left (4 / 3)

lemma tsum_muB : (∑' b : ℕ, muB b) = 1 := by
  have h : (∑' b : ℕ, muB b) = (4 / 3 : ℝ) * ∑' b : ℕ, g76 b := by
    rw [show (fun b : ℕ => muB b) = (fun b : ℕ => (4 / 3 : ℝ) * g76 b) from rfl]
    exact Summable.tsum_mul_left (4 / 3 : ℝ) summable_g76
  rw [h, tsum_g76]
  norm_num

lemma nuB_nonneg (b : ℕ) : 0 ≤ nuB b := by
  unfold nuB
  positivity

/-- Summability of a single-point indicator. -/
lemma summable_ite_single (c : ℕ) :
    Summable (fun b : ℕ => (if b = c then (1:ℝ) else 0)) :=
  summable_of_ne_finset_zero (s := {c}) (by
    intro b hb
    rw [Finset.mem_singleton] at hb
    rw [if_neg hb])

lemma tauB_nonneg (b : ℕ) : 0 ≤ tauB b := by
  have h : 0 ≤ muB b - (1 / 6) * (if b = 4 then (1:ℝ) else 0)
      - (1 / 6) * (if b = 5 then (1:ℝ) else 0) := by
    by_cases h4 : b = 4
    · rw [h4]
      norm_num [muB_four]
    · by_cases h5 : b = 5
      · rw [h5]
        norm_num [muB_five]
      · rw [if_neg h4, if_neg h5]
        have h0 := muB_nonneg b
        linarith
  unfold tauB
  exact mul_nonneg h (by norm_num)

lemma tsum_tauB : (∑' b : ℕ, tauB b) = 1 := by
  have h4 : (∑' b : ℕ, (if b = 4 then (1:ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 4 (by intro b hb; rw [ite_eq_right]; exact fun h => hb (by omega))]
    simp
  have h5 : (∑' b : ℕ, (if b = 5 then (1:ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 5 (by intro b hb; rw [ite_eq_right]; exact fun h => hb (by omega))]
    simp
  have hsum : Summable (fun b : ℕ => muB b - (1 / 6 : ℝ) * (if b = 4 then (1:ℝ) else 0)
      - (1 / 6 : ℝ) * (if b = 5 then (1:ℝ) else 0)) :=
    Summable.sub
      (Summable.sub summable_muB (Summable.mul_left (1 / 6 : ℝ) (summable_ite_single 4)))
      (Summable.mul_left (1 / 6 : ℝ) (summable_ite_single 5))
  have hval : (∑' b : ℕ, tauB b) = (∑' b : ℕ, (muB b - (1 / 6 : ℝ) * (if b = 4 then (1:ℝ) else 0)
      - (1 / 6 : ℝ) * (if b = 5 then (1:ℝ) else 0))) * (3 / 2 : ℝ) := by
    rw [← hsum.tsum_mul_right]
    apply tsum_congr
    intro b
    rfl
  have hinner : (∑' b : ℕ, (muB b - (1 / 6 : ℝ) * (if b = 4 then (1:ℝ) else 0)
      - (1 / 6 : ℝ) * (if b = 5 then (1:ℝ) else 0))) = 1 - 1 / 6 - 1 / 6 := by
    have hs1 : Summable (fun b : ℕ => muB b - (1 / 6 : ℝ) * (if b = 4 then (1:ℝ) else 0)) :=
      Summable.sub summable_muB (Summable.mul_left (1 / 6 : ℝ) (summable_ite_single 4))
    rw [Summable.tsum_sub hs1 (Summable.mul_left (1 / 6 : ℝ) (summable_ite_single 5)),
      Summable.tsum_sub summable_muB (Summable.mul_left (1 / 6 : ℝ) (summable_ite_single 4)),
      (summable_ite_single 4).tsum_mul_left, (summable_ite_single 5).tsum_mul_left,
      tsum_muB, h4, h5]
    norm_num
  rw [hval, hinner]
  norm_num

/-- The mixture identity: `muB = (1/3) * nuB + (2/3) * tauB`. -/
lemma muB_mixture (b : ℕ) : muB b = (1 / 3) * nuB b + (2 / 3) * tauB b := by
  unfold tauB nuB
  by_cases h4 : b = 4
  · rw [h4]
    norm_num [muB_four]
  · by_cases h5 : b = 5
    · rw [h5]
      norm_num [muB_five]
    · rw [if_neg h4, if_neg h5]
      ring

/-- Central binomial bound (even case), as in `geomChernoffLocal`'s `loc_central`. -/
lemma central_even (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) ≤ 4 ^ m / Real.sqrt (3 * (m:ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos1 : (0:ℝ) < Real.sqrt (3 * (m:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hpos2 : (0:ℝ) < Real.sqrt (3 * ((m:ℝ) + 1) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)
        = (Nat.choose (2 * m) m : ℝ) * (2 * (2 * (m:ℝ) + 1) / ((m:ℝ) + 1)) := by
      have e1 : (Nat.choose (2 * m + 1) (m + 1) : ℝ) = Nat.choose (2 * m + 1) m := by
        have h := Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega : m + 1 ≤ 2 * m + 1)
        rw [show (2 * m + 1) - (m + 1) = m by omega] at h
        exact_mod_cast h.symm
      have e2 : (Nat.choose (2 * m) m : ℝ) * (2 * (m:ℝ) + 1)
          = Nat.choose (2 * m + 1) m * ((m:ℝ) + 1) := by
        have h := Nat.choose_mul_succ_eq (2 * m) m
        have h2 : (2 * m + 1 : ℕ) - m = m + 1 := by omega
        rw [h2] at h
        exact_mod_cast h
      have e3 : (Nat.choose (2 * m + 1) (m + 1) : ℝ) * (2 * (m:ℝ) + 2)
          = Nat.choose (2 * (m + 1)) (m + 1) * ((m:ℝ) + 1) := by
        have h := Nat.choose_mul_succ_eq (2 * m + 1) (m + 1)
        have h2 : (2 * m + 1 + 1 : ℕ) - (m + 1) = m + 1 := by omega
        have h3 : (2 * m + 1 + 1 : ℕ) = 2 * (m + 1) := by omega
        rw [h2, h3] at h
        exact_mod_cast h
      have hne : ((m:ℝ) + 1) ≠ 0 := by positivity
      field_simp
      have hA : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m:ℝ) + 1) * ((m:ℝ) + 1)
          = (Nat.choose (2 * m) m : ℝ) * (2 * (m:ℝ) + 1) * (2 * (m:ℝ) + 2) := by
        have e3' := e3
        rw [e1] at e3'
        calc (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m:ℝ) + 1) * ((m:ℝ) + 1)
            = (Nat.choose (2 * m + 1) m : ℝ) * (2 * (m:ℝ) + 2) * ((m:ℝ) + 1) := by
              rw [e3']
          _ = (Nat.choose (2 * m + 1) m : ℝ) * ((m:ℝ) + 1) * (2 * (m:ℝ) + 2) := by ring
          _ = (Nat.choose (2 * m) m : ℝ) * (2 * (m:ℝ) + 1) * (2 * (m:ℝ) + 2) := by
              rw [e2]
      have hA2 : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m:ℝ) + 1) * ((m:ℝ) + 1)
          = (Nat.choose (2 * m) m : ℝ) * 2 * (2 * (m:ℝ) + 1) * ((m:ℝ) + 1) := by
        rw [hA]; ring
      exact mul_right_cancel₀ hne hA2
    rw [hstep]
    push_cast
    have hsq : ((2 * (m:ℝ) + 1) * Real.sqrt (3 * ((m:ℝ) + 1) + 1)) ^ 2
        ≤ (2 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpoly : (2 * (m:ℝ) + 1) ^ 2 * (3 * ((m:ℝ) + 1) + 1)
          = (2 * ((m:ℝ) + 1)) ^ 2 * (3 * (m:ℝ) + 1) - (m:ℝ) := by ring
      rw [hpoly]
      have h0 : (0:ℝ) ≤ (m:ℝ) := by positivity
      linarith
    have hle := (sq_le_sq₀ (by positivity : (0:ℝ) ≤ (2 * (m:ℝ) + 1) * Real.sqrt (3 * ((m:ℝ) + 1) + 1))
      (by positivity : (0:ℝ) ≤ 2 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1))).mp hsq
    have hkey : (2 * (2 * (m:ℝ) + 1) / ((m:ℝ) + 1)) * (4 ^ m / Real.sqrt (3 * (m:ℝ) + 1))
        ≤ 4 ^ (m + 1) / Real.sqrt (3 * ((m:ℝ) + 1) + 1) := by
      have h4 : (4:ℝ) ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ]; ring
      rw [h4, le_div_iff₀ hpos2, div_mul_div_comm, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity : (0:ℝ) < ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1))]
      have hle2 : (2 * (2 * (m:ℝ) + 1)) * Real.sqrt (3 * ((m:ℝ) + 1) + 1)
          ≤ 4 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1) := by linarith [hle]
      calc (2 * (2 * (m:ℝ) + 1) * 4 ^ m) * Real.sqrt (3 * ((m:ℝ) + 1) + 1)
          = 4 ^ m * ((2 * (2 * (m:ℝ) + 1)) * Real.sqrt (3 * ((m:ℝ) + 1) + 1)) := by ring
        _ ≤ 4 ^ m * (4 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = (4 * 4 ^ m) * (((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) := by ring
    calc (Nat.choose (2 * m) m : ℝ) * (2 * (2 * (m:ℝ) + 1) / ((m:ℝ) + 1))
        ≤ (4 ^ m / Real.sqrt (3 * (m:ℝ) + 1)) * (2 * (2 * (m:ℝ) + 1) / ((m:ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (2 * (2 * (m:ℝ) + 1) / ((m:ℝ) + 1)) * (4 ^ m / Real.sqrt (3 * (m:ℝ) + 1)) := by ring
      _ ≤ 4 ^ (m + 1) / Real.sqrt (3 * ((m:ℝ) + 1) + 1) := hkey

/-- Central binomial bound (odd case), from the even case. -/
lemma central_odd (m : ℕ) :
    (Nat.choose (2 * m + 1) m : ℝ) ≤ 2 ^ (2 * m + 1) / Real.sqrt (2 * (m:ℝ) + 2) := by
  have hpos1 : (0:ℝ) < Real.sqrt (3 * (m:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : (0:ℝ) < Real.sqrt (2 * (m:ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hstep : (Nat.choose (2 * m + 1) m : ℝ)
      = (Nat.choose (2 * m) m : ℝ) * ((2 * (m:ℝ) + 1) / ((m:ℝ) + 1)) := by
    have h := Nat.choose_mul_succ_eq (2 * m) m
    have h2 : (2 * m + 1 : ℕ) - m = m + 1 := by omega
    rw [h2] at h
    have h' : (Nat.choose (2 * m + 1) m : ℝ) * ((m:ℝ) + 1)
        = (Nat.choose (2 * m) m : ℝ) * (2 * (m:ℝ) + 1) := by exact_mod_cast h.symm
    have hne : ((m:ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_div_assoc, eq_div_iff hne]
    exact h'
  have hkey : (2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2)
      ≤ 2 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1) := by
    have hsq : ((2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2)) ^ 2
        ≤ (2 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpoly : (2 * (m:ℝ) + 1) ^ 2 * (2 * (m:ℝ) + 2)
          = (2 * ((m:ℝ) + 1)) ^ 2 * (3 * (m:ℝ) + 1)
            - (4 * (m:ℝ) ^ 3 + 12 * (m:ℝ) ^ 2 + 10 * (m:ℝ) + 2) := by ring
      rw [hpoly]
      have h0 : (0:ℝ) ≤ 4 * (m:ℝ) ^ 3 + 12 * (m:ℝ) ^ 2 + 10 * (m:ℝ) + 2 := by positivity
      linarith
    exact (sq_le_sq₀ (by positivity : (0:ℝ) ≤ (2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2))
      (by positivity : (0:ℝ) ≤ 2 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1))).mp hsq
  have hmul : (4:ℝ)^m * (2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2)
      ≤ (2 * 4 ^ m) * (((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) := by
    have h4' : (0:ℝ) < (4:ℝ)^m := by positivity
    calc (4:ℝ)^m * (2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2)
        = (4:ℝ)^m * ((2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2)) := by ring
      _ ≤ (4:ℝ)^m * (2 * ((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hkey (le_of_lt h4')
      _ = (2 * 4 ^ m) * (((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) := by ring
  rw [hstep]
  have h2m : (2:ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, show (2:ℝ)^2 = 4 by norm_num, mul_comm]
  rw [h2m]
  have hle : (Nat.choose (2 * m) m : ℝ) * ((2 * (m:ℝ) + 1) / ((m:ℝ) + 1))
      ≤ (4 ^ m / Real.sqrt (3 * (m:ℝ) + 1)) * ((2 * (m:ℝ) + 1) / ((m:ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (central_even m) (by positivity)
  refine le_trans hle ?_
  rw [le_div_iff₀ hpos2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos1,
    mul_div_assoc', div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ) + 1)]
  calc (4:ℝ)^m * (2 * (m:ℝ) + 1) * Real.sqrt (2 * (m:ℝ) + 2)
      ≤ (2 * 4 ^ m) * (((m:ℝ) + 1) * Real.sqrt (3 * (m:ℝ) + 1)) := hmul
    _ = (2 * 4 ^ m) * Real.sqrt (3 * (m:ℝ) + 1) * ((m:ℝ) + 1) := by ring

/-- The binomial point-mass bound: `C(g,b) / 2^g ≤ 1/√(g+1)`. -/
lemma binom_peak (g b : ℕ) : (Nat.choose g b : ℝ) / 2 ^ g ≤ 1 / Real.sqrt (g + 1) := by
  rcases Nat.even_or_odd g with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [← two_mul m]
    have hmid : (Nat.choose (2 * m) b : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := by
      have h := Nat.choose_le_middle b (2 * m)
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv] at h
      exact_mod_cast h
    have h2 : (2:ℝ) ^ (2 * m) = 4 ^ m := by
      rw [pow_mul]; norm_num
    rw [h2, div_le_iff₀ (by positivity : (0:ℝ) < (4:ℝ)^m), one_div, inv_mul_eq_div]
    push_cast
    have hpos : (0:ℝ) < Real.sqrt (2 * (m:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h3 : (4:ℝ)^m / Real.sqrt (3 * (m:ℝ) + 1) ≤ 4 ^ m / Real.sqrt (2 * (m:ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) hpos
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact le_trans (le_trans hmid (central_even m)) h3
  · subst hm
    have hmid : (Nat.choose (2 * m + 1) b : ℝ) ≤ (Nat.choose (2 * m + 1) m : ℝ) := by
      have h := Nat.choose_le_middle b (2 * m + 1)
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv] at h
      exact_mod_cast h
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(2 * m + 1)), one_div, inv_mul_eq_div]
    push_cast
    have hpos : (0:ℝ) < Real.sqrt (2 * (m:ℝ) + 1 + 1) := Real.sqrt_pos.mpr (by positivity)
    have h3 : (2:ℝ)^(2 * m + 1) / Real.sqrt (2 * (m:ℝ) + 2)
        ≤ 2 ^ (2 * m + 1) / Real.sqrt (2 * (m:ℝ) + 1 + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) hpos
      apply Real.sqrt_le_sqrt
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact le_trans (le_trans hmid (central_odd m)) h3

/-- The fiber tsum: total weight of length-`m` lists with sum `s` under weight `f`. -/
noncomputable def fiberT (f : ℕ → ℝ) (m s : ℕ) : ℝ :=
  ∑' bs : List ℕ, if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0

/-- General cons decomposition for tsums over lists with a length and sum condition. -/
lemma tsum_list_cons (Φ : List ℕ → ℝ) (m s : ℕ)
    (hsum : Summable (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0))
    (hsum_fib : ∀ b : ℕ, Summable (fun bs : List ℕ =>
      if bs.length = m ∧ b + bs.sum = s then Φ (b :: bs) else 0)) :
    (∑' bs : List ℕ, if bs.length = m + 1 ∧ bs.sum = s then Φ bs else 0)
      = ∑' b : ℕ, ∑' bs : List ℕ,
        if bs.length = m ∧ b + bs.sum = s then Φ (b :: bs) else 0 := by
  have hi : Function.Injective
      (fun p : Function.support (fun p : ℕ × List ℕ =>
        if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) => p.1.1 :: p.1.2) := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ h
    dsimp only at h
    injection h with h1 h2
    exact Subtype.ext (Prod.ext h1 h2)
  have hf : Function.support (fun a : List ℕ => if a.length = m + 1 ∧ a.sum = s then Φ a else 0) ⊆
      Set.range (fun p : Function.support (fun p : ℕ × List ℕ =>
        if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) => p.1.1 :: p.1.2) := by
    intro a ha
    have hne : (if a.length = m + 1 ∧ a.sum = s then Φ a else 0) ≠ 0 := ha
    by_cases hPc : a.length = m + 1 ∧ a.sum = s
    · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
        cases a with
        | nil => simp at hPc
        | cons x b => exact ⟨x, b, rfl⟩
      have hb : b.length = m := by
        have h2 : (x :: b).length = m + 1 := hPc.1
        simpa using h2
      have hsum : x + b.sum = s := by
        have h2 : (x :: b).sum = s := hPc.2
        simpa using h2
      have hΦ : Φ (x :: b) ≠ 0 := by
        have hPc' : (x :: b).length = m + 1 ∧ (x :: b).sum = s := ⟨by simp [hb], by simp [hsum]⟩
        rw [ite_eq_left hPc'] at hne
        exact hne
      have hGne : (if b.length = m ∧ x + b.sum = s then Φ (x :: b) else 0) ≠ 0 := by
        rw [ite_eq_left ⟨hb, hsum⟩]
        exact hΦ
      exact ⟨⟨(x, b), hGne⟩, rfl⟩
    · exact absurd (ite_eq_right hPc) hne
  have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0),
      (if (x.1.1 :: x.1.2).length = m + 1 ∧ (x.1.1 :: x.1.2).sum = s then Φ (x.1.1 :: x.1.2) else 0)
      = (if x.1.2.length = m ∧ x.1.1 + x.1.2.sum = s then Φ (x.1.1 :: x.1.2) else 0) := by
    intro ⟨p, hp⟩
    have hplen : p.2.length = m := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.1)]
    have hpsum : p.1 + p.2.sum = s := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.2)]
    have hcond : (p.1 :: p.2).length = m + 1 ∧ (p.1 :: p.2).sum = s := by
      refine ⟨by simp [hplen], by simp [hpsum]⟩
    rw [ite_eq_left hcond, ite_eq_left ⟨hplen, hpsum⟩]
  have hval : (∑' bs : List ℕ, if bs.length = m + 1 ∧ bs.sum = s then Φ bs else 0)
      = ∑' p : ℕ × List ℕ, (if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) :=
    tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) => p.1.1 :: p.1.2) hi hf hfg
  rw [hval, hsum.tsum_prod' hsum_fib]

/-- The cons step for `fiberT`, in the `b + sum = s` form. -/
lemma fiberT_cons (f : ℕ → ℝ) (hf : Summable f) (hfn : ∀ b, 0 ≤ f b) (m s : ℕ) :
    fiberT f (m + 1) s
      = ∑' b : ℕ, f b * (∑' bs : List ℕ,
          if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0) := by
  have hprod_nonneg : ∀ bs : List ℕ, 0 ≤ (bs.map f).prod := fun bs =>
    List.prod_nonneg (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact hfn y)
  have hsum : Summable (fun p : ℕ × List ℕ =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then ((p.1 :: p.2).map f).prod else 0) := by
    apply Summable.of_nonneg_of_le
      (f := fun p : ℕ × List ℕ => f p.1 * (if p.2.length = m then (p.2.map f).prod else 0))
    · intro p
      by_cases h : p.2.length = m ∧ p.1 + p.2.sum = s
      · rw [ite_eq_left h, List.map_cons, List.prod_cons]
        exact mul_nonneg (hfn p.1) (hprod_nonneg p.2)
      · rw [ite_eq_right h]
    · intro p
      by_cases h : p.2.length = m ∧ p.1 + p.2.sum = s
      · rw [ite_eq_left h, ite_eq_left h.1, List.map_cons, List.prod_cons]
      · rw [ite_eq_right h]
        apply mul_nonneg (hfn p.1)
        by_cases h2 : p.2.length = m
        · rw [ite_eq_left h2]
          exact hprod_nonneg p.2
        · rw [ite_eq_right h2]
    · apply summable_mul_of_summable_norm
        (f := fun x : ℕ => f x)
        (g := fun bs : List ℕ => if bs.length = m then (bs.map f).prod else 0)
      · have heq : (fun x : ℕ => ‖f x‖) = f := by
          funext x
          rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
        rw [heq]
        exact hf
      · have heq : (fun bs : List ℕ => ‖if bs.length = m then (bs.map f).prod else 0‖)
            = (fun bs : List ℕ => if bs.length = m then (bs.map f).prod else 0) := by
          funext bs
          by_cases hb : bs.length = m
          · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (hprod_nonneg bs)]
          · rw [ite_eq_right hb, norm_zero]
        rw [heq]
        exact (list_tsum_prod f hfn hf m).1
  have hinner : ∀ b : ℕ, Summable (fun bs : List ℕ =>
      if bs.length = m ∧ b + bs.sum = s then ((b :: bs).map f).prod else 0) := by
    intro b
    have hinner' : Summable (fun bs : List ℕ =>
        if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0) := by
      apply Summable.of_nonneg_of_le (f := fun bs : List ℕ =>
        if bs.length = m then (bs.map f).prod else 0)
      · intro bs
        by_cases hcond : bs.length = m ∧ b + bs.sum = s
        · rw [ite_eq_left hcond]
          exact hprod_nonneg bs
        · rw [ite_eq_right hcond]
      · intro bs
        by_cases hcond : bs.length = m ∧ b + bs.sum = s
        · rw [ite_eq_left hcond, ite_eq_left hcond.1]
        · rw [ite_eq_right hcond]
          by_cases h2 : bs.length = m
          · rw [ite_eq_left h2]
            exact hprod_nonneg bs
          · rw [ite_eq_right h2]
      · exact (list_tsum_prod f hfn hf m).1
    have heq : (fun bs : List ℕ => if bs.length = m ∧ b + bs.sum = s then ((b :: bs).map f).prod else 0)
        = (fun bs : List ℕ => f b * (if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0)) := by
      funext bs
      by_cases hcond : bs.length = m ∧ b + bs.sum = s
      · rw [ite_eq_left hcond, ite_eq_left hcond, List.map_cons, List.prod_cons]
      · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
    rw [heq]
    exact hinner'.mul_left (f b)
  have h := tsum_list_cons (fun bs : List ℕ => (bs.map f).prod) m s hsum hinner
  show (∑' bs : List ℕ, if bs.length = m + 1 ∧ bs.sum = s then (bs.map f).prod else 0) = _
  rw [h]
  apply tsum_congr
  intro b
  have hinner2 : Summable (fun bs : List ℕ =>
      if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0) := by
    apply Summable.of_nonneg_of_le (f := fun bs : List ℕ =>
      if bs.length = m then (bs.map f).prod else 0)
    · intro bs
      by_cases hcond : bs.length = m ∧ b + bs.sum = s
      · rw [ite_eq_left hcond]
        exact hprod_nonneg bs
      · rw [ite_eq_right hcond]
    · intro bs
      by_cases hcond : bs.length = m ∧ b + bs.sum = s
      · rw [ite_eq_left hcond, ite_eq_left hcond.1]
      · rw [ite_eq_right hcond]
        by_cases h2 : bs.length = m
        · rw [ite_eq_left h2]
          exact hprod_nonneg bs
        · rw [ite_eq_right h2]
    · exact (list_tsum_prod f hfn hf m).1
  rw [← hinner2.tsum_mul_left]
  apply tsum_congr
  intro bs
  by_cases hcond : bs.length = m ∧ b + bs.sum = s
  · rw [ite_eq_left hcond, ite_eq_left hcond, List.map_cons, List.prod_cons]
  · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]

/-- Conversion: the `b + sum = s` inner tsum equals `fiberT f m (s - b)` when `f 0 = 0` and `m ≥ 1`. -/
lemma fiberT_shift (f : ℕ → ℝ) (hf0 : f 0 = 0) {m : ℕ} (hm : 1 ≤ m) (s b : ℕ) :
    (∑' bs : List ℕ, if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0)
      = fiberT f m (s - b) := by
  by_cases hle : b ≤ s
  · apply tsum_congr
    intro bs
    by_cases hcond : bs.length = m ∧ b + bs.sum = s
    · have hcond' : bs.length = m ∧ bs.sum = s - b := ⟨hcond.1, by omega⟩
      rw [ite_eq_left hcond, ite_eq_left hcond']
    · have hcond' : ¬(bs.length = m ∧ bs.sum = s - b) := by
        intro h
        apply hcond
        exact ⟨h.1, by omega⟩
      rw [ite_eq_right hcond, ite_eq_right hcond']
  · have hL : (∑' bs : List ℕ, if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0) = 0 := by
      have hfun : (fun bs : List ℕ => if bs.length = m ∧ b + bs.sum = s then (bs.map f).prod else 0)
          = fun _ => 0 := by
        funext bs
        by_cases hcond : bs.length = m ∧ b + bs.sum = s
        · exfalso
          omega
        · rw [ite_eq_right hcond]
      rw [hfun, tsum_zero]
    have hR : fiberT f m (s - b) = 0 := by
      have hsb : s - b = 0 := by omega
      rw [hsb]
      show (∑' bs : List ℕ, if bs.length = m ∧ bs.sum = 0 then (bs.map f).prod else 0) = 0
      have hfun : (fun bs : List ℕ => if bs.length = m ∧ bs.sum = 0 then (bs.map f).prod else 0)
          = fun _ => 0 := by
        funext bs
        by_cases hcond : bs.length = m ∧ bs.sum = 0
        · have hall : ∀ x ∈ bs, x = 0 := List.sum_eq_zero_iff.mp hcond.2
          obtain ⟨y, ys, rfl⟩ : ∃ y ys, bs = y :: ys := by
            cases bs with
            | nil => simp only [List.length_nil] at hcond; omega
            | cons y ys => exact ⟨y, ys, rfl⟩
          have hy : y = 0 := hall y (by simp)
          have h0mem : (0:ℝ) ∈ (y :: ys).map f := by
            rw [List.mem_map]
            exact ⟨y, by simp, by rw [hy]; exact hf0⟩
          have hprod0 : ((y :: ys).map f).prod = 0 := List.prod_eq_zero_iff.mpr h0mem
          rw [ite_eq_left hcond, hprod0]
        · rw [ite_eq_right hcond]
      rw [hfun, tsum_zero]
    rw [hL, hR]

/-- The cons step for `fiberT` in subtraction form (needs `f 0 = 0`, `m ≥ 1`). -/
lemma fiberT_cons_sub (f : ℕ → ℝ) (hf : Summable f) (hfn : ∀ b, 0 ≤ f b) (hf0 : f 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    fiberT f (m + 1) s = ∑' b : ℕ, f b * fiberT f m (s - b) := by
  rw [fiberT_cons f hf hfn m s]
  apply tsum_congr
  intro b
  rw [fiberT_shift f hf0 hm s b]

/-- The length-1 fiber is the weight itself. -/
lemma fiberT_one (f : ℕ → ℝ) (s : ℕ) : fiberT f 1 s = f s := by
  show (∑' bs : List ℕ, if bs.length = 1 ∧ bs.sum = s then (bs.map f).prod else 0) = f s
  rw [tsum_eq_single [s]]
  · simp
  · intro bs hbs
    by_cases hcond : bs.length = 1 ∧ bs.sum = s
    · exfalso
      apply hbs
      obtain ⟨x, rfl⟩ : ∃ x, bs = [x] := by
        cases bs with
        | nil => simp at hcond
        | cons x xs =>
          cases xs with
          | nil => exact ⟨x, rfl⟩
          | cons y ys => simp at hcond
      have hx : x = s := by simpa using hcond.2
      rw [hx]
    · rw [ite_eq_right hcond]

/-- Fibers are nonnegative. -/
lemma fiberT_nonneg (f : ℕ → ℝ) (hfn : ∀ b, 0 ≤ f b) (m s : ℕ) : 0 ≤ fiberT f m s := by
  unfold fiberT
  apply tsum_nonneg
  intro bs
  by_cases hcond : bs.length = m ∧ bs.sum = s
  · rw [ite_eq_left hcond]
    exact List.prod_nonneg (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact hfn y)
  · rw [ite_eq_right hcond]

/-- A fiber is at most the total mass, which is 1 for a probability weight. -/
lemma fiberT_le_one (f : ℕ → ℝ) (hfn : ∀ b, 0 ≤ f b) (hf : Summable f)
    (htsum : ∑' b, f b = 1) (m s : ℕ) : fiberT f m s ≤ 1 := by
  have hprod_nonneg : ∀ bs : List ℕ, 0 ≤ (bs.map f).prod := fun bs =>
    List.prod_nonneg (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact hfn y)
  have hle : fiberT f m s ≤ ∑' bs : List ℕ, (if bs.length = m then (bs.map f).prod else 0) := by
    unfold fiberT
    apply Summable.tsum_le_tsum
    · intro bs
      by_cases hcond : bs.length = m ∧ bs.sum = s
      · rw [ite_eq_left hcond, ite_eq_left hcond.1]
      · rw [ite_eq_right hcond]
        by_cases h2 : bs.length = m
        · rw [ite_eq_left h2]
          exact hprod_nonneg bs
        · rw [ite_eq_right h2]
    · apply Summable.of_nonneg_of_le (f := fun bs : List ℕ =>
        if bs.length = m then (bs.map f).prod else 0)
      · intro bs
        by_cases hcond : bs.length = m ∧ bs.sum = s
        · rw [ite_eq_left hcond]
          exact hprod_nonneg bs
        · rw [ite_eq_right hcond]
      · intro bs
        by_cases hcond : bs.length = m ∧ bs.sum = s
        · rw [ite_eq_left hcond, ite_eq_left hcond.1]
        · rw [ite_eq_right hcond]
          by_cases h2 : bs.length = m
          · rw [ite_eq_left h2]
            exact hprod_nonneg bs
          · rw [ite_eq_right h2]
      · exact (list_tsum_prod f hfn hf m).1
    · exact (list_tsum_prod f hfn hf m).1
  calc fiberT f m s ≤ ∑' bs : List ℕ, (if bs.length = m then (bs.map f).prod else 0) := hle
    _ = (∑' b : ℕ, f b) ^ m := (list_tsum_prod f hfn hf m).2
    _ = 1 := by rw [htsum]; simp

/-- Single-step ratio for the fair-binomial mass `C(g, e) / 2^g`. -/
lemma binom_step (g e : ℕ) (he : e < g) :
    (Nat.choose g (e + 1) : ℝ) * (1 / 2 : ℝ) ^ g
      = ((Nat.choose g e : ℝ) * (1 / 2 : ℝ) ^ g)
        * (((g - e : ℕ) : ℝ) / ((e + 1 : ℕ) : ℝ)) := by
  have keyR : (Nat.choose g (e + 1) : ℝ) * ((e : ℝ) + 1)
      = (Nat.choose g e : ℝ) * ((g : ℝ) - e) := by
    have h2 := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq g e)
    push_cast at h2
    rwa [Nat.cast_sub (le_of_lt he)] at h2
  have hne : ((e : ℝ) + 1) ≠ 0 := by positivity
  have hC : (Nat.choose g (e + 1) : ℝ)
      = (Nat.choose g e : ℝ) * (((g : ℝ) - e) / ((e : ℝ) + 1)) := by
    rw [← mul_div_assoc, eq_div_iff hne]
    exact keyR
  have hge : ((g - e : ℕ) : ℝ) = (g : ℝ) - e := by
    rw [Nat.cast_sub (le_of_lt he)]
  have he1 : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; ring
  rw [hC, hge, he1]
  ring

/-- Envelope conversion: the Gaussian factor from the peak distance `d`
dominates the Chernoff envelope in the deviation `D`, when `|D - d| ≤ 1/2`. -/
lemma binom_conv (g : ℕ) (hg : 1 ≤ g) (d D : ℝ) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hclose : |D - d| ≤ 1 / 2) :
    Real.exp (-(d ^ 2 / ((g : ℝ) + 1)))
      ≤ 2 * Real.exp (-min (D ^ 2 / (64 * (g : ℝ))) (D / 8)) := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hlog2 : (1 / 8 : ℝ) ≤ Real.log 2 := by
    have key : Real.log (1 / (1 + 1 : ℝ)) ≤ (1 / (1 + 1 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at key
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h2] at key
    norm_num at key
    linarith
  have hmin : min (D ^ 2 / (64 * (g : ℝ))) (D / 8)
      ≤ d ^ 2 / ((g : ℝ) + 1) + Real.log 2 := by
    by_cases hD1 : D ≤ 1
    · calc min (D ^ 2 / (64 * (g : ℝ))) (D / 8) ≤ D / 8 := min_le_right _ _
        _ ≤ 1 / 8 := by linarith
        _ ≤ Real.log 2 := hlog2
        _ ≤ d ^ 2 / ((g : ℝ) + 1) + Real.log 2 := by
            have hnn : (0 : ℝ) ≤ d ^ 2 / ((g : ℝ) + 1) := by positivity
            linarith
    · have hdD : D / 2 ≤ d := by
        have h := abs_le.mp hclose
        linarith
      have h1 : D ^ 2 / (64 * (g : ℝ)) ≤ d ^ 2 / ((g : ℝ) + 1) := by
        have h2 : D ^ 2 / 4 ≤ d ^ 2 := by
          have h3 : (D / 2) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) hdD 2
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h3
        calc D ^ 2 / (64 * (g : ℝ)) ≤ D ^ 2 / (4 * ((g : ℝ) + 1)) := by
              apply div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ D ^ 2)
                (by positivity : (0 : ℝ) < 4 * ((g : ℝ) + 1)) _
              nlinarith [hg1]
          _ = (D ^ 2 / 4) / ((g : ℝ) + 1) := by
              rw [div_div]
          _ ≤ d ^ 2 / ((g : ℝ) + 1) := by
              apply div_le_div_of_nonneg_right h2 (by positivity)
      have hlognn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      exact (le_trans (min_le_left _ _) h1).trans (le_add_of_nonneg_right hlognn)
  rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hmin]

/-- Local bound for the fair-binomial mass `C(g, e) / 2^g`: peak `1/√(g+1)`
times a Chernoff envelope in the deviation from `g/2`. -/
lemma binom_half_local (g e : ℕ) :
    (Nat.choose g e : ℝ) * (1 / 2 : ℝ) ^ g
      ≤ 2 * chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * ((e : ℝ) - (g : ℝ) / 2))
        / Real.sqrt (g + 1) := by
  by_cases heg : e ≤ g
  swap
  · have h0 : Nat.choose g e = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    apply div_nonneg _ (Real.sqrt_nonneg _)
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.exp_nonneg _
  by_cases hg0 : g = 0
  · subst hg0
    have he0 : e = 0 := by omega
    subst he0
    simp [chernoffEnv]
  -- Peak index `a = ⌈g/2⌉`.
  set a : ℕ := (g + 1) / 2 with ha
  have ha1 : g ≤ 2 * a := by omega
  have ha2 : 2 * a ≤ g + 1 := by omega
  have hag : (g : ℝ) / 2 ≤ (a : ℝ) := by
    have h : (g : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hag2 : (a : ℝ) ≤ (g : ℝ) / 2 + 1 / 2 := by
    have h : 2 * (a : ℝ) ≤ (g : ℝ) + 1 := by exact_mod_cast ha2
    linarith
  have hg1 : 1 ≤ g := by omega
  -- Product identity from the peak.
  have prod_id : ∀ e : ℕ, a ≤ e → e ≤ g →
      (Nat.choose g e : ℝ) * (1 / 2 : ℝ) ^ g
        = ((Nat.choose g a : ℝ) * (1 / 2 : ℝ) ^ g)
          * ∏ j ∈ Finset.Icc (a + 1) e,
              (((g - (j - 1) : ℕ) : ℝ) / ((j : ℕ) : ℝ)) := by
    intro e hae heg
    induction e, hae using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega : ¬ a + 1 ≤ a)]
      simp
    | succ e he ih =>
      rw [Finset.prod_Icc_succ_top (by omega : a + 1 ≤ e + 1)]
      rw [binom_step g e (by omega), ih (by omega)]
      have h1 : ((g - (e + 1 - 1) : ℕ) : ℝ) = ((g - e : ℕ) : ℝ) := by
        rw [Nat.add_sub_cancel]
      rw [h1]
      ring
  -- Arithmetic sum for the Gaussian exponent.
  have hsum : ∀ e : ℕ, a ≤ e →
      ∑ j ∈ Finset.Icc (a + 1) e, (2 * (j : ℝ) - (g : ℝ) - 1)
        ≥ (((e - a : ℕ) : ℝ)) ^ 2 := by
    intro e hae
    induction e, hae using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega : ¬ a + 1 ≤ a)]
      simp
    | succ e he ih =>
      rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ e + 1)]
      have h2a : (g : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha1
      have hnn : (0 : ℝ) ≤ (e : ℝ) - (a : ℝ) := by
        have h : (a : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
        linarith
      have hcast : ((e - a : ℕ) : ℝ) = (e : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub (by omega : a ≤ e)]
      have hea : ((e + 1 - a : ℕ) : ℝ) = ((e : ℝ) - (a : ℝ)) + 1 := by
        rw [Nat.cast_sub (by omega : a ≤ e + 1)]
        push_cast
        ring
      rw [hea]
      have htop : (2 : ℝ) * ((e + 1 : ℕ) : ℝ) - (g : ℝ) - 1
          = 2 * ((e : ℝ) - (a : ℝ)) + (2 * (a : ℝ) - (g : ℝ)) + 1 := by
        push_cast
        ring
      rw [htop]
      have hstep : ((e - a : ℕ) : ℝ) ^ 2
            + (2 * ((e : ℝ) - (a : ℝ)) + (2 * (a : ℝ) - (g : ℝ)) + 1)
          ≥ (((e : ℝ) - (a : ℝ)) + 1) ^ 2 := by
        rw [hcast]
        have hexp : (((e : ℝ) - (a : ℝ)) + 1) ^ 2
            = ((e : ℝ) - (a : ℝ)) ^ 2 + 2 * ((e : ℝ) - (a : ℝ)) + 1 := by ring
        rw [hexp]
        linarith [h2a]
      exact (by linarith [ih, hstep])
  -- Gaussian product bound.
  have prod_gauss : ∀ e : ℕ, a ≤ e → e ≤ g →
      ∏ j ∈ Finset.Icc (a + 1) e, (((g - (j - 1) : ℕ) : ℝ) / ((j : ℕ) : ℝ))
        ≤ Real.exp (-((((e - a : ℕ) : ℝ)) ^ 2 / ((g : ℝ) + 1))) := by
    intro e he heg
    calc ∏ j ∈ Finset.Icc (a + 1) e, (((g - (j - 1) : ℕ) : ℝ) / ((j : ℕ) : ℝ))
        ≤ ∏ j ∈ Finset.Icc (a + 1) e,
            Real.exp (-((2 * (j : ℝ) - (g : ℝ) - 1) / ((g : ℝ) + 1))) := by
          apply Finset.prod_le_prod₀
          · intro j hj
            apply div_nonneg _ (by positivity)
            exact_mod_cast Nat.zero_le _
          · intro j hj
            have hj1 : a + 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj2 : j ≤ e := (Finset.mem_Icc.mp hj).2
            have hjg : j ≤ g := by omega
            have hfac : (((g - (j - 1) : ℕ) : ℝ) / ((j : ℕ) : ℝ))
                = 1 - ((2 * (j : ℝ) - (g : ℝ) - 1) / ((j : ℝ))) := by
              have e1 : ((g - (j - 1) : ℕ) : ℝ) = (g : ℝ) - ((j : ℝ) - 1) := by
                rw [Nat.cast_sub (by omega : j - 1 ≤ g),
                  Nat.cast_sub (by omega : 1 ≤ j)]
                push_cast
                ring
              rw [e1]
              have hjpos : (j : ℝ) ≠ 0 := by
                have : 1 ≤ j := by omega
                exact_mod_cast (by omega : j ≠ 0)
              field_simp
              ring
            rw [hfac]
            have h1 : (1 : ℝ) - ((2 * (j : ℝ) - (g : ℝ) - 1) / ((j : ℝ)))
                ≤ Real.exp (-((2 * (j : ℝ) - (g : ℝ) - 1) / ((j : ℝ)))) := by
              have h := Real.add_one_le_exp
                (-((2 * (j : ℝ) - (g : ℝ) - 1) / ((j : ℝ))))
              linarith
            refine le_trans h1 (Real.exp_le_exp.mpr ?_)
            have hnum : (0 : ℝ) ≤ 2 * (j : ℝ) - (g : ℝ) - 1 := by
              have h2a : (g : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast ha1
              have haj : (a : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj1
              linarith
            have hle : ((2 * (j : ℝ) - (g : ℝ) - 1) / ((g : ℝ) + 1))
                ≤ ((2 * (j : ℝ) - (g : ℝ) - 1) / ((j : ℝ))) := by
              have hjpos : (0 : ℝ) < (j : ℝ) := by
                have hj1' : (1 : ℕ) ≤ j := by omega
                exact_mod_cast hj1'
              apply div_le_div_of_nonneg_left hnum hjpos _
              have hjg2 : (j : ℝ) ≤ (g : ℝ) := by exact_mod_cast hjg
              linarith
            linarith
      _ = Real.exp (-(∑ j ∈ Finset.Icc (a + 1) e,
            ((2 * (j : ℝ) - (g : ℝ) - 1) / ((g : ℝ) + 1)))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-((((e - a : ℕ) : ℝ)) ^ 2 / ((g : ℝ) + 1))) := by
          apply Real.exp_le_exp.mpr
          have hs := hsum e he
          have hdiv : ∑ j ∈ Finset.Icc (a + 1) e,
                ((2 * (j : ℝ) - (g : ℝ) - 1) / ((g : ℝ) + 1))
              = (∑ j ∈ Finset.Icc (a + 1) e, (2 * (j : ℝ) - (g : ℝ) - 1))
                / ((g : ℝ) + 1) := by
            rw [Finset.sum_div]
          rw [hdiv]
          apply neg_le_neg
          exact div_le_div_of_nonneg_right hs (by positivity)
  -- Right side as a standalone claim, for `e' ≥ a`.
  have right : ∀ e' : ℕ, a ≤ e' → e' ≤ g →
      (Nat.choose g e' : ℝ) * (1 / 2 : ℝ) ^ g
        ≤ 2 * chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2))
          / Real.sqrt (g + 1) := by
    intro e' he' heg'
    have hprod := prod_gauss e' he' heg'
    have hid := prod_id e' he' heg'
    have hpeak : (Nat.choose g a : ℝ) * (1 / 2 : ℝ) ^ g ≤ 1 / Real.sqrt (g + 1) := by
      have h := binom_peak g a
      have heq : (Nat.choose g a : ℝ) * (1 / 2 : ℝ) ^ g
          = (Nat.choose g a : ℝ) / 2 ^ g := by
        rw [div_pow, one_pow, mul_one_div]
      rwa [heq]
    have hle : (Nat.choose g e' : ℝ) * (1 / 2 : ℝ) ^ g
        ≤ (1 / Real.sqrt (g + 1))
          * Real.exp (-((((e' - a : ℕ) : ℝ)) ^ 2 / ((g : ℝ) + 1))) := by
      rw [hid]
      calc ((Nat.choose g a : ℝ) * (1 / 2 : ℝ) ^ g)
            * ∏ j ∈ Finset.Icc (a + 1) e',
                (((g - (j - 1) : ℕ) : ℝ) / ((j : ℕ) : ℝ))
          ≤ (1 / Real.sqrt (g + 1))
            * ∏ j ∈ Finset.Icc (a + 1) e',
                (((g - (j - 1) : ℕ) : ℝ) / ((j : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hpeak
            apply Finset.prod_nonneg
            intro j _
            apply div_nonneg _ (by positivity)
            exact_mod_cast Nat.zero_le _
        _ ≤ (1 / Real.sqrt (g + 1))
            * Real.exp (-((((e' - a : ℕ) : ℝ)) ^ 2 / ((g : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    -- Convert `d = e' - a` to `D = |e' - g/2|` via `binom_conv`.
    have hD : |(e' : ℝ) - (g : ℝ) / 2| ≤ ((e' - a : ℕ) : ℝ) + 1 / 2 := by
      have h1 : (e' : ℝ) - (g : ℝ) / 2 ≤ ((e' - a : ℕ) : ℝ) + 1 / 2 := by
        have hc : ((e' - a : ℕ) : ℝ) = (e' : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub he']
        rw [hc]
        linarith [hag2]
      have h2 : -(((e' - a : ℕ) : ℝ) + 1 / 2) ≤ (e' : ℝ) - (g : ℝ) / 2 := by
        have hc : ((e' - a : ℕ) : ℝ) = (e' : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub he']
        rw [hc]
        linarith [hag]
      exact abs_le.mpr ⟨h2, h1⟩
    have hclose : |(|(e' : ℝ) - (g : ℝ) / 2|) - ((e' - a : ℕ) : ℝ)| ≤ 1 / 2 := by
      have hdle : ((e' - a : ℕ) : ℝ) ≤ |(e' : ℝ) - (g : ℝ) / 2| := by
        have hc : ((e' - a : ℕ) : ℝ) = (e' : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub he']
        rw [hc]
        have h1 : (e' : ℝ) - (a : ℝ) ≤ (e' : ℝ) - (g : ℝ) / 2 := by linarith [hag]
        exact le_trans h1 (le_abs_self _)
      have hnn : (0 : ℝ) ≤ |(e' : ℝ) - (g : ℝ) / 2| - ((e' - a : ℕ) : ℝ) := by linarith
      rw [abs_of_nonneg hnn]
      linarith [hD]
    have henv : Real.exp (-((((e' - a : ℕ) : ℝ)) ^ 2 / ((g : ℝ) + 1)))
        ≤ 2 * chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2)) := by
      have hc := binom_conv g hg1 (((e' - a : ℕ) : ℝ)) (|(e' : ℝ) - (g : ℝ) / 2|)
        (by positivity) (abs_nonneg _) hclose
      have heq : chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2))
          = Real.exp (-min ((|(e' : ℝ) - (g : ℝ) / 2|) ^ 2 / (64 * (g : ℝ)))
              (|(e' : ℝ) - (g : ℝ) / 2| / 8)) := by
        unfold chernoffEnv
        have hsq : ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2)) ^ 2 / (g : ℝ)
            = (|(e' : ℝ) - (g : ℝ) / 2|) ^ 2 / (64 * (g : ℝ)) := by
          have h1 : ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2)) ^ 2
              = (|(e' : ℝ) - (g : ℝ) / 2|) ^ 2 / 64 := by
            rw [sq_abs]
            ring
          rw [h1, div_div]
        have habs : |(1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2)|
            = |(e' : ℝ) - (g : ℝ) / 2| / 8 := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
          ring
        rw [hsq, habs]
      rw [heq]
      exact hc
    calc (Nat.choose g e' : ℝ) * (1 / 2 : ℝ) ^ g
        ≤ (1 / Real.sqrt (g + 1))
          * Real.exp (-((((e' - a : ℕ) : ℝ)) ^ 2 / ((g : ℝ) + 1))) := hle
      _ ≤ (1 / Real.sqrt (g + 1)) * (2 * chernoffEnv (g : ℝ)
            ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left henv (by positivity)
      _ = 2 * chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * ((e' : ℝ) - (g : ℝ) / 2))
            / Real.sqrt (g + 1) := by ring
  by_cases hea : a ≤ e
  · exact right e hea heg
  · -- Left side: `e < a`; use symmetry `C(g, e) = C(g, g - e)`.
    have he2 : a ≤ g - e := by omega
    have hge2 : g - e ≤ g := by omega
    have hsym : Nat.choose g e = Nat.choose g (g - e) :=
      (Nat.choose_symm (by omega : e ≤ g)).symm
    have henv_eq : chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * (((g - e : ℕ) : ℝ) - (g : ℝ) / 2))
        = chernoffEnv (g : ℝ) ((1 / 8 : ℝ) * ((e : ℝ) - (g : ℝ) / 2)) := by
      unfold chernoffEnv
      rw [Nat.cast_sub heg]
      have hneg : ((1 / 8 : ℝ) * (((g : ℝ) - (e : ℝ)) - (g : ℝ) / 2))
          = -((1 / 8 : ℝ) * ((e : ℝ) - (g : ℝ) / 2)) := by ring
      rw [hneg, neg_sq, abs_neg]
    have hright := right (g - e) he2 hge2
    rw [← hsym, henv_eq] at hright
    exact hright

/-- `tauB` as a linear combination of `g76` and two point masses. -/
lemma tauB_eq (b : ℕ) :
    tauB b = 2 * g76 b - (1 / 4) * (if b = 4 then (1:ℝ) else 0)
      - (1 / 4) * (if b = 5 then (1:ℝ) else 0) := by
  unfold tauB muB
  by_cases h4 : b = 4
  · rw [h4]
    norm_num [g76, pascalProb]
  · by_cases h5 : b = 5
    · rw [h5]
      norm_num [g76, pascalProb]
    · rw [if_neg h4, if_neg h5]
      ring

/-- Summability of the τB MGF. -/
lemma summable_tauB_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 2) :
    Summable (fun b : ℕ => tauB b * r ^ b) := by
  have heq : (fun b : ℕ => tauB b * r ^ b)
      = (fun b : ℕ => 2 * (g76 b * r ^ b) - (1 / 4) * ((if b = 4 then (1:ℝ) else 0) * r ^ b)
          - (1 / 4) * ((if b = 5 then (1:ℝ) else 0) * r ^ b)) := by
    funext b
    rw [tauB_eq]
    ring
  rw [heq]
  apply Summable.sub
  · apply Summable.sub
    · exact (summable_g76_r r hr0 hr1).mul_left 2
    · exact ((summable_ite_single 4).mul_right (r ^ 4)).mul_left (1 / 4) |>.congr
        (fun b => by by_cases h : b = 4 <;> simp [h])
  · exact ((summable_ite_single 5).mul_right (r ^ 5)).mul_left (1 / 4) |>.congr
      (fun b => by by_cases h : b = 5 <;> simp [h])

/-- Exact MGF of τB: `∑' b, tauB b * r^b`. -/
lemma tsum_tauB_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 2) :
    (∑' b : ℕ, tauB b * r ^ b)
      = 2 * ((r / 2) ^ 2 / (1 - r / 2) ^ 2 - r ^ 3 / 4) - (r ^ 4 + r ^ 5) / 4 := by
  have h4 : (∑' b : ℕ, (if b = 4 then (1:ℝ) else 0) * r ^ b) = r ^ 4 := by
    rw [tsum_eq_single 4 (by intro b hb; simp [hb])]
    simp
  have h5 : (∑' b : ℕ, (if b = 5 then (1:ℝ) else 0) * r ^ b) = r ^ 5 := by
    rw [tsum_eq_single 5 (by intro b hb; simp [hb])]
    simp
  have heq : (fun b : ℕ => tauB b * r ^ b)
      = (fun b : ℕ => 2 * (g76 b * r ^ b) - (1 / 4) * ((if b = 4 then (1:ℝ) else 0) * r ^ b)
          - (1 / 4) * ((if b = 5 then (1:ℝ) else 0) * r ^ b)) := by
    funext b
    rw [tauB_eq]
    ring
  rw [heq]
  rw [Summable.tsum_sub
    (Summable.sub ((summable_g76_r r hr0 hr1).mul_left 2)
      (((summable_ite_single 4).mul_right (r ^ 4)).mul_left (1 / 4) |>.congr
        (fun b => by by_cases h : b = 4 <;> simp [h])))
    (((summable_ite_single 5).mul_right (r ^ 5)).mul_left (1 / 4) |>.congr
      (fun b => by by_cases h : b = 5 <;> simp [h])),
    Summable.tsum_sub ((summable_g76_r r hr0 hr1).mul_left 2)
      (((summable_ite_single 4).mul_right (r ^ 4)).mul_left (1 / 4) |>.congr
        (fun b => by by_cases h : b = 4 <;> simp [h])),
    (summable_g76_r r hr0 hr1).tsum_mul_left, tsum_g76_r r hr0 hr1]
  have h4' : (∑' b : ℕ, (1 / 4 : ℝ) * ((if b = 4 then (1:ℝ) else 0) * r ^ b)) = (1 / 4) * r ^ 4 := by
    rw [tsum_eq_single 4 (by intro b hb; simp [hb])]
    simp
  have h5' : (∑' b : ℕ, (1 / 4 : ℝ) * ((if b = 5 then (1:ℝ) else 0) * r ^ b)) = (1 / 4) * r ^ 5 := by
    rw [tsum_eq_single 5 (by intro b hb; simp [hb])]
    simp
  rw [h4', h5']
  ring

/-- The τB mean is `17/4`. -/
lemma tsum_b_tauB : (∑' b : ℕ, (b : ℝ) * tauB b) = 17 / 4 := by
  have h4 : (∑' b : ℕ, (b : ℝ) * ((if b = 4 then (1:ℝ) else 0))) = 4 := by
    rw [tsum_eq_single 4 (by intro b hb; simp [hb])]
    simp
  have h5 : (∑' b : ℕ, (b : ℝ) * ((if b = 5 then (1:ℝ) else 0))) = 5 := by
    rw [tsum_eq_single 5 (by intro b hb; simp [hb])]
    simp
  have heq : (fun b : ℕ => (b : ℝ) * tauB b)
      = (fun b : ℕ => 2 * ((b : ℝ) * g76 b) - (1 / 4) * ((b : ℝ) * (if b = 4 then (1:ℝ) else 0))
          - (1 / 4) * ((b : ℝ) * (if b = 5 then (1:ℝ) else 0))) := by
    funext b
    rw [tauB_eq]
    ring
  rw [heq]
  have hs1 : Summable (fun b : ℕ => 2 * ((b : ℝ) * g76 b)) := summable_b_g76.mul_left 2
  have hs2 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) * (if b = 4 then (1:ℝ) else 0))) :=
    ((summable_ite_single 4).mul_left (4 : ℝ)).mul_left (1 / 4) |>.congr
      (fun b => by by_cases h : b = 4 <;> simp [h])
  have hs3 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) * (if b = 5 then (1:ℝ) else 0))) :=
    ((summable_ite_single 5).mul_left (5 : ℝ)).mul_left (1 / 4) |>.congr
      (fun b => by by_cases h : b = 5 <;> simp [h])
  rw [Summable.tsum_sub (Summable.sub hs1 hs2) hs3, Summable.tsum_sub hs1 hs2,
    summable_b_g76.tsum_mul_left 2, tsum_b_g76]
  have h4'' : (∑' b : ℕ, (1 / 4 : ℝ) * ((b : ℝ) * (if b = 4 then (1:ℝ) else 0))) = (1 / 4) * 4 := by
    have hmul : (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) * (if b = 4 then (1:ℝ) else 0)))
        = (fun b : ℕ => (1 / 4 : ℝ) * (4 : ℝ) * (if b = 4 then (1:ℝ) else 0)) := by
      funext b
      by_cases h : b = 4 <;> simp [h]
    rw [hmul, Summable.tsum_mul_left _ (summable_ite_single 4)]
    simp
  have h5'' : (∑' b : ℕ, (1 / 4 : ℝ) * ((b : ℝ) * (if b = 5 then (1:ℝ) else 0))) = (1 / 4) * 5 := by
    have hmul : (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) * (if b = 5 then (1:ℝ) else 0)))
        = (fun b : ℕ => (1 / 4 : ℝ) * (5 : ℝ) * (if b = 5 then (1:ℝ) else 0)) := by
      funext b
      by_cases h : b = 5 <;> simp [h]
    rw [hmul, Summable.tsum_mul_left _ (summable_ite_single 5)]
    simp
  rw [h4'', h5'']
  norm_num

/-- Atom values of τB. -/
lemma tauB_two : tauB 2 = 1 / 2 := by norm_num [tauB_eq, g76, pascalProb]
lemma tauB_four : tauB 4 = 1 / 8 := by norm_num [tauB_eq, g76, pascalProb]
lemma tauB_zero : tauB 0 = 0 := by norm_num [tauB_eq, g76, pascalProb]
/-- `6 * C(n+3, 3) = (n+3)(n+2)(n+1)` over ℝ. -/
lemma six_mul_choose_three (n : ℕ) :
    6 * ((n + 3).choose 3 : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hstep : ((n + 1 + 3).choose 3 : ℝ)
        = ((n + 3).choose 3 : ℝ) + ((n + 3).choose 2 : ℝ) := by
      have hstepN : (n + 1 + 3).choose 3 = (n + 3).choose 3 + (n + 3).choose 2 := by
        have h := Nat.choose_succ_succ (n + 3) 2
        have e1 : n + 1 + 3 = (n + 3).succ := by omega
        rw [e1]
        rw [add_comm ((n + 3).choose 3) ((n + 3).choose 2)]
        exact h
      rw [← Nat.cast_add, hstepN]
    have h2 : ((n + 3).choose 2 : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 2) / 2 := by
      have h := two_mul_choose_two (n + 1)
      have h1 : n + 1 + 2 = n + 3 := by omega
      rw [h1] at h
      push_cast at h
      field_simp
      linarith [h]
    rw [hstep]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have h3 : (6 : ℝ) * (((n + 3).choose 3 : ℝ) + ((n + 3).choose 2 : ℝ))
        = (((n : ℝ) + 1) + 3) * (((n : ℝ) + 1) + 2) * (((n : ℝ) + 1) + 1) := by
      rw [h2]
      have h4 : (6 : ℝ) * ((n + 3).choose 3 : ℝ)
          = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) := ih
      nlinarith [h4]
    exact h3

/-- Shifted series: `∑_{b≥3} b(b-1)(b-2) x^b = 6x^3/(1-x)^4` for `0 < x < 1`. -/
lemma tsum_shift_three (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' b : ℕ, if 3 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b else 0)
      = 6 * x ^ 3 / (1 - x) ^ 4 := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hchoose : (∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n)
      = 6 / (1 - x) ^ 4 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 3 hnorm
    have h2 : (∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n)
        = 6 * ∑' n : ℕ, ((n + 3 : ℕ).choose 3 : ℝ) * x ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← six_mul_choose_three n]
      ring
    rw [h2, h]
    ring
  have hshift : (∑' b : ℕ, if 3 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b else 0)
      = ∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 3) := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun n : ℕ => ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 3)) => (p : ℕ) + 3)
    · intro ⟨a, _⟩ ⟨b, _⟩ h
      have h2 : a + 3 = b + 3 := h
      have hab : a = b := by omega
      exact Subtype.ext hab
    · intro b hb
      have hb3 : 3 ≤ b := by
        by_contra hcon
        exact hb (by simp [hcon])
      refine ⟨⟨b - 3, ?_⟩, Nat.sub_add_cancel hb3⟩
      have hx : x ^ (b - 3 + 3) ≠ 0 := pow_ne_zero _ hx0.ne'
      have h1 : ((b - 3 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
      have h2 : ((b - 3 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have h3 : ((b - 3 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hx
    · intro ⟨n, _⟩
      show (if 3 ≤ n + 3 then ((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 1) * (((n + 3 : ℕ) : ℝ) - 2) * x ^ (n + 3) else 0)
        = ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 3)
      rw [ite_eq_left (by omega : 3 ≤ n + 3)]
      congr 1
      push_cast
      ring
  rw [hshift]
  have hmul : (∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 3))
      = x ^ 3 * ∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n := by
    calc (∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ (n + 3))
        = ∑' n : ℕ, x ^ 3 * (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n) := by
          apply tsum_congr; intro n; rw [pow_add]; ring
      _ = x ^ 3 * ∑' n : ℕ, ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n := tsum_mul_left
  rw [hmul, hchoose]
  ring

/-- The `if`-guarded cubic polynomial series equals the plain polynomial series
(the polynomial vanishes at `b = 0, 1, 2`). -/
lemma shift_three_eq (x : ℝ) :
    (fun b : ℕ => if 3 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b else 0)
      = fun b : ℕ => (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b := by
  funext b
  by_cases h : 3 ≤ b
  · rw [ite_eq_left h]
  · have hb : b ≤ 2 := by omega
    rw [ite_eq_right h]
    interval_cases b <;> norm_num

/-- The `if`-guarded quadratic polynomial series equals the plain polynomial
series (the polynomial vanishes at `b = 0, 1`). -/
lemma shift_two_eq (x : ℝ) :
    (fun b : ℕ => if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * x ^ b else 0)
      = fun b : ℕ => (b : ℝ) * ((b : ℝ) - 1) * x ^ b := by
  funext b
  by_cases h : 2 ≤ b
  · rw [ite_eq_left h]
  · have hb : b ≤ 1 := by omega
    rw [ite_eq_right h]
    interval_cases b <;> norm_num

/-- Pointwise decomposition of `b^2 * g76 b` into shifted polynomial series
plus the `b = 3` correction. -/
lemma b2_g76_eq : (fun b : ℕ => (b : ℝ) ^ 2 * g76 b)
    = (fun b : ℕ => (if 3 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * (1 / 2 : ℝ) ^ b else 0)
      + 2 * (if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b else 0)
      - (if b = 3 then (9 / 4 : ℝ) else 0)) := by
  funext b
  unfold g76 pascalProb
  by_cases h2 : 2 ≤ b
  · by_cases h3 : b = 3
    · rw [h3]
      norm_num
    · by_cases h3b : 3 ≤ b
      · have h23 : 2 ≤ b ∧ b ≠ 3 := ⟨h2, h3⟩
        rw [ite_eq_left h23, ite_eq_left h2, ite_eq_left h2, ite_eq_left h3b, if_neg h3]
        have hdecomp : (b : ℝ) ^ 2 * (((b : ℝ) - 1) / 2 ^ b)
            = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * (1 / 2 : ℝ) ^ b
              + 2 * ((b : ℝ) * ((b : ℝ) - 1) * (1 / 2 : ℝ) ^ b) := by
          rw [div_pow, one_pow]
          field_simp
          ring
        rw [hdecomp]
        ring
      · have hb2 : b = 2 := by omega
        rw [hb2]
        norm_num
  · rw [if_neg (by omega : ¬ (2 ≤ b ∧ b ≠ 3)), if_neg h2, if_neg (by omega : ¬ 3 ≤ b),
      if_neg (by omega : ¬ b = 3)]
    ring

/-- The τB moment-generating function, in closed form (from `tsum_tauB_r`). -/
noncomputable def tauB_mgf (θ : ℝ) : ℝ :=
  2 * ((Real.exp θ / 2) ^ 2 / (1 - Real.exp θ / 2) ^ 2 - (Real.exp θ) ^ 3 / 4)
    - ((Real.exp θ) ^ 4 + (Real.exp θ) ^ 5) / 4

lemma tauB_mgf_eq (θ : ℝ) (hθ : θ < Real.log 2) :
    (∑' b : ℕ, tauB b * (Real.exp θ) ^ b) = tauB_mgf θ := by
  have hexp : 0 < Real.exp θ := Real.exp_pos θ
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  exact tsum_tauB_r (Real.exp θ) hexp hexp2

lemma tauB_mgf_pos (θ : ℝ) (hθ : θ < Real.log 2) : 0 < tauB_mgf θ := by
  rw [← tauB_mgf_eq θ hθ]
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum := summable_tauB_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have h2 : tauB 2 * (Real.exp θ) ^ 2 ≤ ∑' b : ℕ, tauB b * (Real.exp θ) ^ b := by
    apply hsum.le_tsum 2
    intro j _
    exact mul_nonneg (tauB_nonneg j) (by positivity)
  have h2pos : 0 < tauB 2 * (Real.exp θ) ^ 2 := by
    rw [tauB_two]
    positivity
  linarith [h2, h2pos]

/-- The exponentially tilted τB. -/
noncomputable def tauB_tilt (θ : ℝ) (b : ℕ) : ℝ :=
  tauB b * Real.exp (θ * (b : ℝ)) / tauB_mgf θ

lemma tauB_tilt_nonneg (θ : ℝ) (hθ : θ < Real.log 2) (b : ℕ) : 0 ≤ tauB_tilt θ b := by
  unfold tauB_tilt
  apply div_nonneg _ (le_of_lt (tauB_mgf_pos θ hθ))
  exact mul_nonneg (tauB_nonneg b) (Real.exp_nonneg _)

lemma tauB_tilt_zero (θ : ℝ) (hθ : θ < Real.log 2) : tauB_tilt θ 0 = 0 := by
  unfold tauB_tilt
  rw [tauB_zero]
  simp

lemma summable_tauB : Summable tauB := by
  have h := summable_tauB_r 1 (by norm_num) (by norm_num)
  have heq : (fun b : ℕ => tauB b * (1:ℝ)^b) = tauB := by
    funext b; simp
  rw [heq] at h
  exact h

lemma summable_tauB_tilt (θ : ℝ) (hθ : θ < Real.log 2) : Summable (tauB_tilt θ) := by
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum : Summable (fun b : ℕ => tauB b * (Real.exp θ) ^ b) :=
    summable_tauB_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have heq : tauB_tilt θ = fun b : ℕ => (tauB b * (Real.exp θ) ^ b) / tauB_mgf θ := by
    funext b
    unfold tauB_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  rw [heq]
  exact hsum.div_const _

lemma tsum_tauB_tilt (θ : ℝ) (hθ : θ < Real.log 2) : (∑' b : ℕ, tauB_tilt θ b) = 1 := by
  have hM : tauB_mgf θ ≠ 0 := ne_of_gt (tauB_mgf_pos θ hθ)
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum : Summable (fun b : ℕ => tauB b * (Real.exp θ) ^ b) :=
    summable_tauB_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have heq : tauB_tilt θ = fun b : ℕ => (tauB b * (Real.exp θ) ^ b) / tauB_mgf θ := by
    funext b
    unfold tauB_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  have heq2 : (fun b : ℕ => tauB b * (Real.exp θ) ^ b / tauB_mgf θ)
      = fun b : ℕ => (tauB_mgf θ)⁻¹ * (tauB b * (Real.exp θ) ^ b) := by
    funext b; rw [div_eq_inv_mul]
  rw [heq, heq2, hsum.tsum_mul_left, tauB_mgf_eq θ hθ, inv_mul_cancel₀ hM]

/-- The length-0 fiber is the point mass at 0. -/
lemma fiberT_zero (f : ℕ → ℝ) (u : ℕ) : fiberT f 0 u = if u = 0 then 1 else 0 := by
  show (∑' bs : List ℕ, if bs.length = 0 ∧ bs.sum = u then (bs.map f).prod else 0) = _
  rw [tsum_eq_single []]
  · by_cases h : u = 0 <;> simp [h, eq_comm]
  · intro bs hbs
    by_cases hcond : bs.length = 0 ∧ bs.sum = u
    · exfalso
      apply hbs
      cases bs with
      | nil => rfl
      | cons y ys => simp at hcond
    · rw [ite_eq_right hcond]

/-- A fiber of total 0 with positive length vanishes when `f 0 = 0`
(every entry of a sum-0 list is 0). -/
lemma fiberT_zero_sum (f : ℕ → ℝ) (hf0 : f 0 = 0) {m : ℕ} (hm : 1 ≤ m) :
    fiberT f m 0 = 0 := by
  show (∑' bs : List ℕ, if bs.length = m ∧ bs.sum = 0 then (bs.map f).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = m ∧ bs.sum = 0 then (bs.map f).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = m ∧ bs.sum = 0
    · have hall : ∀ x ∈ bs, x = 0 := List.sum_eq_zero_iff.mp hcond.2
      obtain ⟨y, ys, rfl⟩ : ∃ y ys, bs = y :: ys := by
        cases bs with
        | nil => simp only [List.length_nil] at hcond; omega
        | cons y ys => exact ⟨y, ys, rfl⟩
      have hy : y = 0 := hall y (by simp)
      have h0mem : (0:ℝ) ∈ (y :: ys).map f := by
        rw [List.mem_map]
        exact ⟨y, by simp, by rw [hy]; exact hf0⟩
      have hprod0 : ((y :: ys).map f).prod = 0 := List.prod_eq_zero_iff.mpr h0mem
      rw [ite_eq_left hcond, hprod0]
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- Exponential tilting identity for τB fibers. -/
lemma tilt_identity (θ : ℝ) (hθ : θ < Real.log 2) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT tauB n u = Real.exp (-θ * (u:ℝ)) * (tauB_mgf θ) ^ n * fiberT (tauB_tilt θ) n u := by
  have hM : tauB_mgf θ ≠ 0 := ne_of_gt (tauB_mgf_pos θ hθ)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u
    rw [fiberT_one, fiberT_one]
    show tauB u = Real.exp (-θ * (u:ℝ)) * (tauB_mgf θ) ^ 1 * tauB_tilt θ u
    have hexp : Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (u:ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [pow_one]
    calc tauB u = Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (u:ℝ)) * tauB u := by
            rw [hexp]; simp
      _ = Real.exp (-θ * (u:ℝ)) * (tauB_mgf θ) * tauB_tilt θ u := by
            unfold tauB_tilt
            rw [mul_assoc (Real.exp (-θ * (u:ℝ))) (tauB_mgf θ)
              (tauB u * Real.exp (θ * (u:ℝ)) / tauB_mgf θ), mul_div_cancel₀ _ hM]
            ring
  | succ n hn ih =>
    intro u
    rw [fiberT_cons_sub tauB summable_tauB tauB_nonneg tauB_zero hn u,
      fiberT_cons_sub (tauB_tilt θ) (summable_tauB_tilt θ hθ) (tauB_tilt_nonneg θ hθ)
        (tauB_tilt_zero θ hθ) hn u]
    have hsum1 : Summable (fun b : ℕ => tauB b * fiberT tauB n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := tauB)
      · intro b
        exact mul_nonneg (tauB_nonneg b) (fiberT_nonneg tauB tauB_nonneg n (u - b))
      · intro b
        calc tauB b * fiberT tauB n (u - b) ≤ tauB b * 1 :=
              mul_le_mul_of_nonneg_left
                (fiberT_le_one tauB tauB_nonneg summable_tauB tsum_tauB n (u - b)) (tauB_nonneg b)
          _ = tauB b := mul_one _
      · exact summable_tauB
    have hsum2 : Summable (fun b : ℕ => tauB_tilt θ b * fiberT (tauB_tilt θ) n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := tauB_tilt θ)
      · intro b
        exact mul_nonneg (tauB_tilt_nonneg θ hθ b)
          (fiberT_nonneg (tauB_tilt θ) (tauB_tilt_nonneg θ hθ) n (u - b))
      · intro b
        calc tauB_tilt θ b * fiberT (tauB_tilt θ) n (u - b) ≤ tauB_tilt θ b * 1 :=
              mul_le_mul_of_nonneg_left
                (fiberT_le_one (tauB_tilt θ) (tauB_tilt_nonneg θ hθ)
                  (summable_tauB_tilt θ hθ) (tsum_tauB_tilt θ hθ) n (u - b))
                (tauB_tilt_nonneg θ hθ b)
          _ = tauB_tilt θ b := mul_one _
      · exact summable_tauB_tilt θ hθ
    have hpt : ∀ b : ℕ, tauB b * fiberT tauB n (u - b)
        = Real.exp (-θ * (u:ℝ)) * (tauB_mgf θ) ^ (n + 1)
          * (tauB_tilt θ b * fiberT (tauB_tilt θ) n (u - b)) := by
      intro b
      by_cases hle : b ≤ u
      · have hcast : ((u - b : ℕ) : ℝ) = (u:ℝ) - (b:ℝ) := Nat.cast_sub hle
        have hih := ih (u - b)
        rw [hcast] at hih
        have hexp1 : Real.exp (-θ * ((u:ℝ) - (b:ℝ)))
            = Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (b:ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have htilt : tauB b * Real.exp (θ * (b:ℝ)) = tauB_mgf θ * tauB_tilt θ b := by
          unfold tauB_tilt
          rw [mul_div_cancel₀ _ hM]
        calc tauB b * fiberT tauB n (u - b)
            = tauB b * (Real.exp (-θ * ((u:ℝ) - (b:ℝ))) * (tauB_mgf θ) ^ n
                * fiberT (tauB_tilt θ) n (u - b)) := by rw [hih]
          _ = Real.exp (-θ * (u:ℝ)) * (tauB b * Real.exp (θ * (b:ℝ))) * (tauB_mgf θ) ^ n
                * fiberT (tauB_tilt θ) n (u - b) := by
              rw [hexp1]; ring
          _ = Real.exp (-θ * (u:ℝ)) * (tauB_mgf θ * tauB_tilt θ b) * (tauB_mgf θ) ^ n
                * fiberT (tauB_tilt θ) n (u - b) := by rw [htilt]
          _ = Real.exp (-θ * (u:ℝ)) * (tauB_mgf θ) ^ (n + 1)
                * (tauB_tilt θ b * fiberT (tauB_tilt θ) n (u - b)) := by
              rw [pow_succ]; ring
      · have hub : u - b = 0 := by omega
        rw [hub, fiberT_zero_sum tauB tauB_zero hn,
          fiberT_zero_sum (tauB_tilt θ) (tauB_tilt_zero θ hθ) hn]
        simp
    rw [tsum_congr hpt]
    exact hsum2.tsum_mul_left _

/-! ### The tilted peak: general-`a` binomial peak bound.

The tilted τB has a Bernoulli component on `{2, 4}` with success probability
`a_θ = 1 / (1 + (1/4) * e^{2θ})`, asymmetric (≈ 4/5 at θ = 0), so the
symmetric `binom_peak` / `binom_half_local` do not apply. This section proves
a peak bound for the general-`a` binomial mass `C(g, e) * a^e * (1-a)^(g-e)`,
uniform for `a ∈ [1/10, 9/10]`, by the ratio-product method: monotonicity
from the peak, and a width argument (terms near the peak carry a constant
fraction of the total mass 1).
-/

/-- Single-step ratio for the general-`a` binomial mass. -/
lemma binom_gen_step (g e : ℕ) (a : ℝ) (he : e < g) (ha1 : a < 1) :
    (Nat.choose g (e + 1) : ℝ) * a ^ (e + 1) * (1 - a) ^ (g - (e + 1))
      = ((Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e))
        * (((g - e : ℕ) : ℝ) / ((e + 1 : ℕ) : ℝ)) * (a / (1 - a)) := by
  have keyR : (Nat.choose g (e + 1) : ℝ) * ((e : ℝ) + 1)
      = (Nat.choose g e : ℝ) * ((g : ℝ) - e) := by
    have h2 := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq g e)
    push_cast at h2
    rwa [Nat.cast_sub (le_of_lt he)] at h2
  have hne1 : ((e : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (1 : ℝ) - a ≠ 0 := by
    have h : (0 : ℝ) < 1 - a := by linarith
    exact ne_of_gt h
  have hC : (Nat.choose g (e + 1) : ℝ)
      = (Nat.choose g e : ℝ) * (((g : ℝ) - e) / ((e : ℝ) + 1)) := by
    rw [← mul_div_assoc, eq_div_iff hne1]
    exact keyR
  have hge : ((g - e : ℕ) : ℝ) = (g : ℝ) - e := by
    rw [Nat.cast_sub (le_of_lt he)]
  have he1 : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; ring
  have hpow : (1 - a) ^ (g - e) = (1 - a) ^ (g - (e + 1)) * (1 - a) := by
    have hge1 : g - e = (g - (e + 1)) + 1 := by omega
    rw [hge1, pow_succ]
  rw [hC, hge, he1, hpow]
  field_simp
  ring

/-- Monotonicity of the general-`a` binomial mass to the right of any index
at or above the mean `g * a`. -/
lemma binom_gen_mono (g : ℕ) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (p e : ℕ) (hp : (g : ℝ) * a ≤ (p : ℝ)) (hpe : p ≤ e) (heg : e ≤ g) :
    (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e)
      ≤ (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) := by
  induction e, hpe using Nat.le_induction with
  | base => exact le_refl _
  | succ e he ih =>
    have hga : (g : ℝ) * a ≤ (e : ℝ) := le_trans hp (by exact_mod_cast he)
    have hfac : (((g - e : ℕ) : ℝ) / ((e + 1 : ℕ) : ℝ)) * (a / (1 - a)) ≤ 1 := by
      have hge : ((g - e : ℕ) : ℝ) = (g : ℝ) - e := by
        rw [Nat.cast_sub (by omega : e ≤ g)]
      have he1 : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; ring
      rw [hge, he1]
      have hden : (0 : ℝ) < ((e : ℝ) + 1) * (1 - a) := by
        apply mul_pos (by positivity) (by linarith)
      rw [div_mul_div_comm, div_le_one hden]
      have h1 : ((g : ℝ) - e) * a ≤ ((g : ℝ) - (g : ℝ) * a) * a := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt ha0)
        linarith [hga]
      have h2 : ((g : ℝ) - (g : ℝ) * a) * a = (g : ℝ) * a * (1 - a) := by ring
      have h3 : (g : ℝ) * a * (1 - a) ≤ ((e : ℝ) + 1) * (1 - a) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith : (0 : ℝ) ≤ 1 - a)
        linarith [hga]
      linarith [h1, h2, h3]
    have hstep := binom_gen_step g e a (by omega) ha1
    have hnn : (0 : ℝ) ≤ (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
      apply mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha0) _))
      exact pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) _
    calc (Nat.choose g (e + 1) : ℝ) * a ^ (e + 1) * (1 - a) ^ (g - (e + 1))
        = ((Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e))
          * ((((g - e : ℕ) : ℝ) / ((e + 1 : ℕ) : ℝ)) * (a / (1 - a))) := by
          rw [hstep]; ring
      _ ≤ ((Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e)) * 1 := by
          exact mul_le_mul_of_nonneg_left hfac hnn
      _ = (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by ring
      _ ≤ (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) := ih (by omega)

/-- `1 - x ≥ e^{-2x}` for `0 ≤ x ≤ 1/2` (via `1 + 2x ≤ e^{2x}`). -/
lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : (1 : ℝ) + 2 * x ≤ Real.exp (2 * x) := by
    have h := Real.add_one_le_exp (2 * x)
    linarith [h]
  have h2 : Real.exp (-2 * x) = 1 / Real.exp (2 * x) := by
    rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div]
  rw [h2]
  have h3 : (1 : ℝ) / (1 + 2 * x) ≤ 1 - x := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * x)]
    nlinarith [hx0, hx]
  exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + 2 * x) h1).trans h3

/-- The gap `1 - f_j` for the general-`a` step ratio, where `f_j` is the
ratio `P(j) / P(j-1)` of consecutive general-`a` binomial masses. -/
noncomputable def binomGenX (g : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  ((1 + a / (1 - a)) * ((j : ℝ) - (g : ℝ) * a) - a / (1 - a)) / (j : ℝ)

/-- The step ratio is `1 - binomGenX`. -/
lemma binomGenX_step (g : ℕ) (a : ℝ) (ha1 : a < 1) (e : ℕ) (he : e < g) :
    1 - binomGenX g a (e + 1)
      = (((g - e : ℕ) : ℝ) / ((e + 1 : ℕ) : ℝ)) * (a / (1 - a)) := by
  unfold binomGenX
  have hge : ((g - e : ℕ) : ℝ) = (g : ℝ) - e := by
    rw [Nat.cast_sub (le_of_lt he)]
  have he1 : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; ring
  have hne : (1 : ℝ) - a ≠ 0 := by
    have h : (0 : ℝ) < 1 - a := by linarith
    exact ne_of_gt h
  have hne1 : ((e : ℝ) + 1) ≠ 0 := by positivity
  rw [hge, he1]
  field_simp
  ring

/-- `binomGenX` is nonnegative at and above the mean. -/
lemma binomGenX_nonneg (g : ℕ) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (j : ℕ)
    (hj : (g : ℝ) * a + 1 ≤ (j : ℝ)) : 0 ≤ binomGenX g a j := by
  unfold binomGenX
  apply div_nonneg _ (by positivity)
  have hr : (0 : ℝ) ≤ a / (1 - a) := div_nonneg (le_of_lt ha0) (by linarith)
  have h1r : (0 : ℝ) ≤ 1 + a / (1 - a) := by linarith [hr]
  have hjm : (1 : ℝ) ≤ (j : ℝ) - (g : ℝ) * a := by linarith [hj]
  have h2 : (1 : ℝ) + a / (1 - a) ≤ (1 + a / (1 - a)) * ((j : ℝ) - (g : ℝ) * a) := by
    have h := mul_le_mul_of_nonneg_left hjm h1r
    simpa using h
  linarith [h2, hr]

/-- `binomGenX` is small near the peak: at most `100 * (w+1) / g` for
`j` within `w` of the mean. -/
lemma binomGenX_le (g : ℕ) (a : ℝ) (hg : 1 ≤ g) (ha10 : (1 : ℝ) / 10 ≤ a)
    (ha90 : a ≤ 9 / 10) (j w : ℕ) (hjm : (g : ℝ) * a ≤ (j : ℝ))
    (hjw : (j : ℝ) - (g : ℝ) * a ≤ (w : ℝ) + 1) :
    binomGenX g a j ≤ 100 * ((w : ℝ) + 1) / (g : ℝ) := by
  unfold binomGenX
  have ha1 : a < 1 := by linarith
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hr10 : a / (1 - a) ≤ 9 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - a)]
    linarith
  have h1r10 : (1 : ℝ) + a / (1 - a) ≤ 10 := by linarith [hr10]
  have hnum : (1 + a / (1 - a)) * ((j : ℝ) - (g : ℝ) * a) - a / (1 - a)
      ≤ 10 * ((w : ℝ) + 1) := by
    have hnonneg : (0 : ℝ) ≤ (j : ℝ) - (g : ℝ) * a := by linarith [hjm]
    have h1 : (1 + a / (1 - a)) * ((j : ℝ) - (g : ℝ) * a) ≤ 10 * ((w : ℝ) + 1) :=
      mul_le_mul h1r10 hjw hnonneg (by norm_num)
    have hr0 : (0 : ℝ) ≤ a / (1 - a) := div_nonneg (by linarith) (by linarith)
    linarith [h1, hr0]
  have hjpos : (0 : ℝ) < (j : ℝ) := by
    have hga : (0 : ℝ) < (g : ℝ) * a := mul_pos hg0 (by linarith)
    linarith [hjm, hga]
  have hgle : (g : ℝ) / 10 ≤ (j : ℝ) := by
    have hg10 : (g : ℝ) / 10 ≤ (g : ℝ) * a := by
      have h : (1 : ℝ) / 10 * (g : ℝ) ≤ a * (g : ℝ) :=
        mul_le_mul_of_nonneg_right ha10 (le_of_lt hg0)
      linarith [h]
    linarith [hg10, hjm]
  have h1 : ((1 + a / (1 - a)) * ((j : ℝ) - (g : ℝ) * a) - a / (1 - a)) / (j : ℝ)
      ≤ (10 * ((w : ℝ) + 1)) / (j : ℝ) :=
    (div_le_div_iff_of_pos_right hjpos).mpr hnum
  have hg10pos : (0 : ℝ) < (g : ℝ) / 10 := div_pos hg0 (by norm_num)
  have h2 : (10 * ((w : ℝ) + 1)) / (j : ℝ)
      ≤ (10 * ((w : ℝ) + 1)) / ((g : ℝ) / 10) :=
    (div_le_div_iff_of_pos_left (by positivity) hjpos hg10pos).mpr hgle
  have h3 : (10 * ((w : ℝ) + 1)) / ((g : ℝ) / 10)
      = 100 * ((w : ℝ) + 1) / (g : ℝ) := by
    rw [div_div_eq_mul_div]
    ring
  exact h1.trans (h2.trans (le_of_eq h3))

/-- Lower bound for the general-`a` binomial mass near the peak, by induction
from the peak: `P(e) ≥ P(p) * exp(-2 * Σ x_j)`. -/
lemma binom_gen_lower (g : ℕ) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (p w e : ℕ) (hp : (g : ℝ) * a ≤ (p : ℝ)) (hpw : (p : ℝ) < (g : ℝ) * a + 1)
    (hpe : p ≤ e) (hew : e ≤ p + w) (hpg : p + w ≤ g)
    (hx : ∀ j, p + 1 ≤ j → j ≤ p + w → 0 ≤ binomGenX g a j ∧ binomGenX g a j ≤ 1 / 2) :
    (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
        * Real.exp (-2 * ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j)
      ≤ (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
  induction e, hpe using Nat.le_induction with
  | base =>
    have hI : Finset.Icc (p + 1) p = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hI]
  | succ e he ih =>
    have hstep := binom_gen_step g e a (by omega) ha1
    have hx1 := hx (e + 1) (by omega) (by omega)
    have hexp := one_sub_ge_exp_neg_two hx1.1 hx1.2
    have hfac : (1 : ℝ) - binomGenX g a (e + 1)
        = (((g - e : ℕ) : ℝ) / ((e + 1 : ℕ) : ℝ)) * (a / (1 - a)) :=
      binomGenX_step g a ha1 e (by omega)
    have hnn : (0 : ℝ) ≤ (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
      apply mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha0) _))
      exact pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - a) _
    have hsum : ∑ j ∈ Finset.Icc (p + 1) (e + 1), binomGenX g a j
        = (∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j) + binomGenX g a (e + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : p + 1 ≤ e + 1)]
    have h1 : (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
          * Real.exp (-2 * ∑ j ∈ Finset.Icc (p + 1) (e + 1), binomGenX g a j)
        = ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
          * Real.exp (-2 * ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j))
          * Real.exp (-2 * binomGenX g a (e + 1)) := by
      rw [hsum, show (-2 : ℝ) * ((∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j)
          + binomGenX g a (e + 1))
          = -2 * (∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j)
            + -2 * binomGenX g a (e + 1) by ring, Real.exp_add]
      ring
    have h2 : ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
          * Real.exp (-2 * ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j))
          * Real.exp (-2 * binomGenX g a (e + 1))
        ≤ ((Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e))
          * Real.exp (-2 * binomGenX g a (e + 1)) :=
      mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_nonneg _)
    have h3 : ((Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e))
          * Real.exp (-2 * binomGenX g a (e + 1))
        ≤ (Nat.choose g (e + 1) : ℝ) * a ^ (e + 1) * (1 - a) ^ (g - (e + 1)) := by
      have h3eq : (Nat.choose g (e + 1) : ℝ) * a ^ (e + 1) * (1 - a) ^ (g - (e + 1))
          = ((Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e))
            * (1 - binomGenX g a (e + 1)) := by
        rw [hstep, mul_assoc, ← hfac]
      rw [h3eq]
      exact mul_le_mul_of_nonneg_left hexp hnn
    exact h1 ▸ h2.trans h3

/-- The total gap in a window of width `w ≈ √g / 32` is at most 1. -/
lemma binom_gen_sum_x_le (g : ℕ) (a : ℝ) (hg : 1024 ≤ g) (ha10 : (1 : ℝ) / 10 ≤ a)
    (ha90 : a ≤ 9 / 10) (p w : ℕ) (hp : (g : ℝ) * a ≤ (p : ℝ))
    (hpw : (p : ℝ) < (g : ℝ) * a + 1)
    (hw1 : (w : ℝ) ≤ Real.sqrt (g : ℝ) / 32)
    (hw2 : (w : ℝ) + 1 ≤ Real.sqrt (g : ℝ) / 16) :
    ∑ j ∈ Finset.Icc (p + 1) (p + w), binomGenX g a j ≤ 1 := by
  have hterm : ∀ j ∈ Finset.Icc (p + 1) (p + w),
      binomGenX g a j ≤ 100 * ((w : ℝ) + 1) / (g : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply binomGenX_le g a (by omega : 1 ≤ g) ha10 ha90 j w
    · have hj1 : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : p ≤ j)
      linarith [hp, hj1]
    · have hj2 : (j : ℝ) ≤ (p : ℝ) + (w : ℝ) := by
        exact_mod_cast (by omega : j ≤ p + w)
      linarith [hpw, hj2]
  have hcard : (Finset.Icc (p + 1) (p + w)).card = w := by
    rw [Nat.card_Icc]; omega
  have hsum := Finset.sum_le_card_nsmul (Finset.Icc (p + 1) (p + w))
    (fun j => binomGenX g a j) (100 * ((w : ℝ) + 1) / (g : ℝ)) hterm
  rw [hcard, nsmul_eq_mul] at hsum
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hww : (w : ℝ) * ((w : ℝ) + 1) ≤ (g : ℝ) / 128 := by
    have h1 : (w : ℝ) * ((w : ℝ) + 1)
        ≤ (Real.sqrt (g : ℝ) / 32) * (Real.sqrt (g : ℝ) / 16) :=
      mul_le_mul hw1 hw2 (by positivity) (by positivity)
    have h2 : (Real.sqrt (g : ℝ) / 32) * (Real.sqrt (g : ℝ) / 16) = (g : ℝ) / 512 := by
      rw [div_mul_div_comm]
      have hsq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      rw [hsq]; norm_num
    have h3 : (g : ℝ) / 512 ≤ (g : ℝ) / 128 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 512)]
      have hg0' : (0 : ℝ) ≤ (g : ℝ) := by positivity
      linarith [hg0']
    linarith [h1, h2, h3]
  have h3 : (w : ℝ) * (100 * ((w : ℝ) + 1) / (g : ℝ))
      = 100 * ((w : ℝ) * ((w : ℝ) + 1)) / (g : ℝ) := by
    field_simp
  rw [h3] at hsum
  have h4 : 100 * ((w : ℝ) * ((w : ℝ) + 1)) / (g : ℝ) ≤ 100 / 128 := by
    rw [div_le_iff₀ hg0]
    have h5 : 100 * ((w : ℝ) * ((w : ℝ) + 1)) ≤ 100 * ((g : ℝ) / 128) :=
      mul_le_mul_of_nonneg_left hww (by norm_num)
    linarith [h5]
  exact hsum.trans (h4.trans (by norm_num))

/-- Peak value of the general-`a` binomial mass, uniform for `a ∈ [1/10, 9/10]`:
the mass at the peak index `⌈ga⌉₊` is at most `500 / √(g+1)`. Proved by the
width argument: the terms in a window of width `√g / 32` to the right of the
peak each carry at least `P(p) / 9` of mass, and the total mass is 1. -/
lemma binom_gen_peak_val (g : ℕ) (a : ℝ) (ha10 : (1 : ℝ) / 10 ≤ a)
    (ha90 : a ≤ 9 / 10) :
    (Nat.choose g ⌈(g : ℝ) * a⌉₊ : ℝ) * a ^ ⌈(g : ℝ) * a⌉₊
        * (1 - a) ^ (g - ⌈(g : ℝ) * a⌉₊)
      ≤ 500 / Real.sqrt ((g : ℝ) + 1) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1 : a < 1 := by linarith
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := by positivity
  set p : ℕ := ⌈(g : ℝ) * a⌉₊ with hpdef
  have hp : (g : ℝ) * a ≤ (p : ℝ) := Nat.le_ceil _
  have hpw : (p : ℝ) < (g : ℝ) * a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hple : p ≤ g := by
    rw [hpdef, Nat.ceil_le]
    calc (g : ℝ) * a ≤ (g : ℝ) * (9 / 10) := mul_le_mul_of_nonneg_left ha90 hg0
      _ ≤ (g : ℝ) := by linarith [hg0]
  have htotal : ∑ e ∈ Finset.range (g + 1),
      (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) = 1 := by
    have h := add_pow a (1 - a) g
    rw [add_sub_cancel, one_pow] at h
    calc ∑ e ∈ Finset.range (g + 1), (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e)
        = ∑ k ∈ Finset.range (g + 1), a ^ k * (1 - a) ^ (g - k) * (Nat.choose g k : ℝ) := by
          apply Finset.sum_congr rfl
          intro e _
          ring
      _ = 1 := h.symm
  have hPp : (0 : ℝ) ≤ (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) := by
    apply mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha0) _))
    exact pow_nonneg (by linarith) _
  by_cases hsmall : g < 1024
  · have hPp1 : (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) ≤ 1 := by
      have hmem : p ∈ Finset.range (g + 1) := by
        rw [Finset.mem_range]; omega
      have hnn : ∀ e ∈ Finset.range (g + 1),
          (0 : ℝ) ≤ (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
        intro e _
        apply mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha0) _))
        exact pow_nonneg (by linarith) _
      calc (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
          ≤ ∑ e ∈ Finset.range (g + 1),
            (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) :=
            Finset.single_le_sum hnn hmem
        _ = 1 := htotal
    have hsqrt : Real.sqrt ((g : ℝ) + 1) ≤ 500 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 500)]
      have hg' : ((g : ℝ) + 1) ≤ 500 ^ 2 := by
        have hle : (g : ℝ) ≤ 1024 := by exact_mod_cast (by omega : g ≤ 1024)
        nlinarith [hle]
      exact hg'
    calc (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
        ≤ 1 := hPp1
      _ ≤ 500 / Real.sqrt ((g : ℝ) + 1) := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (g : ℝ) + 1))]
          simpa using hsqrt
  · push_neg at hsmall
    have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    set s : ℕ := Nat.sqrt g with hsdef
    set w : ℕ := s / 32 with hwdef
    have hs2 : (s : ℝ) ^ 2 ≤ (g : ℝ) := by
      have h := Nat.sqrt_le g
      have h' : (s : ℝ) * (s : ℝ) ≤ (g : ℝ) := by exact_mod_cast h
      rw [sq]
      exact h'
    have hsle : (s : ℝ) ≤ Real.sqrt (g : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hs2
    have hsqrt32 : (32 : ℝ) ≤ Real.sqrt (g : ℝ) := by
      rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 32) (by positivity)]
      have h1024 : (1024 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hsmall
      rw [show (32 : ℝ) ^ 2 = 1024 by norm_num]
      exact h1024
    have hw1 : (w : ℝ) ≤ Real.sqrt (g : ℝ) / 32 := by
      have h1 : (w : ℝ) ≤ (s : ℝ) / 32 := by
        rw [hwdef]
        exact Nat.cast_div_le
      have h2 : (s : ℝ) / 32 ≤ Real.sqrt (g : ℝ) / 32 :=
        (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 32)).mpr hsle
      exact h1.trans h2
    have hw2 : (w : ℝ) + 1 ≤ Real.sqrt (g : ℝ) / 16 := by
      have h1 : (w : ℝ) + 1 ≤ Real.sqrt (g : ℝ) / 32 + 1 := by linarith [hw1]
      have h2 : (1 : ℝ) ≤ Real.sqrt (g : ℝ) / 32 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
        simpa using hsqrt32
      linarith [h1, h2]
    have hpg : p + w ≤ g := by
      have hple2 : (p : ℝ) ≤ (9 : ℝ) / 10 * (g : ℝ) + 1 := by
        have hga : (g : ℝ) * a ≤ (9 : ℝ) / 10 * (g : ℝ) := by
          calc (g : ℝ) * a ≤ (g : ℝ) * (9 / 10) := mul_le_mul_of_nonneg_left ha90 hg0
            _ = (9 : ℝ) / 10 * (g : ℝ) := by ring
        linarith [hpw, hga]
      have hwle : (w : ℝ) ≤ (g : ℝ) / 32 := by
        have h1 : Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
          rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (g : ℝ))]
          have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
          nlinarith [hg1, hg0]
        linarith [hw1, h1]
      have h : ((p + w : ℕ) : ℝ) ≤ (g : ℝ) := by
        push_cast
        have hg1024 : (1024 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hsmall
        linarith [hple2, hwle, hg1024]
      exact_mod_cast h
    have hw1ge : Real.sqrt (g : ℝ) / 32 ≤ (w : ℝ) + 1 := by
      have hsqrt_lt : Real.sqrt (g : ℝ) < (s : ℝ) + 1 := by
        have hnat := Nat.lt_succ_sqrt g
        have hcast : ((s + 1 : ℕ) : ℝ) ^ 2 > (g : ℝ) := by
          have h2 : (s + 1) * (s + 1) > g := hnat
          have h3 : (((s + 1) * (s + 1) : ℕ) : ℝ) > (g : ℝ) := by exact_mod_cast h2
          push_cast at h3
          rw [sq]
          push_cast
          exact h3
        have h : (g : ℝ) < ((s : ℝ) + 1) ^ 2 := by
          have h4 := hcast
          push_cast at h4
          exact h4
        exact (Real.sqrt_lt (by positivity) (by positivity)).mpr h
      have h2 : (s : ℝ) + 1 ≤ 32 * ((w : ℝ) + 1) := by
        have hnat : s + 1 ≤ 32 * (w + 1) := by
          rw [hwdef]
          have hmod : s % 32 < 32 := Nat.mod_lt _ (by norm_num)
          have hdm : 32 * (s / 32) + s % 32 = s := Nat.div_add_mod s 32
          omega
        exact_mod_cast hnat
      linarith [hsqrt_lt, h2]
    have hx : ∀ j, p + 1 ≤ j → j ≤ p + w →
        0 ≤ binomGenX g a j ∧ binomGenX g a j ≤ 1 / 2 := by
      intro j hj1 hj2
      have hjm : (g : ℝ) * a ≤ (j : ℝ) := by
        have hj1' : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : p ≤ j)
        linarith [hp, hj1']
      have hjw : (j : ℝ) - (g : ℝ) * a ≤ (w : ℝ) + 1 := by
        have hj2' : (j : ℝ) ≤ (p : ℝ) + (w : ℝ) := by exact_mod_cast (by omega : j ≤ p + w)
        linarith [hpw, hj2']
      constructor
      · apply binomGenX_nonneg g a ha0 ha1 j
        have hj1' : ((p : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith [hp, hj1']
      · have hle := binomGenX_le g a (by omega : 1 ≤ g) ha10 ha90 j w hjm hjw
        have hle2 : 100 * ((w : ℝ) + 1) / (g : ℝ) ≤ 1 / 2 := by
          have h1 : 100 * ((w : ℝ) + 1) ≤ 100 * (Real.sqrt (g : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hw2 (by norm_num)
          have h2 : 100 * ((w : ℝ) + 1) / (g : ℝ)
              ≤ 100 * (Real.sqrt (g : ℝ) / 16) / (g : ℝ) :=
            (div_le_div_iff_of_pos_right hgpos).mpr h1
          have h3 : 100 * (Real.sqrt (g : ℝ) / 16) / (g : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hgpos]
            have hsq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) :=
              Real.mul_self_sqrt hg0
            have hprod : (0 : ℝ) ≤ (Real.sqrt (g : ℝ) - 25 / 2) * Real.sqrt (g : ℝ) :=
              mul_nonneg (by linarith [hsqrt32]) (Real.sqrt_nonneg _)
            nlinarith [hsq, hprod]
          exact h2.trans h3
        exact hle.trans hle2
    have hlower : ∀ e ∈ Finset.Icc p (p + w),
        (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) * Real.exp (-2)
          ≤ (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
      intro e he
      rw [Finset.mem_Icc] at he
      have hlb := binom_gen_lower g a ha0 ha1 p w e hp hpw he.1 he.2 hpg hx
      have hSe : ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j ≤ 1 := by
        have hsub : Finset.Icc (p + 1) e ⊆ Finset.Icc (p + 1) (p + w) := by
          intro j hj
          rw [Finset.mem_Icc] at hj ⊢
          omega
        have hnn : ∀ j ∈ Finset.Icc (p + 1) (p + w), 0 ≤ binomGenX g a j := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact (hx j hj.1 hj.2).1
        calc ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j
            ≤ ∑ j ∈ Finset.Icc (p + 1) (p + w), binomGenX g a j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnn j hj)
          _ ≤ 1 := binom_gen_sum_x_le g a hsmall ha10 ha90 p w hp hpw hw1 hw2
      have hS0 : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j :=
        Finset.sum_nonneg (fun j hj => by
          rw [Finset.mem_Icc] at hj
          exact (hx j hj.1 (le_trans hj.2 he.2)).1)
      have hexp : Real.exp (-2) ≤ Real.exp (-2 * ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j) := by
        apply Real.exp_le_exp.mpr
        linarith [hSe, hS0]
      calc (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) * Real.exp (-2)
          ≤ (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
            * Real.exp (-2 * ∑ j ∈ Finset.Icc (p + 1) e, binomGenX g a j) :=
            mul_le_mul_of_nonneg_left hexp hPp
        _ ≤ (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := hlb
    have hcard : (Finset.Icc p (p + w)).card = w + 1 := by
      rw [Nat.card_Icc]; omega
    have hsum_window : ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
          * Real.exp (-2))
        ≤ ∑ e ∈ Finset.Icc p (p + w),
          (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
      have h := Finset.sum_le_sum (fun e he => hlower e he)
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
      exact h
    have hwindow_le_total : ∑ e ∈ Finset.Icc p (p + w),
        (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) ≤ 1 := by
      calc ∑ e ∈ Finset.Icc p (p + w),
            (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e)
          ≤ ∑ e ∈ Finset.range (g + 1),
            (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro e he
              rw [Finset.mem_Icc] at he
              rw [Finset.mem_range]
              omega
            · intro e _ _
              apply mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt ha0) _))
              exact pow_nonneg (by linarith) _
        _ = 1 := htotal
    have hexp9 : (1 : ℝ) / 9 ≤ Real.exp (-2) := by
      have h2 : Real.exp 2 < 9 := by
        have h1 := Real.exp_one_lt_d9
        have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        have hmul : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
          mul_lt_mul'' h1 h1 (le_of_lt hpos) (le_of_lt hpos)
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        rw [heq]
        linarith [hmul]
      have h3 : Real.exp (-2) = 1 / Real.exp 2 := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg, inv_eq_one_div]
      rw [h3]
      exact one_div_le_one_div_of_le (Real.exp_pos 2) h2.le
    have hle1 : ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p))
          * (1 / 9) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ ((w : ℝ) + 1)
          * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)) :=
        mul_nonneg (by positivity) hPp
      have hle : ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p))
            * (1 / 9)
          ≤ ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p))
            * Real.exp (-2) :=
        mul_le_mul_of_nonneg_left hexp9 hnn
      have hle2 : ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p))
            * Real.exp (-2)
          = ((w : ℝ) + 1) * (((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p))
            * Real.exp (-2)) := by ring
      have hle3 : ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p))
            * Real.exp (-2) ≤ 1 := by
        rw [hle2]
        exact hsum_window.trans hwindow_le_total
      exact hle.trans hle3
    have hPp_le : (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)
        ≤ 9 / ((w : ℝ) + 1) := by
      have hwpos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hwpos]
      have h9 : ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)) ≤ 9 := by
        nlinarith [hle1]
      have hcomm : (Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p) * ((w : ℝ) + 1)
          = ((w : ℝ) + 1) * ((Nat.choose g p : ℝ) * a ^ p * (1 - a) ^ (g - p)) := by ring
      rw [hcomm]
      exact h9
    have hfinal : (9 : ℝ) / ((w : ℝ) + 1) ≤ 500 / Real.sqrt ((g : ℝ) + 1) := by
      have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
      have h1 : Real.sqrt ((g : ℝ) + 1) ≤ (3 / 2) * Real.sqrt (g : ℝ) := by
        have hg1 : (g : ℝ) + 1 ≤ 2 * (g : ℝ) := by
          have hg1024 : (1024 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hsmall
          linarith
        calc Real.sqrt ((g : ℝ) + 1) ≤ Real.sqrt (2 * (g : ℝ)) := Real.sqrt_le_sqrt hg1
          _ = Real.sqrt 2 * Real.sqrt (g : ℝ) := Real.sqrt_mul (by norm_num) _
          _ ≤ (3 / 2) * Real.sqrt (g : ℝ) :=
              mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
      have hwpos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
      have hsqrtg1pos : (0 : ℝ) < Real.sqrt ((g : ℝ) + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hwpos, div_mul_eq_mul_div, le_div_iff₀ hsqrtg1pos]
      have h2 : (9 : ℝ) * Real.sqrt ((g : ℝ) + 1) ≤ 9 * ((3 / 2) * Real.sqrt (g : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h3 : (9 : ℝ) * ((3 / 2) * Real.sqrt (g : ℝ)) ≤ 500 * ((w : ℝ) + 1) := by
        have h4 : (27 : ℝ) / 2 * Real.sqrt (g : ℝ) ≤ (500 : ℝ) / 32 * Real.sqrt (g : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          norm_num
        have h5 : (500 : ℝ) / 32 * Real.sqrt (g : ℝ) ≤ 500 * ((w : ℝ) + 1) := by
          have h6 : (500 : ℝ) * (Real.sqrt (g : ℝ) / 32) ≤ 500 * ((w : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hw1ge (by norm_num)
          have h7 : (500 : ℝ) / 32 * Real.sqrt (g : ℝ) = 500 * (Real.sqrt (g : ℝ) / 32) := by ring
          rw [h7]
          exact h6
        linarith [h4, h5]
      linarith [h2, h3]
    exact hPp_le.trans hfinal

/-- Full general-`a` binomial peak bound: every mass is at most `500 / √(g+1)`,
uniform for `a ∈ [1/10, 9/10]`. The right side follows from monotonicity from
the peak; the left side follows by symmetry `a ↦ 1 - a`. -/
lemma binom_gen_peak (g : ℕ) (a : ℝ) (ha10 : (1 : ℝ) / 10 ≤ a) (ha90 : a ≤ 9 / 10)
    (e : ℕ) (he : e ≤ g) :
    (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e)
      ≤ 500 / Real.sqrt ((g : ℝ) + 1) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1 : a < 1 := by linarith
  have hp : (g : ℝ) * a ≤ (⌈(g : ℝ) * a⌉₊ : ℝ) := Nat.le_ceil _
  have hpw : (⌈(g : ℝ) * a⌉₊ : ℝ) < (g : ℝ) * a + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  by_cases hge : ⌈(g : ℝ) * a⌉₊ ≤ e
  · exact (binom_gen_mono g a ha0 ha1 ⌈(g : ℝ) * a⌉₊ e hp hge he).trans
      (binom_gen_peak_val g a ha10 ha90)
  · push_neg at hge
    have hsym : (Nat.choose g e : ℝ) * a ^ e * (1 - a) ^ (g - e)
        = (Nat.choose g (g - e) : ℝ) * (1 - a) ^ (g - e)
          * (1 - (1 - a)) ^ (g - (g - e)) := by
      rw [Nat.choose_symm he]
      have hge2 : g - (g - e) = e := by omega
      rw [hge2]
      ring
    rw [hsym]
    have ha10' : (1 : ℝ) / 10 ≤ 1 - a := by linarith
    have ha90' : 1 - a ≤ 9 / 10 := by linarith
    have hp' : (g : ℝ) * (1 - a) ≤ (⌈(g : ℝ) * (1 - a)⌉₊ : ℝ) := Nat.le_ceil _
    have hge' : ⌈(g : ℝ) * (1 - a)⌉₊ ≤ g - e := by
      rw [Nat.ceil_le]
      have hcast : ((g - e : ℕ) : ℝ) = (g : ℝ) - e := by rw [Nat.cast_sub he]
      rw [hcast]
      have hega : (e : ℝ) < (g : ℝ) * a := by
        have h1 : e + 1 ≤ ⌈(g : ℝ) * a⌉₊ := hge
        have h2 : ((e : ℝ) + 1) ≤ (⌈(g : ℝ) * a⌉₊ : ℝ) := by exact_mod_cast h1
        linarith [h2, hpw]
      nlinarith [hega]
    exact (binom_gen_mono g (1 - a) (by linarith) (by linarith)
      ⌈(g : ℝ) * (1 - a)⌉₊ (g - e) hp' hge' (by omega)).trans
      (binom_gen_peak_val g (1 - a) ha10' ha90')

/-! ### The Bernoulli component of the tilted τB.

The tilted τB has a Bernoulli component on `{2, 4}`: with `p_θ` the total
mass on `{2, 4}` and `a_θ = tilt(2) / p_θ`, the component is `bern a_θ`.
Its fiber is an exact binomial mass, so `binom_gen_peak` applies to it.
-/

/-- Bernoulli weight on `{2, 4}` with `P(2) = a`. -/
noncomputable def bern (a : ℝ) (b : ℕ) : ℝ :=
  if b = 2 then a else if b = 4 then 1 - a else 0

lemma bern_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : ℕ) : 0 ≤ bern a b := by
  unfold bern
  split_ifs <;> linarith

lemma summable_bern (a : ℝ) : Summable (bern a) := by
  have h : bern a = fun b : ℕ => a * (if b = 2 then (1 : ℝ) else 0)
      + (1 - a) * (if b = 4 then (1 : ℝ) else 0) := by
    funext b
    unfold bern
    by_cases h2 : b = 2 <;> by_cases h4 : b = 4 <;> simp [h2, h4]
  rw [h]
  exact Summable.add ((summable_ite_single 2).mul_left _)
    ((summable_ite_single 4).mul_left _)

/-- A tsum against `bern` collapses to the two supporting points. -/
lemma bern_tsum_collapse (a : ℝ) (F : ℕ → ℝ) :
    (∑' b : ℕ, bern a b * F b) = a * F 2 + (1 - a) * F 4 := by
  calc (∑' b : ℕ, bern a b * F b)
      = ∑ b ∈ ({2, 4} : Finset ℕ), bern a b * F b := by
        apply tsum_eq_sum
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        unfold bern
        rw [if_neg (by omega : ¬ b = 2), if_neg (by omega : ¬ b = 4)]
        simp
    _ = a * F 2 + (1 - a) * F 4 := by
        rw [Finset.sum_insert (by simp), Finset.sum_singleton]
        simp [bern]

/-- A `bern` fiber vanishes below the minimum sum `2g`. -/
lemma bern_fiber_eq_zero_of_lt (a : ℝ) (g s : ℕ) (h : s < 2 * g) :
    fiberT (bern a) g s = 0 := by
  show (∑' bs : List ℕ, if bs.length = g ∧ bs.sum = s then (bs.map (bern a)).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = g ∧ bs.sum = s then (bs.map (bern a)).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = g ∧ bs.sum = s
    · have hex : ∃ x ∈ bs, x < 2 := by
        by_contra hcon
        push_neg at hcon
        have hsum : bs.length * 2 ≤ bs.sum := by
          have h := List.sum_le_sum (l := bs) (f := fun _ => 2) (g := fun x => x)
            (fun x hx => hcon x hx)
          simpa using h
        omega
      obtain ⟨x, hxmem, hxlt⟩ := hex
      have h0 : bern a x = 0 := by
        unfold bern
        rw [if_neg (by omega : ¬ x = 2), if_neg (by omega : ¬ x = 4)]
      have h0mem : (0 : ℝ) ∈ bs.map (bern a) := List.mem_map.mpr ⟨x, hxmem, h0⟩
      rw [ite_eq_left hcond, List.prod_eq_zero_iff.mpr h0mem]
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- A `bern` fiber vanishes above the maximum sum `4g`. -/
lemma bern_fiber_eq_zero_of_gt (a : ℝ) (g s : ℕ) (h : 4 * g < s) :
    fiberT (bern a) g s = 0 := by
  show (∑' bs : List ℕ, if bs.length = g ∧ bs.sum = s then (bs.map (bern a)).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = g ∧ bs.sum = s then (bs.map (bern a)).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = g ∧ bs.sum = s
    · have hex : ∃ x ∈ bs, 4 < x := by
        by_contra hcon
        push_neg at hcon
        have hsum : bs.sum ≤ bs.length * 4 := by
          have h := List.sum_le_sum (l := bs) (f := fun x => x) (g := fun _ => 4)
            (fun x hx => hcon x hx)
          simpa using h
        omega
      obtain ⟨x, hxmem, hxlt⟩ := hex
      have h0 : bern a x = 0 := by
        unfold bern
        rw [if_neg (by omega : ¬ x = 2), if_neg (by omega : ¬ x = 4)]
      have h0mem : (0 : ℝ) ∈ bs.map (bern a) := List.mem_map.mpr ⟨x, hxmem, h0⟩
      rw [ite_eq_left hcond, List.prod_eq_zero_iff.mpr h0mem]
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- Exact fiber formula for the Bernoulli component: `k` entries equal to 4
among `g` entries, the rest equal to 2. -/
lemma bern_fiber (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (g k : ℕ) (hk : k ≤ g) :
    fiberT (bern a) g (2 * g + 2 * k)
      = (Nat.choose g k : ℝ) * a ^ (g - k) * (1 - a) ^ k := by
  have hbern0 : bern a 0 = 0 := by unfold bern; simp
  induction g generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    show fiberT (bern a) 0 (2 * 0 + 2 * 0) = _
    rw [fiberT_zero]
    simp
  | succ g ih =>
    by_cases hg0 : g = 0
    · subst hg0
      rw [fiberT_one]
      interval_cases k <;> simp [bern]
    · have hcons := fiberT_cons_sub (bern a) (summable_bern a) (bern_nonneg a ha0 ha1)
        hbern0 (m := g) (by omega) (2 * (g + 1) + 2 * k)
      rw [hcons, bern_tsum_collapse]
      have e1 : 2 * (g + 1) + 2 * k - 2 = 2 * g + 2 * k := by omega
      rw [e1]
      by_cases hk0 : k = 0
      · subst hk0
        have h2 : 2 * (g + 1) + 2 * 0 - 4 = 2 * g - 2 := by omega
        rw [h2, bern_fiber_eq_zero_of_lt a g (2 * g - 2) (by omega), ih 0 (by omega)]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
          mul_zero, add_zero]
        rw [pow_succ]
        ring
      · by_cases hkg : k = g + 1
        · subst hkg
          have h3 : 2 * (g + 1) + 2 * (g + 1) - 4 = 2 * g + 2 * g := by omega
          rw [h3, bern_fiber_eq_zero_of_gt a g (2 * g + 2 * (g + 1)) (by omega),
            ih g (by omega)]
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
            mul_zero, add_zero]
          rw [pow_succ]
          ring
        · have hk' : k ≤ g := by omega
          have e2 : 2 * (g + 1) + 2 * k - 4 = 2 * g + 2 * (k - 1) := by omega
          rw [e2, ih k hk', ih (k - 1) (by omega)]
          have hPascal : (Nat.choose (g + 1) k : ℝ)
              = (Nat.choose g k : ℝ) + (Nat.choose g (k - 1) : ℝ) := by
            have h := Nat.choose_succ_succ g (k - 1)
            have hk1 : (k - 1).succ = k := by omega
            rw [hk1] at h
            have h' : (Nat.choose (g + 1) k : ℝ)
                = (Nat.choose g (k - 1) : ℝ) + (Nat.choose g k : ℝ) := by exact_mod_cast h
            rw [h', add_comm]
          rw [hPascal]
          have hexp1 : g - (k - 1) = (g - k) + 1 := by omega
          have hexp2 : (g + 1) - k = (g - k) + 1 := by omega
          rw [hexp1, hexp2, pow_succ]
          have hkey : (1 - a) ^ k = (1 - a) ^ (k - 1) * (1 - a) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [hkey]
          ring

/-- A list with all entries in `{2, 4}` has sum `2 * length + 2 * (# of 4s)`. -/
lemma bern_sum_form (bs : List ℕ) (h : ∀ x ∈ bs, x = 2 ∨ x = 4) :
    ∃ m, m ≤ bs.length ∧ bs.sum = 2 * bs.length + 2 * m := by
  induction bs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    have hx : x = 2 ∨ x = 4 := h x (by simp)
    obtain ⟨m, hm, hsum⟩ := ih (fun y hy => h y (by simp [hy]))
    cases hx with
    | inl hx2 =>
      refine ⟨m, Nat.le_succ_of_le hm, ?_⟩
      simp only [List.sum_cons, List.length_cons]
      rw [hx2]
      omega
    | inr hx4 =>
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
      simp only [List.sum_cons, List.length_cons]
      rw [hx4]
      omega

/-- A `bern` fiber vanishes unless the sum has the form `2k + 2m`. -/
lemma bern_fiber_eq_zero (a : ℝ) (k t : ℕ) (h : ¬∃ m, m ≤ k ∧ t = 2 * k + 2 * m) :
    fiberT (bern a) k t = 0 := by
  show (∑' bs : List ℕ, if bs.length = k ∧ bs.sum = t then (bs.map (bern a)).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = k ∧ bs.sum = t then (bs.map (bern a)).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = k ∧ bs.sum = t
    · rw [ite_eq_left hcond]
      by_contra hprod
      have hne : ∀ x ∈ bs, bern a x ≠ 0 := by
        intro x hx h0
        apply hprod
        exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨x, hx, h0⟩)
      have hall : ∀ x ∈ bs, x = 2 ∨ x = 4 := by
        intro x hx
        by_contra hcon
        apply hne x hx
        unfold bern
        push_neg at hcon
        rw [if_neg hcon.1, if_neg hcon.2]
      obtain ⟨m, hm, hsum⟩ := bern_sum_form bs hall
      apply h
      rw [hcond.1] at hm
      rw [hcond.1, hcond.2] at hsum
      exact ⟨m, hm, hsum⟩
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- Peak bound for the Bernoulli fiber, from the general-`a` binomial peak. -/
lemma bern_peak (a : ℝ) (ha10 : (1 : ℝ) / 10 ≤ a) (ha90 : a ≤ 9 / 10) (k t : ℕ) :
    fiberT (bern a) k t ≤ 500 / Real.sqrt ((k : ℝ) + 1) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1 : a < 1 := by linarith
  by_cases ht : ∃ m, m ≤ k ∧ t = 2 * k + 2 * m
  · obtain ⟨m, hm, rfl⟩ := ht
    rw [bern_fiber a (by linarith) (by linarith) k m hm]
    have h := binom_gen_peak k a ha10 ha90 (k - m) (by omega)
    have hC : (Nat.choose k (k - m) : ℝ) = (Nat.choose k m : ℝ) := by
      have h' : Nat.choose k (k - m) = Nat.choose k m := by
        have h1 := Nat.choose_symm (show k - m ≤ k by omega)
        have h2 : k - (k - m) = m := by omega
        rw [h2] at h1
        exact h1.symm
      exact_mod_cast h'
    have h2 : k - (k - m) = m := by omega
    rw [hC, h2] at h
    exact h
  · rw [bern_fiber_eq_zero a k t ht]
    positivity

/-- Reciprocal-binomial-moment identity: `E[1/(K+1)] = (1 - (1-p)^(n+1)) / ((n+1) p)`
for `K ~ Binom(n, p)`, in multiplied-out form. -/
lemma recip_binom_sum (p : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * p * ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / ((k : ℝ) + 1)
    = 1 - (1 - p) ^ (n + 1) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) + 1) * p * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / ((k : ℝ) + 1))
      = (Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - k) := by
    intro k hk
    have hC : ((n : ℝ) + 1) * (Nat.choose n k : ℝ)
        = (Nat.choose (n + 1) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      have h := Nat.add_one_mul_choose_eq n k
      exact_mod_cast h
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    linear_combination (p ^ (k + 1) * (1 - p) ^ (n - k)) * hC
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm]
  have h1 : (∑ j ∈ Finset.range (n + 1 + 1),
      (Nat.choose (n + 1) j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)) = 1 := by
    have h := add_pow p (1 - p) (n + 1)
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    calc ∑ j ∈ Finset.range (n + 1 + 1),
          (Nat.choose (n + 1) j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)
        = ∑ j ∈ Finset.range (n + 1 + 1),
          p ^ j * (1 - p) ^ (n + 1 - j) * (Nat.choose (n + 1) j : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 1 := h.symm
  have h2 := Finset.sum_range_succ' (f := fun j => (Nat.choose (n + 1) j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)) (n + 1)
  rw [h1] at h2
  have hf0 : (Nat.choose (n + 1) 0 : ℝ) * p ^ 0 * (1 - p) ^ (n + 1 - 0) = (1 - p) ^ (n + 1) := by simp
  rw [hf0] at h2
  have h3 : ∑ j ∈ Finset.range (n + 1),
      (Nat.choose (n + 1) (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n + 1 - (j + 1))
      = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose (n + 1) (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - k) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    have he : n + 1 - (j + 1) = n - j := by omega
    rw [he]
  rw [← h3]
  linarith [h2]

/-- Cauchy–Schwarz consequence: `E[1/√(K+1)] ≤ 1/√((n+1) p)` for `K ~ Binom(n, p)`. -/
lemma recip_sqrt_binom_sum (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / Real.sqrt ((k : ℝ) + 1)
    ≤ 1 / Real.sqrt (((n : ℝ) + 1) * p) := by
  have hw_nonneg : ∀ k, 0 ≤ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    intro k
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
      (pow_nonneg (by linarith) _)
  have hsum1 : ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
    have h := add_pow p (1 - p) n
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    calc ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1),
          p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ = 1 := h.symm
  have hpos : (0:ℝ) < ((n : ℝ) + 1) * p := by positivity
  have hsum2 : ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / ((k : ℝ) + 1)
      = (1 - (1 - p) ^ (n + 1)) / (((n : ℝ) + 1) * p) := by
    have h := recip_binom_sum p n
    rw [← h, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k => Real.sqrt ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)))
    (fun k => Real.sqrt ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))
      / Real.sqrt ((k : ℝ) + 1))
  have hsq1 : ∀ k ∈ Finset.range (n + 1),
      Real.sqrt ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))
        * (Real.sqrt ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))
          / Real.sqrt ((k : ℝ) + 1))
      = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / Real.sqrt ((k : ℝ) + 1) := by
    intro k _
    rw [← mul_div_assoc, Real.mul_self_sqrt (hw_nonneg k)]
  have hsq2 : ∀ k ∈ Finset.range (n + 1),
      (Real.sqrt ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))) ^ 2
      = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    intro k _
    exact Real.sq_sqrt (hw_nonneg k)
  have hsq3 : ∀ k ∈ Finset.range (n + 1),
      (Real.sqrt ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))
        / Real.sqrt ((k : ℝ) + 1)) ^ 2
      = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / ((k : ℝ) + 1) := by
    intro k _
    rw [div_pow, Real.sq_sqrt (hw_nonneg k),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ (k : ℝ) + 1)]
  rw [Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, Finset.sum_congr rfl hsq3,
    hsum1, hsum2] at hcs
  have h1mp : (0:ℝ) ≤ (1 - p) ^ (n + 1) := pow_nonneg (by linarith) _
  have hbound : (1 - (1 - p) ^ (n + 1)) / (((n : ℝ) + 1) * p)
      ≤ 1 / (((n : ℝ) + 1) * p) := by
    rw [div_le_div_iff_of_pos_right hpos]
    linarith
  have hS_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / Real.sqrt ((k : ℝ) + 1) := by
    apply Finset.sum_nonneg
    intro k _
    exact div_nonneg (hw_nonneg k) (Real.sqrt_nonneg _)
  have hle2 : (∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / Real.sqrt ((k : ℝ) + 1)) ^ 2
      ≤ 1 / (((n : ℝ) + 1) * p) := by
    rw [one_mul] at hcs
    exact le_trans hcs hbound
  have hfin : ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) / Real.sqrt ((k : ℝ) + 1)
      ≤ Real.sqrt (1 / (((n : ℝ) + 1) * p)) := by
    rw [← Real.sqrt_sq hS_nonneg]
    exact Real.sqrt_le_sqrt hle2
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one] at hfin
  exact hfin

/-- The fibers of a probability weight sum to 1 (proved via `ENNReal` double
counting, since the real double sum needs summability first). -/
lemma fiberT_total (f : ℕ → ℝ) (hfn : ∀ b, 0 ≤ f b) (hf : Summable f)
    (htsum : ∑' b, f b = 1) (m : ℕ) : ∑' s, fiberT f m s = 1 := by
  have hprod_nonneg : ∀ bs : List ℕ, 0 ≤ (bs.map f).prod := fun bs =>
    List.prod_nonneg (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact hfn y)
  have hENN : ∑' s, ENNReal.ofReal (fiberT f m s) = 1 := by
    have hstep : ∀ s : ℕ, ENNReal.ofReal (fiberT f m s)
        = ∑' bs : List ℕ, ENNReal.ofReal
          (if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0) := by
      intro s
      have hsum_fib : Summable (fun bs : List ℕ =>
          if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0) := by
        apply Summable.of_nonneg_of_le (f := fun bs : List ℕ =>
          if bs.length = m then (bs.map f).prod else 0)
        · intro bs
          by_cases hcond : bs.length = m ∧ bs.sum = s
          · rw [ite_eq_left hcond]
            exact hprod_nonneg bs
          · rw [ite_eq_right hcond]
        · intro bs
          by_cases hcond : bs.length = m ∧ bs.sum = s
          · rw [ite_eq_left hcond, ite_eq_left hcond.1]
          · rw [ite_eq_right hcond]
            by_cases h2 : bs.length = m
            · rw [ite_eq_left h2]
              exact hprod_nonneg bs
            · rw [ite_eq_right h2]
        · exact (list_tsum_prod f hfn hf m).1
      rw [show fiberT f m s = ∑' bs : List ℕ,
          if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0 from rfl]
      exact ENNReal.ofReal_tsum_of_nonneg (fun bs => by
        by_cases hcond : bs.length = m ∧ bs.sum = s
        · rw [ite_eq_left hcond]
          exact hprod_nonneg bs
        · rw [ite_eq_right hcond]) hsum_fib
    rw [tsum_congr hstep, tsum_comm]
    have hinner : ∀ bs : List ℕ,
        (∑' s : ℕ, ENNReal.ofReal
          (if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0))
        = ENNReal.ofReal (if bs.length = m then (bs.map f).prod else 0) := by
      intro bs
      rw [tsum_eq_single bs.sum]
      · by_cases hlen : bs.length = m
        · rw [ite_eq_left ⟨hlen, rfl⟩, ite_eq_left hlen]
        · rw [ite_eq_right (fun h => hlen h.1), ite_eq_right hlen]
      · intro s hs
        rw [ite_eq_right (fun h => hs h.2.symm)]
        simp
    rw [tsum_congr hinner,
      ← ENNReal.ofReal_tsum_of_nonneg (fun bs => by
        by_cases hlen : bs.length = m
        · rw [ite_eq_left hlen]
          exact hprod_nonneg bs
        · rw [ite_eq_right hlen]) (list_tsum_prod f hfn hf m).1]
    rw [(list_tsum_prod f hfn hf m).2, htsum, one_pow]
    simp
  have hsumm : Summable (fun s => fiberT f m s) := by
    apply summable_of_sum_range_le (fun s => fiberT_nonneg f hfn m s)
    intro N
    have h1 : ENNReal.ofReal (∑ s ∈ Finset.range N, fiberT f m s)
        ≤ ∑' s, ENNReal.ofReal (fiberT f m s) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => fiberT_nonneg f hfn m s)]
      exact sum_le_tsum _
    rw [hENN, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp h1
  have hfinal := ENNReal.ofReal_tsum_of_nonneg (fun s => fiberT_nonneg f hfn m s) hsumm
  rw [hENN] at hfinal
  have hnn : 0 ≤ ∑' s, fiberT f m s := tsum_nonneg (fun s => fiberT_nonneg f hfn m s)
  have hto := congrArg ENNReal.toReal hfinal
  rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at hto
  exact hto

/-- Convolution fiber: the `B`-part and `R`-part fibers convolved at total `u`. -/
noncomputable def convFiber (B R : ℕ → ℝ) (k m u : ℕ) : ℝ :=
  ∑' s : ℕ, if s ≤ u then fiberT B k s * fiberT R m (u - s) else 0

lemma convFiber_nonneg (B R : ℕ → ℝ) (hB : ∀ b, 0 ≤ B b) (hR : ∀ b, 0 ≤ R b)
    (k m u : ℕ) : 0 ≤ convFiber B R k m u := by
  unfold convFiber
  apply tsum_nonneg
  intro s
  by_cases hs : s ≤ u
  · rw [ite_eq_left hs]
    exact mul_nonneg (fiberT_nonneg B hB k s) (fiberT_nonneg R hR m (u - s))
  · rw [ite_eq_right hs]

/-- A convolution fiber at total 0 vanishes when at least one side has
positive length (and the corresponding weight vanishes at 0). -/
lemma convFiber_zero (B R : ℕ → ℝ) (hB0 : B 0 = 0) (hR0 : R 0 = 0)
    (k m : ℕ) (hkm : 1 ≤ k + m) : convFiber B R k m 0 = 0 := by
  unfold convFiber
  rw [tsum_eq_single 0]
  · rw [ite_eq_left (le_refl 0)]
    simp only [Nat.sub_self]
    by_cases hk : 1 ≤ k
    · rw [fiberT_zero_sum B hB0 hk, zero_mul]
    · have hm : 1 ≤ m := by omega
      rw [fiberT_zero_sum R hR0 hm, mul_zero]
  · intro s hs
    by_cases hle : s ≤ 0
    · exfalso
      exact hs (by omega)
    · rw [ite_eq_right hle]

lemma convFiber_zero_left (B R : ℕ → ℝ) (m u : ℕ) :
    convFiber B R 0 m u = fiberT R m u := by
  unfold convFiber
  rw [tsum_eq_single 0]
  · rw [ite_eq_left (Nat.zero_le u), fiberT_zero]
    simp
  · intro s hs
    by_cases hle : s ≤ u
    · rw [ite_eq_left hle, fiberT_zero]
      simp [hs]
    · rw [ite_eq_right hle]

lemma convFiber_zero_right (B R : ℕ → ℝ) (k u : ℕ) :
    convFiber B R k 0 u = fiberT B k u := by
  unfold convFiber
  rw [tsum_eq_single u]
  · rw [ite_eq_left (le_refl u), fiberT_zero]
    simp
  · intro s hs
    by_cases hle : s ≤ u
    · rw [ite_eq_left hle, fiberT_zero]
      have hne : u - s ≠ 0 := by omega
      rw [if_neg hne]
      simp
    · rw [ite_eq_right hle]

/-- Shifting the `B`-fiber by `b` (needs `1 ≤ k`: at `k = 0` the truncated
subtraction makes the shift false). -/
lemma convFiber_shift (B R : ℕ → ℝ) (hB0 : B 0 = 0)
    (k m u b : ℕ) (hk : 1 ≤ k) :
    (∑' s : ℕ, if s ≤ u then fiberT B k (s - b) * fiberT R m (u - s) else 0)
      = if b ≤ u then convFiber B R k m (u - b) else 0 := by
  by_cases hle : b ≤ u
  · rw [ite_eq_left hle]
    show (∑' s : ℕ, if s ≤ u then fiberT B k (s - b) * fiberT R m (u - s) else 0)
      = ∑' t : ℕ, if t ≤ u - b then fiberT B k t * fiberT R m (u - b - t) else 0
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun t : Function.support (fun t : ℕ =>
        if t ≤ u - b then fiberT B k t * fiberT R m (u - b - t) else 0) => (t : ℕ) + b)
      ?_ ?_ ?_
    · intro ⟨t1, _⟩ ⟨t2, _⟩ h
      dsimp only at h
      apply Subtype.ext
      show t1 = t2
      omega
    · intro s hs
      have hs' : (if s ≤ u then fiberT B k (s - b) * fiberT R m (u - s) else 0) ≠ 0 := hs
      by_cases hle2 : s ≤ u
      · rw [ite_eq_left hle2] at hs'
        have hBne : fiberT B k (s - b) ≠ 0 := by
          intro h0
          apply hs'
          rw [h0, zero_mul]
        have hRne : fiberT R m (u - s) ≠ 0 := by
          intro h0
          apply hs'
          rw [h0, mul_zero]
        have hbs : b ≤ s := by
          by_contra hcon
          push_neg at hcon
          have hsb : s - b = 0 := by omega
          apply hBne
          rw [hsb]
          exact fiberT_zero_sum B hB0 hk
        have hmem : (s - b) ∈ Function.support (fun t : ℕ =>
            if t ≤ u - b then fiberT B k t * fiberT R m (u - b - t) else 0) := by
          show (if s - b ≤ u - b then fiberT B k (s - b) * fiberT R m (u - b - (s - b)) else 0) ≠ 0
          rw [ite_eq_left (by omega : s - b ≤ u - b)]
          have heq : u - b - (s - b) = u - s := by omega
          rw [heq]
          exact mul_ne_zero hBne hRne
        exact ⟨⟨s - b, hmem⟩, by show s - b + b = s; exact Nat.sub_add_cancel hbs⟩
      · rw [ite_eq_right hle2] at hs'
        exact absurd rfl hs'
    · intro ⟨t, ht⟩
      have ht_le : t ≤ u - b := by
        by_contra hcon
        push_neg at hcon
        apply ht
        show (if t ≤ u - b then fiberT B k t * fiberT R m (u - b - t) else 0) = 0
        rw [ite_eq_right (by omega : ¬ t ≤ u - b)]
      show (if t + b ≤ u then fiberT B k (t + b - b) * fiberT R m (u - (t + b)) else 0)
        = (if t ≤ u - b then fiberT B k t * fiberT R m (u - b - t) else 0)
      rw [ite_eq_left (by omega : t + b ≤ u), ite_eq_left ht_le]
      have e1 : t + b - b = t := by omega
      have e2 : u - (t + b) = u - b - t := by omega
      rw [e1, e2]
  · rw [ite_eq_right hle]
    have hfun : (fun s : ℕ => if s ≤ u then fiberT B k (s - b) * fiberT R m (u - s) else 0)
        = fun _ => 0 := by
      funext s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs]
        have hsb : s - b = 0 := by omega
        rw [hsb, fiberT_zero_sum B hB0 hk, zero_mul]
      · rw [ite_eq_right hs]
    rw [hfun, tsum_zero]

/-- Fibers of a probability weight are summable in the total. -/
lemma summable_fiberT (f : ℕ → ℝ) (hfn : ∀ b, 0 ≤ f b) (hf : Summable f)
    (htsum : ∑' b, f b = 1) (m : ℕ) : Summable (fun s => fiberT f m s) := by
  by_contra hns
  have h0 := tsum_eq_zero_of_not_summable hns
  rw [fiberT_total f hfn hf htsum m] at h0
  exact one_ne_zero h0

/-- Shifting a fiber total by `b` (needs `1 ≤ k`: at `k = 0` the truncated
subtraction changes the sum). -/
lemma fiberT_shift_tsum (B : ℕ → ℝ) (hB0 : B 0 = 0) (k b : ℕ) (hk : 1 ≤ k) :
    ∑' s : ℕ, fiberT B k (s - b) = ∑' t : ℕ, fiberT B k t := by
  apply tsum_eq_tsum_of_ne_zero_bij
    (fun t : Function.support (fun t : ℕ => fiberT B k t) => (t : ℕ) + b)
  · intro ⟨t1, _⟩ ⟨t2, _⟩ h
    dsimp only at h
    apply Subtype.ext
    show t1 = t2
    omega
  · intro s hs
    by_cases hle : b ≤ s
    · have hmem : (s - b) ∈ Function.support (fun t : ℕ => fiberT B k t) := hs
      exact ⟨⟨s - b, hmem⟩, by show s - b + b = s; exact Nat.sub_add_cancel hle⟩
    · exfalso
      apply hs
      show fiberT B k (s - b) = 0
      have hsb : s - b = 0 := by omega
      rw [hsb]
      exact fiberT_zero_sum B hB0 hk
  · intro ⟨t, ht⟩
    show fiberT B k (t + b - b) = fiberT B k t
    rw [Nat.add_sub_cancel]

/-- A convolution fiber is at most 1. -/
lemma convFiber_le_one (B R : ℕ → ℝ) (hB : ∀ b, 0 ≤ B b) (hR : ∀ b, 0 ≤ R b)
    (hBs : Summable B) (hBsum : ∑' b, B b = 1)
    (hRs : Summable R) (hRsum : ∑' b, R b = 1) (k m u : ℕ) :
    convFiber B R k m u ≤ 1 := by
  have hsum_prod : Summable (fun s : ℕ => fiberT B k s * fiberT R m (u - s)) := by
    apply Summable.of_nonneg_of_le (f := fun s : ℕ => fiberT B k s)
    · intro s
      exact mul_nonneg (fiberT_nonneg B hB k s) (fiberT_nonneg R hR m (u - s))
    · intro s
      calc fiberT B k s * fiberT R m (u - s)
          ≤ fiberT B k s * 1 := by
            apply mul_le_mul_of_nonneg_left
              (fiberT_le_one R hR hRs hRsum m (u - s)) (fiberT_nonneg B hB k s)
        _ = fiberT B k s := mul_one _
    · exact summable_fiberT B hB hBs hBsum k
  have hif_summ : Summable (fun s : ℕ =>
      if s ≤ u then fiberT B k s * fiberT R m (u - s) else 0) := by
    apply Summable.of_nonneg_of_le (f := fun s : ℕ => fiberT B k s)
    · intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs]
        exact mul_nonneg (fiberT_nonneg B hB k s) (fiberT_nonneg R hR m (u - s))
      · rw [ite_eq_right hs]
    · intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs]
        calc fiberT B k s * fiberT R m (u - s)
            ≤ fiberT B k s * 1 := by
              apply mul_le_mul_of_nonneg_left
                (fiberT_le_one R hR hRs hRsum m (u - s)) (fiberT_nonneg B hB k s)
          _ = fiberT B k s := mul_one _
      · rw [ite_eq_right hs]
        exact fiberT_nonneg B hB k s
    · exact summable_fiberT B hB hBs hBsum k
  have hle : convFiber B R k m u ≤ 1 := by
    unfold convFiber
    calc (∑' s : ℕ, if s ≤ u then fiberT B k s * fiberT R m (u - s) else 0)
        ≤ ∑' s : ℕ, fiberT B k s * fiberT R m (u - s) := by
          apply Summable.tsum_le_tsum
          · intro s
            by_cases hs : s ≤ u
            · rw [ite_eq_left hs]
            · rw [ite_eq_right hs]
              exact mul_nonneg (fiberT_nonneg B hB k s) (fiberT_nonneg R hR m (u - s))
          · exact hif_summ
          · exact hsum_prod
      _ ≤ ∑' s : ℕ, fiberT B k s := by
          apply Summable.tsum_le_tsum
          · intro s
            calc fiberT B k s * fiberT R m (u - s)
                ≤ fiberT B k s * 1 := by
                  apply mul_le_mul_of_nonneg_left
                    (fiberT_le_one R hR hRs hRsum m (u - s)) (fiberT_nonneg B hB k s)
              _ = fiberT B k s := mul_one _
          · exact hsum_prod
          · exact summable_fiberT B hB hBs hBsum k
      _ = 1 := fiberT_total B hB hBs hBsum k
  exact hle

/-- Swap of a double tsum of nonnegative terms, via `ENNReal` (no product
summability hypothesis needed). -/
lemma tsum_swap_ENNReal (F : ℕ → ℕ → ℝ) (hF : ∀ s b, 0 ≤ F s b)
    (hrow : ∀ s, Summable (fun b => F s b))
    (hcol : ∀ b, Summable (fun s => F s b))
    (hrow_sum : Summable (fun s => ∑' b, F s b))
    (hcol_sum : Summable (fun b => ∑' s, F s b)) :
    (∑' s, ∑' b, F s b) = ∑' b, ∑' s, F s b := by
  have hENN : ∑' s, ENNReal.ofReal (∑' b, F s b)
      = ∑' b, ENNReal.ofReal (∑' s, F s b) := by
    have h1 : ∀ s, ENNReal.ofReal (∑' b, F s b) = ∑' b, ENNReal.ofReal (F s b) :=
      fun s => ENNReal.ofReal_tsum_of_nonneg (fun b => hF s b) (hrow s)
    have h2 : ∀ b, ENNReal.ofReal (∑' s, F s b) = ∑' s, ENNReal.ofReal (F s b) :=
      fun b => ENNReal.ofReal_tsum_of_nonneg (fun s => hF s b) (hcol b)
    rw [tsum_congr h1, tsum_congr h2, tsum_comm]
  have h3 := ENNReal.ofReal_tsum_of_nonneg (fun s => tsum_nonneg (fun b => hF s b)) hrow_sum
  have h4 := ENNReal.ofReal_tsum_of_nonneg (fun b => tsum_nonneg (fun s => hF s b)) hcol_sum
  rw [hENN] at h3
  have h5 : ENNReal.ofReal (∑' s, ∑' b, F s b)
      = ENNReal.ofReal (∑' b, ∑' s, F s b) := by
    rw [h3, h4]
  have hnn1 : 0 ≤ ∑' s, ∑' b, F s b := tsum_nonneg (fun s => tsum_nonneg (fun b => hF s b))
  have hnn2 : 0 ≤ ∑' b, ∑' s, F s b := tsum_nonneg (fun b => tsum_nonneg (fun s => hF s b))
  have hto := congrArg ENNReal.toReal h5
  rw [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hto
  exact hto

/-- Cons step for the convolution fiber in the `B` argument. -/
lemma convFiber_cons_B (B R : ℕ → ℝ)
    (hBs : Summable B) (hB : ∀ b, 0 ≤ B b) (hB0 : B 0 = 0) (hBsum : ∑' b, B b = 1)
    (hRs : Summable R) (hR : ∀ b, 0 ≤ R b) (hR0 : R 0 = 0) (hRsum : ∑' b, R b = 1)
    (k m u : ℕ) (hkm : 1 ≤ k + m) :
    convFiber B R (k + 1) m u = ∑' b : ℕ, B b * convFiber B R k m (u - b) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.zero_add]
    have hm : 1 ≤ m := by omega
    have hLHS : convFiber B R 1 m u
        = ∑' s : ℕ, if s ≤ u then B s * fiberT R m (u - s) else 0 := by
      unfold convFiber
      apply tsum_congr
      intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs, ite_eq_left hs, fiberT_one]
      · rw [ite_eq_right hs, ite_eq_right hs]
    rw [hLHS]
    apply tsum_congr
    intro b
    by_cases hb : b ≤ u
    · rw [ite_eq_left hb, convFiber_zero_left]
    · rw [ite_eq_right hb, convFiber_zero_left]
      have hub : u - b = 0 := by omega
      rw [hub, fiberT_zero_sum R hR0 hm, mul_zero]
  · have hk : 1 ≤ k := by omega
    have hexpand : convFiber B R (k + 1) m u
        = ∑' s : ℕ, if s ≤ u then (∑' b : ℕ, B b * fiberT B k (s - b)) * fiberT R m (u - s) else 0 := by
      unfold convFiber
      apply tsum_congr
      intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs, ite_eq_left hs, fiberT_cons_sub B hBs hB hB0 hk s]
      · rw [ite_eq_right hs, ite_eq_right hs]
    rw [hexpand]
    have hdist : ∀ s : ℕ, (if s ≤ u then (∑' b : ℕ, B b * fiberT B k (s - b)) * fiberT R m (u - s) else 0)
        = ∑' b : ℕ, (if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
      intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs, ← tsum_mul_right]
        apply tsum_congr
        intro b
        rw [ite_eq_left hs]
      · rw [ite_eq_right hs]
        have h0 : (fun b : ℕ => (if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0))
            = fun _ => 0 := by
          funext b
          rw [ite_eq_right hs]
        rw [h0, tsum_zero]
    rw [tsum_congr hdist]
    have hF : ∀ s b : ℕ, 0 ≤ (if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
      intro s b
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs]
        exact mul_nonneg (mul_nonneg (hB b) (fiberT_nonneg B hB k (s - b)))
          (fiberT_nonneg R hR m (u - s))
      · rw [ite_eq_right hs]
    have hrow : ∀ s : ℕ, Summable (fun b : ℕ =>
        if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
      intro s
      apply Summable.of_nonneg_of_le (f := fun b : ℕ => B b)
      · intro b
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          exact mul_nonneg (mul_nonneg (hB b) (fiberT_nonneg B hB k (s - b)))
            (fiberT_nonneg R hR m (u - s))
        · rw [ite_eq_right hs]
      · intro b
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          calc B b * fiberT B k (s - b) * fiberT R m (u - s)
              ≤ B b * 1 * 1 := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (fiberT_le_one B hB hBs hBsum k (s - b)) (hB b)
                · exact fiberT_le_one R hR hRs hRsum m (u - s)
                · exact fiberT_nonneg R hR m (u - s)
                · exact mul_nonneg (hB b) zero_le_one
            _ = B b := by simp
        · rw [ite_eq_right hs]
          exact hB b
      · exact hBs
    have hcol : ∀ b : ℕ, Summable (fun s : ℕ =>
        if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
      intro b
      apply Summable.of_nonneg_of_le (f := fun s : ℕ => fiberT B k (s - b))
      · intro s
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          exact mul_nonneg (mul_nonneg (hB b) (fiberT_nonneg B hB k (s - b)))
            (fiberT_nonneg R hR m (u - s))
        · rw [ite_eq_right hs]
      · intro s
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          calc B b * fiberT B k (s - b) * fiberT R m (u - s)
              ≤ 1 * fiberT B k (s - b) * 1 := by
                apply mul_le_mul
                · have hBb : B b ≤ 1 := by
                    have h1 := fiberT_le_one B hB hBs hBsum 1 b
                    rwa [fiberT_one] at h1
                  exact mul_le_mul_of_nonneg_right hBb (fiberT_nonneg B hB k (s - b))
                · exact fiberT_le_one R hR hRs hRsum m (u - s)
                · exact fiberT_nonneg R hR m (u - s)
                · exact mul_nonneg zero_le_one (fiberT_nonneg B hB k (s - b))
            _ = fiberT B k (s - b) := by simp
        · rw [ite_eq_right hs]
          exact fiberT_nonneg B hB k (s - b)
      · have htot : (∑' s : ℕ, fiberT B k (s - b)) = 1 := by
          rw [fiberT_shift_tsum B hB0 k b hk]
          exact fiberT_total B hB hBs hBsum k
        by_contra hns
        have h0 := tsum_eq_zero_of_not_summable hns
        rw [htot] at h0
        exact one_ne_zero h0
    have hrow_sum : Summable (fun s : ℕ => ∑' b : ℕ,
        if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
      have hrowval : ∀ s : ℕ, (∑' b : ℕ,
          if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0)
          = if s ≤ u then fiberT B (k + 1) s * fiberT R m (u - s) else 0 := by
        intro s
        by_cases hs : s ≤ u
        · have hbody : (∑' b : ℕ, if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0)
              = ∑' b : ℕ, B b * fiberT B k (s - b) * fiberT R m (u - s) := by
            apply tsum_congr
            intro b
            rw [ite_eq_left hs]
          rw [hbody, ite_eq_left hs]
          have h := fiberT_cons_sub B hBs hB hB0 hk s
          rw [h, ← tsum_mul_right]
        · have hbody0 : (∑' b : ℕ, if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) = 0 := by
            have h0 : (fun b : ℕ => (if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0))
                = fun _ => 0 := by
              funext b
              rw [ite_eq_right hs]
            rw [h0, tsum_zero]
          rw [ite_eq_right hs, hbody0]
      apply Summable.of_nonneg_of_le (f := fun s : ℕ => fiberT B (k + 1) s)
      · intro s
        rw [hrowval s]
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          exact mul_nonneg (fiberT_nonneg B hB (k + 1) s) (fiberT_nonneg R hR m (u - s))
        · rw [ite_eq_right hs]
      · intro s
        rw [hrowval s]
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          calc fiberT B (k + 1) s * fiberT R m (u - s)
              ≤ fiberT B (k + 1) s * 1 := by
                apply mul_le_mul_of_nonneg_left
                  (fiberT_le_one R hR hRs hRsum m (u - s)) (fiberT_nonneg B hB (k + 1) s)
            _ = fiberT B (k + 1) s := mul_one _
        · rw [ite_eq_right hs]
          exact fiberT_nonneg B hB (k + 1) s
      · exact summable_fiberT B hB hBs hBsum (k + 1)
    have hcolval : ∀ b : ℕ, (∑' s : ℕ,
        if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0)
        = B b * (if b ≤ u then convFiber B R k m (u - b) else 0) := by
      intro b
      have hfac : (∑' s : ℕ,
          if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0)
          = B b * (∑' s : ℕ,
            if s ≤ u then fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro s
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs, ite_eq_left hs]
          ring
        · rw [ite_eq_right hs, ite_eq_right hs]
          simp
      rw [hfac, convFiber_shift B R hB0 k m u b hk]
    have hcol_sum : Summable (fun b : ℕ => ∑' s : ℕ,
        if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0) := by
      apply Summable.of_nonneg_of_le (f := fun b : ℕ => B b)
      · intro b
        rw [hcolval b]
        by_cases hb : b ≤ u
        · rw [ite_eq_left hb]
          exact mul_nonneg (hB b) (convFiber_nonneg B R hB hR k m (u - b))
        · rw [ite_eq_right hb, mul_zero]
      · intro b
        rw [hcolval b]
        by_cases hb : b ≤ u
        · rw [ite_eq_left hb]
          calc B b * convFiber B R k m (u - b)
              ≤ B b * 1 := by
                apply mul_le_mul_of_nonneg_left
                  (convFiber_le_one B R hB hR hBs hBsum hRs hRsum k m (u - b)) (hB b)
            _ = B b := mul_one _
        · rw [ite_eq_right hb, mul_zero]
          exact hB b
      · exact hBs
    have hswap := tsum_swap_ENNReal
      (fun s b : ℕ => if s ≤ u then B b * fiberT B k (s - b) * fiberT R m (u - s) else 0)
      hF hrow hcol hrow_sum hcol_sum
    rw [hswap]
    apply tsum_congr
    intro b
    rw [hcolval b]
    by_cases hb : b ≤ u
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb]
      have hub : u - b = 0 := by omega
      rw [hub, convFiber_zero B R hB0 hR0 k m hkm, mul_zero]

/-- Shifting the `R`-fiber by `b` (needs `1 ≤ m`: at `m = 0` the truncated
subtraction makes the shift false). -/
lemma convFiber_shift_R (B R : ℕ → ℝ) (hR0 : R 0 = 0)
    (k m u b : ℕ) (hm : 1 ≤ m) :
    (∑' s : ℕ, if s ≤ u then fiberT B k s * fiberT R m (u - s - b) else 0)
      = if b ≤ u then convFiber B R k m (u - b) else 0 := by
  by_cases hle : b ≤ u
  · rw [ite_eq_left hle]
    show (∑' s : ℕ, if s ≤ u then fiberT B k s * fiberT R m (u - s - b) else 0)
      = ∑' s : ℕ, if s ≤ u - b then fiberT B k s * fiberT R m (u - b - s) else 0
    apply tsum_congr
    intro s
    by_cases hs : s ≤ u
    · rw [ite_eq_left hs]
      by_cases hs2 : s ≤ u - b
      · rw [ite_eq_left hs2]
        have e : u - s - b = u - b - s := by omega
        rw [e]
      · have e : u - s - b = 0 := by omega
        rw [ite_eq_right hs2, e, fiberT_zero_sum R hR0 hm, mul_zero]
    · rw [ite_eq_right hs]
      have hs2 : ¬ s ≤ u - b := by omega
      rw [ite_eq_right hs2]
  · rw [ite_eq_right hle]
    have h0 : (fun s : ℕ => if s ≤ u then fiberT B k s * fiberT R m (u - s - b) else 0)
        = fun _ => 0 := by
      funext s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs]
        have e : u - s - b = 0 := by omega
        rw [e, fiberT_zero_sum R hR0 hm, mul_zero]
      · rw [ite_eq_right hs]
    rw [h0, tsum_zero]

/-- Cons step for the convolution fiber in the `R` argument. -/
lemma convFiber_cons_R (B R : ℕ → ℝ)
    (hBs : Summable B) (hB : ∀ b, 0 ≤ B b) (hB0 : B 0 = 0) (hBsum : ∑' b, B b = 1)
    (hRs : Summable R) (hR : ∀ b, 0 ≤ R b) (hR0 : R 0 = 0) (hRsum : ∑' b, R b = 1)
    (k m u : ℕ) (hkm : 1 ≤ k + m) :
    convFiber B R k (m + 1) u = ∑' b : ℕ, R b * convFiber B R k m (u - b) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.zero_add]
    have hk : 1 ≤ k := by omega
    have hLHS : convFiber B R k 1 u
        = ∑' s : ℕ, if s ≤ u then fiberT B k s * R (u - s) else 0 := by
      unfold convFiber
      apply tsum_congr
      intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs, ite_eq_left hs, fiberT_one]
      · rw [ite_eq_right hs, ite_eq_right hs]
    rw [hLHS]
    have hRHS : (∑' b : ℕ, R b * convFiber B R k 0 (u - b))
        = ∑' b : ℕ, R b * fiberT B k (u - b) := by
      apply tsum_congr
      intro b
      rw [convFiber_zero_right]
    rw [hRHS]
    have hfin1 : (∑' s : ℕ, if s ≤ u then fiberT B k s * R (u - s) else 0)
        = ∑ s ∈ Finset.range (u + 1), fiberT B k s * R (u - s) := by
      rw [tsum_eq_sum (s := Finset.range (u + 1))
        (f := fun s : ℕ => if s ≤ u then fiberT B k s * R (u - s) else 0)]
      · apply Finset.sum_congr rfl
        intro s hs
        simp only [Finset.mem_range] at hs
        rw [ite_eq_left (by omega : s ≤ u)]
      · intro b hb
        simp only [Finset.mem_range] at hb
        rw [ite_eq_right (by omega : ¬ b ≤ u)]
    have hfin2 : (∑' b : ℕ, R b * fiberT B k (u - b))
        = ∑ b ∈ Finset.range (u + 1), R b * fiberT B k (u - b) := by
      apply tsum_eq_sum
      intro b hb
      simp only [Finset.mem_range] at hb
      have hub : u - b = 0 := by omega
      rw [hub, fiberT_zero_sum B hB0 hk, mul_zero]
    rw [hfin1, hfin2]
    have hreflect := Finset.sum_range_reflect (fun j => R j * fiberT B k (u - j)) (u + 1)
    rw [← hreflect]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjle : j ≤ u := by omega
    have e1 : u + 1 - 1 - j = u - j := by omega
    have e2 : u - (u - j) = j := by omega
    rw [e1, e2]
    exact mul_comm _ _
  · have hm : 1 ≤ m := by omega
    have hexpand : convFiber B R k (m + 1) u
        = ∑' s : ℕ, if s ≤ u then fiberT B k s * (∑' b : ℕ, R b * fiberT R m (u - s - b)) else 0 := by
      unfold convFiber
      apply tsum_congr
      intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs, ite_eq_left hs, fiberT_cons_sub R hRs hR hR0 hm (u - s)]
      · rw [ite_eq_right hs, ite_eq_right hs]
    rw [hexpand]
    have hdist : ∀ s : ℕ, (if s ≤ u then fiberT B k s * (∑' b : ℕ, R b * fiberT R m (u - s - b)) else 0)
        = ∑' b : ℕ, (if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) := by
      intro s
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs, ← tsum_mul_left]
        apply tsum_congr
        intro b
        rw [ite_eq_left hs]
      · rw [ite_eq_right hs]
        have h0 : (fun b : ℕ => (if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0))
            = fun _ => 0 := by
          funext b
          rw [ite_eq_right hs]
        rw [h0, tsum_zero]
    rw [tsum_congr hdist]
    have hF : ∀ s b : ℕ, 0 ≤ (if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) := by
      intro s b
      by_cases hs : s ≤ u
      · rw [ite_eq_left hs]
        exact mul_nonneg (fiberT_nonneg B hB k s)
          (mul_nonneg (hR b) (fiberT_nonneg R hR m (u - s - b)))
      · rw [ite_eq_right hs]
    have hrow : ∀ s : ℕ, Summable (fun b : ℕ =>
        if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) := by
      intro s
      apply Summable.of_nonneg_of_le (f := fun b : ℕ => R b)
      · intro b
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          exact mul_nonneg (fiberT_nonneg B hB k s)
            (mul_nonneg (hR b) (fiberT_nonneg R hR m (u - s - b)))
        · rw [ite_eq_right hs]
      · intro b
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          calc fiberT B k s * (R b * fiberT R m (u - s - b))
              ≤ 1 * (R b * 1) := by
                apply mul_le_mul
                · exact fiberT_le_one B hB hBs hBsum k s
                · apply mul_le_mul_of_nonneg_left _ (hR b)
                  exact fiberT_le_one R hR hRs hRsum m (u - s - b)
                · exact mul_nonneg (hR b) (fiberT_nonneg R hR m (u - s - b))
                · exact zero_le_one
            _ = R b := by simp
        · rw [ite_eq_right hs]
          exact hR b
      · exact hRs
    have hcol : ∀ b : ℕ, Summable (fun s : ℕ =>
        if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) := by
      intro b
      apply Summable.of_nonneg_of_le (f := fun s : ℕ => fiberT B k s)
      · intro s
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          exact mul_nonneg (fiberT_nonneg B hB k s)
            (mul_nonneg (hR b) (fiberT_nonneg R hR m (u - s - b)))
        · rw [ite_eq_right hs]
      · intro s
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          calc fiberT B k s * (R b * fiberT R m (u - s - b))
              ≤ fiberT B k s * (1 * 1) := by
                apply mul_le_mul_of_nonneg_left _ (fiberT_nonneg B hB k s)
                apply mul_le_mul
                · have hRb : R b ≤ 1 := by
                    have h1 := fiberT_le_one R hR hRs hRsum 1 b
                    rwa [fiberT_one] at h1
                  exact hRb
                · exact fiberT_le_one R hR hRs hRsum m (u - s - b)
                · exact fiberT_nonneg R hR m (u - s - b)
                · exact zero_le_one
            _ = fiberT B k s := by simp
        · rw [ite_eq_right hs]
          exact fiberT_nonneg B hB k s
      · exact summable_fiberT B hB hBs hBsum k
    have hrow_sum : Summable (fun s : ℕ => ∑' b : ℕ,
        if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) := by
      have hrowval : ∀ s : ℕ, (∑' b : ℕ,
          if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0)
          = if s ≤ u then fiberT B k s * fiberT R (m + 1) (u - s) else 0 := by
        intro s
        by_cases hs : s ≤ u
        · have hbody : (∑' b : ℕ, if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0)
              = ∑' b : ℕ, fiberT B k s * (R b * fiberT R m (u - s - b)) := by
            apply tsum_congr
            intro b
            rw [ite_eq_left hs]
          rw [hbody, ite_eq_left hs]
          have h := fiberT_cons_sub R hRs hR hR0 hm (u - s)
          rw [h, ← tsum_mul_left]
        · have hbody0 : (∑' b : ℕ, if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) = 0 := by
            have h0 : (fun b : ℕ => (if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0))
                = fun _ => 0 := by
              funext b
              rw [ite_eq_right hs]
            rw [h0, tsum_zero]
          rw [ite_eq_right hs, hbody0]
      apply Summable.of_nonneg_of_le (f := fun s : ℕ => fiberT B k s)
      · intro s
        rw [hrowval s]
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          exact mul_nonneg (fiberT_nonneg B hB k s) (fiberT_nonneg R hR (m + 1) (u - s))
        · rw [ite_eq_right hs]
      · intro s
        rw [hrowval s]
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs]
          calc fiberT B k s * fiberT R (m + 1) (u - s)
              ≤ fiberT B k s * 1 := by
                apply mul_le_mul_of_nonneg_left
                  (fiberT_le_one R hR hRs hRsum (m + 1) (u - s)) (fiberT_nonneg B hB k s)
            _ = fiberT B k s := mul_one _
        · rw [ite_eq_right hs]
          exact fiberT_nonneg B hB k s
      · exact summable_fiberT B hB hBs hBsum k
    have hcolval : ∀ b : ℕ, (∑' s : ℕ,
        if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0)
        = R b * (if b ≤ u then convFiber B R k m (u - b) else 0) := by
      intro b
      have hfac : (∑' s : ℕ,
          if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0)
          = R b * (∑' s : ℕ,
            if s ≤ u then fiberT B k s * fiberT R m (u - s - b) else 0) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro s
        by_cases hs : s ≤ u
        · rw [ite_eq_left hs, ite_eq_left hs]
          ring
        · rw [ite_eq_right hs, ite_eq_right hs]
          simp
      rw [hfac, convFiber_shift_R B R hR0 k m u b hm]
    have hcol_sum : Summable (fun b : ℕ => ∑' s : ℕ,
        if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0) := by
      apply Summable.of_nonneg_of_le (f := fun b : ℕ => R b)
      · intro b
        rw [hcolval b]
        by_cases hb : b ≤ u
        · rw [ite_eq_left hb]
          exact mul_nonneg (hR b) (convFiber_nonneg B R hB hR k m (u - b))
        · rw [ite_eq_right hb, mul_zero]
      · intro b
        rw [hcolval b]
        by_cases hb : b ≤ u
        · rw [ite_eq_left hb]
          calc R b * convFiber B R k m (u - b)
              ≤ R b * 1 := by
                apply mul_le_mul_of_nonneg_left
                  (convFiber_le_one B R hB hR hBs hBsum hRs hRsum k m (u - b)) (hR b)
            _ = R b := mul_one _
        · rw [ite_eq_right hb, mul_zero]
          exact hR b
      · exact hRs
    have hswap := tsum_swap_ENNReal
      (fun s b : ℕ => if s ≤ u then fiberT B k s * (R b * fiberT R m (u - s - b)) else 0)
      hF hrow hcol hrow_sum hcol_sum
    rw [hswap]
    apply tsum_congr
    intro b
    rw [hcolval b]
    by_cases hb : b ≤ u
    · rw [ite_eq_left hb]
    · rw [ite_eq_right hb]
      have hub : u - b = 0 := by omega
      rw [hub, convFiber_zero B R hB0 hR0 k m hkm, mul_zero]

/-- A finite sum of summable functions is summable. -/
lemma summable_sum_finset (G : ℕ → ℕ → ℝ) (hsumm : ∀ k, Summable (fun b => G k b))
    (s : Finset ℕ) : Summable (fun b => ∑ k ∈ s, G k b) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hsumm a).add ih

/-- Swap a tsum with a finite sum. -/
lemma tsum_sum_swap (G : ℕ → ℕ → ℝ) (hsumm : ∀ k, Summable (fun b => G k b))
    (s : Finset ℕ) :
    (∑' b : ℕ, ∑ k ∈ s, G k b) = ∑ k ∈ s, ∑' b : ℕ, G k b := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih, ← Summable.tsum_add (hsumm a) (summable_sum_finset G hsumm s)]

/-- Pascal assembly for the mixture identity: the two halves of the
`n → n+1` step combine into the `n+1` binomial sum. -/
lemma pascal_conv_sum (n : ℕ) (p : ℝ) (CF : ℕ → ℕ → ℝ) :
    p * (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * CF (k + 1) (n - k))
    + (1 - p) * (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * CF k (n + 1 - k))
    = ∑ j ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) * CF j (n + 1 - j) := by
  set A : ℕ → ℝ := fun k => (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * CF (k + 1) (n - k) with hA
  set D : ℕ → ℝ := fun i => (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i) * CF i (n + 1 - i) with hD
  have htarget : (∑ j ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) * CF j (n + 1 - j))
      = (1 - p) ^ (n + 1) * CF 0 (n + 1)
        + ∑ j ∈ Finset.range (n + 1),
          ((Nat.choose n j : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * CF (j + 1) (n - j)
           + (Nat.choose n (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * CF (j + 1) (n - j)) := by
    rw [Finset.sum_range_succ']
    have h0 : (Nat.choose (n + 1) 0 : ℝ) * p ^ 0 * (1 - p) ^ (n + 1 - 0) * CF 0 (n + 1 - 0)
        = (1 - p) ^ (n + 1) * CF 0 (n + 1) := by simp
    rw [h0, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hPascal : (Nat.choose (n + 1) (j + 1) : ℝ)
        = (Nat.choose n j : ℝ) + (Nat.choose n (j + 1) : ℝ) := by
      have h := Nat.choose_succ_succ n j
      exact_mod_cast h
    have e1 : n + 1 - (j + 1) = n - j := by omega
    rw [e1, hPascal]
    ring
  rw [htarget, Finset.sum_add_distrib]
  have hpiece1 : (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * CF (j + 1) (n - j))
      = p * ∑ k ∈ Finset.range (n + 1), A k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hA]
    rw [pow_succ]
    ring
  have hpiece2 : (∑ j ∈ Finset.range (n + 1), (Nat.choose n (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * CF (j + 1) (n - j))
      = (1 - p) * (∑ i ∈ Finset.range (n + 1), D i) - (1 - p) ^ (n + 1) * CF 0 (n + 1) := by
    have hB : ∀ j ∈ Finset.range (n + 1),
        (Nat.choose n (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) * CF (j + 1) (n - j)
        = (1 - p) * D (j + 1) := by
      intro j hj
      simp only [hD]
      by_cases hjn : j = n
      · rw [hjn]
        have hC : Nat.choose n (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hC]
        simp
      · have hjn2 : j ≤ n := by
          have hmem := Finset.mem_range.mp hj
          omega
        have e1 : n - j = (n - (j + 1)) + 1 := by omega
        have e2 : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
        rw [e1, e2, pow_succ]
        ring
    have hD0 : D 0 = (1 - p) ^ n * CF 0 (n + 1) := by
      simp only [hD]
      simp
    have hDn1 : D (n + 1) = 0 := by
      simp only [hD]
      have hC : Nat.choose n (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hC]
      simp
    have hsum : (∑ j ∈ Finset.range (n + 1), D (j + 1)) = (∑ i ∈ Finset.range (n + 1), D i) - D 0 := by
      have h1 := Finset.sum_range_succ' D (n + 1)
      have h2 := Finset.sum_range_succ D (n + 1)
      rw [hDn1] at h2
      linarith [h1, h2]
    rw [Finset.sum_congr rfl hB, ← Finset.mul_sum, hsum, hD0]
    ring
  rw [hpiece1, hpiece2]
  ring

/-- Fiber of a mixture: expanding each coordinate's B/R choice gives the
binomial-weighted convolution of the B-fibers and R-fibers. -/
lemma fiberT_mixture (B R : ℕ → ℝ)
    (hBs : Summable B) (hB : ∀ b, 0 ≤ B b) (hB0 : B 0 = 0) (hBsum : ∑' b, B b = 1)
    (hRs : Summable R) (hR : ∀ b, 0 ≤ R b) (hR0 : R 0 = 0) (hRsum : ∑' b, R b = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT (fun b => p * B b + (1 - p) * R b) n u
        = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) u := by
  have hf0 : (fun b => p * B b + (1 - p) * R b) 0 = 0 := by simp [hB0, hR0]
  have hfn : ∀ b, 0 ≤ (fun b => p * B b + (1 - p) * R b) b := by
    intro b
    exact add_nonneg (mul_nonneg hp0 (hB b)) (mul_nonneg (by linarith) (hR b))
  have hfs : Summable (fun b => p * B b + (1 - p) * R b) :=
    (hBs.mul_left p).add (hRs.mul_left (1 - p))
  have hfsum : (∑' b : ℕ, (p * B b + (1 - p) * R b)) = 1 := by
    have h1 : (∑' b : ℕ, p * B b) = p := by rw [tsum_mul_left, hBsum, mul_one]
    have h2 : (∑' b : ℕ, (1 - p) * R b) = 1 - p := by rw [tsum_mul_left, hRsum, mul_one]
    rw [Summable.tsum_add (hBs.mul_left p) (hRs.mul_left (1 - p)), h1, h2]
    ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u
    rw [fiberT_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, one_mul, mul_one]
    rw [convFiber_zero_left, convFiber_zero_right, fiberT_one, fiberT_one]
    show p * B u + (1 - p) * R u = (1 - p) * R u + p * B u
    ring
  | succ n hn ih =>
    intro u
    rw [fiberT_cons_sub (fun b => p * B b + (1 - p) * R b) hfs hfn hf0 hn u]
    show (∑' b : ℕ, (p * B b + (1 - p) * R b) * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)) = _
    have hsB : Summable (fun b : ℕ => B b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := fun b : ℕ => B b)
      · intro b
        exact mul_nonneg (hB b) (fiberT_nonneg _ hfn n (u - b))
      · intro b
        calc B b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)
            ≤ B b * 1 := mul_le_mul_of_nonneg_left
              (fiberT_le_one _ hfn hfs hfsum n (u - b)) (hB b)
          _ = B b := mul_one _
      · exact hBs
    have hsR : Summable (fun b : ℕ => R b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := fun b : ℕ => R b)
      · intro b
        exact mul_nonneg (hR b) (fiberT_nonneg _ hfn n (u - b))
      · intro b
        calc R b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)
            ≤ R b * 1 := mul_le_mul_of_nonneg_left
              (fiberT_le_one _ hfn hfs hfsum n (u - b)) (hR b)
          _ = R b := mul_one _
      · exact hRs
    have hsplit : (∑' b : ℕ, (p * B b + (1 - p) * R b) * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b))
        = p * (∑' b : ℕ, B b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b))
          + (1 - p) * (∑' b : ℕ, R b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hsB.mul_left p) (hsR.mul_left (1 - p))]
      apply tsum_congr
      intro b
      ring
    rw [hsplit]
    have hswapB : (∑' b : ℕ, B b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b))
        = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
          * (∑' b : ℕ, B b * convFiber B R k (n - k) (u - b)) := by
      have hwk : ∀ k : ℕ, 0 ≤ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
        intro k
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
      have hsummB : ∀ k : ℕ, Summable (fun b : ℕ => B b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) (u - b))) := by
        intro k
        apply Summable.of_nonneg_of_le (f := fun b : ℕ => B b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)))
        · intro b
          exact mul_nonneg (hB b) (mul_nonneg (hwk k) (convFiber_nonneg B R (hB) (hR) k (n - k) (u - b)))
        · intro b
          apply mul_le_mul_of_nonneg_left _ (hB b)
          calc (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) (u - b)
              ≤ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * 1 :=
                mul_le_mul_of_nonneg_left
                  (convFiber_le_one B R hB hR hBs hBsum hRs hRsum k (n - k) (u - b)) (hwk k)
            _ = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := mul_one _
        · have h1 : Summable (fun b : ℕ => ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * B b) :=
            hBs.mul_left _
          exact h1.congr (fun b => by ring)
      have hper : ∀ b : ℕ, B b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)
          = ∑ k ∈ Finset.range (n + 1), B b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
            * convFiber B R k (n - k) (u - b)) := by
        intro b
        rw [ih (u - b), Finset.mul_sum]
      rw [tsum_congr hper, tsum_sum_swap _ hsummB]
      apply Finset.sum_congr rfl
      intro k hk
      calc (∑' b : ℕ, B b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) (u - b)))
          = (∑' b : ℕ, B b * convFiber B R k (n - k) (u - b)) * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
            rw [← tsum_mul_right]
            apply tsum_congr
            intro b
            ring
        _ = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (∑' b : ℕ, B b * convFiber B R k (n - k) (u - b)) := by
            ring
    have hswapR : (∑' b : ℕ, R b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b))
        = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
          * (∑' b : ℕ, R b * convFiber B R k (n - k) (u - b)) := by
      have hwk : ∀ k : ℕ, 0 ≤ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
        intro k
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
      have hsummR : ∀ k : ℕ, Summable (fun b : ℕ => R b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) (u - b))) := by
        intro k
        apply Summable.of_nonneg_of_le (f := fun b : ℕ => R b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)))
        · intro b
          exact mul_nonneg (hR b) (mul_nonneg (hwk k) (convFiber_nonneg B R (hB) (hR) k (n - k) (u - b)))
        · intro b
          apply mul_le_mul_of_nonneg_left _ (hR b)
          calc (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) (u - b)
              ≤ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * 1 :=
                mul_le_mul_of_nonneg_left
                  (convFiber_le_one B R hB hR hBs hBsum hRs hRsum k (n - k) (u - b)) (hwk k)
            _ = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := mul_one _
        · have h1 : Summable (fun b : ℕ => ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) * R b) :=
            hRs.mul_left _
          exact h1.congr (fun b => by ring)
      have hper : ∀ b : ℕ, R b * fiberT (fun b => p * B b + (1 - p) * R b) n (u - b)
          = ∑ k ∈ Finset.range (n + 1), R b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
            * convFiber B R k (n - k) (u - b)) := by
        intro b
        rw [ih (u - b), Finset.mul_sum]
      rw [tsum_congr hper, tsum_sum_swap _ hsummR]
      apply Finset.sum_congr rfl
      intro k hk
      calc (∑' b : ℕ, R b * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n - k) (u - b)))
          = (∑' b : ℕ, R b * convFiber B R k (n - k) (u - b)) * ((Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
            rw [← tsum_mul_right]
            apply tsum_congr
            intro b
            ring
        _ = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (∑' b : ℕ, R b * convFiber B R k (n - k) (u - b)) := by
            ring
    rw [hswapB, hswapR]
    have hC1 : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (∑' b : ℕ, B b * convFiber B R k (n - k) (u - b))
        = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R (k + 1) (n - k) u := by
      intro k hk
      have hkm : 1 ≤ k + (n - k) := by
        have hmem := Finset.mem_range.mp hk
        omega
      rw [convFiber_cons_B B R hBs hB hB0 hBsum hRs hR hR0 hRsum k (n - k) u hkm]
    have hC2 : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (∑' b : ℕ, R b * convFiber B R k (n - k) (u - b))
        = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * convFiber B R k (n + 1 - k) u := by
      intro k hk
      have hmem := Finset.mem_range.mp hk
      have hkm : 1 ≤ k + (n - k) := by omega
      have e : n + 1 - k = n - k + 1 := by omega
      rw [e, convFiber_cons_R B R hBs hB hB0 hBsum hRs hR hR0 hRsum k (n - k) u hkm]
    rw [Finset.sum_congr rfl hC1, Finset.sum_congr rfl hC2]
    exact pascal_conv_sum n p (fun j m => convFiber B R j m u)

/-- Convolution bound: if every B-fiber is at most `C`, the convolution with
a PMF `R` is at most `C` too (the R-fibers total 1). -/
lemma convFiber_le (B R : ℕ → ℝ)
    (hB : ∀ b, 0 ≤ B b) (hR : ∀ b, 0 ≤ R b)
    (hBs : Summable B) (hBsum : ∑' b, B b = 1)
    (hRs : Summable R) (hRsum : ∑' b, R b = 1)
    (C : ℝ) (hC : 0 ≤ C) (k m u : ℕ)
    (hBk : ∀ s, fiberT B k s ≤ C) :
    convFiber B R k m u ≤ C := by
  have hfin : convFiber B R k m u
      = ∑ s ∈ Finset.range (u + 1), fiberT B k s * fiberT R m (u - s) := by
    unfold convFiber
    rw [tsum_eq_sum (s := Finset.range (u + 1))]
    · apply Finset.sum_congr rfl
      intro s hs
      have hsle : s ≤ u := by
        have hmem := Finset.mem_range.mp hs
        omega
      rw [if_pos hsle]
    · intro s hs
      rw [if_neg (fun h => hs (Finset.mem_range.mpr (by omega)))]
  rw [hfin]
  calc (∑ s ∈ Finset.range (u + 1), fiberT B k s * fiberT R m (u - s))
      ≤ ∑ s ∈ Finset.range (u + 1), C * fiberT R m (u - s) := by
        apply Finset.sum_le_sum
        intro s hs
        exact mul_le_mul_of_nonneg_right (hBk s) (fiberT_nonneg R hR m (u - s))
    _ = C * ∑ s ∈ Finset.range (u + 1), fiberT R m (u - s) := by
        rw [Finset.mul_sum]
    _ ≤ C * 1 := by
        apply mul_le_mul_of_nonneg_left _ hC
        calc (∑ s ∈ Finset.range (u + 1), fiberT R m (u - s))
            = ∑ s ∈ Finset.range (u + 1), fiberT R m (u + 1 - 1 - s) := by
              apply Finset.sum_congr rfl
              intro s hs
              have e : u - s = u + 1 - 1 - s := by omega
              rw [e]
          _ = ∑ s ∈ Finset.range (u + 1), fiberT R m s := Finset.sum_range_reflect _ _
          _ ≤ ∑' s, fiberT R m s :=
              (summable_fiberT R hR hRs hRsum m).sum_le_tsum _ (fun s _ => fiberT_nonneg R hR m s)
          _ = 1 := fiberT_total R hR hRs hRsum m
    _ = C := mul_one _

/-- `log 2 ≥ 1/2`, from `log x ≤ x - 1` at `x = 1/2`. -/
lemma log_two_ge_half : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one] at h
  linarith

lemma exp_half_le_two : Real.exp (1/2 : ℝ) ≤ 2 := by
  have h : Real.exp (1/2 : ℝ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr log_two_ge_half
  rwa [Real.exp_log (show (0:ℝ) < 2 by norm_num)] at h

lemma exp_neg_half_ge_half : (1/2 : ℝ) ≤ Real.exp (-(1/2) : ℝ) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos (1/2 : ℝ)) exp_half_le_two

lemma exp_two_theta_bounds (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (1/2 : ℝ) ≤ Real.exp (2 * θ) ∧ Real.exp (2 * θ) ≤ 2 := by
  have h1 : Real.exp (-(1/2) : ℝ) ≤ Real.exp (2 * θ) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (2 * θ) ≤ Real.exp (1/2 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨le_trans exp_neg_half_ge_half h1, le_trans h2 exp_half_le_two⟩

lemma tauB_tilt_two (θ : ℝ) : tauB_tilt θ 2 = (1/2) * Real.exp (2 * θ) / tauB_mgf θ := by
  have h : θ * ((2 : ℕ) : ℝ) = 2 * θ := by push_cast; ring
  unfold tauB_tilt
  rw [tauB_two, h]

lemma tauB_tilt_four (θ : ℝ) : tauB_tilt θ 4 = (1/8) * Real.exp (4 * θ) / tauB_mgf θ := by
  have h : θ * ((4 : ℕ) : ℝ) = 4 * θ := by push_cast; ring
  unfold tauB_tilt
  rw [tauB_four, h]

/-- The Bernoulli parameter of the tilted `{2,4}` component. -/
noncomputable def aθ (θ : ℝ) : ℝ := tauB_tilt θ 2 / (tauB_tilt θ 2 + tauB_tilt θ 4)

/-- The mass of the tilted `{2,4}` component. -/
noncomputable def pθ (θ : ℝ) : ℝ := tauB_tilt θ 2 + tauB_tilt θ 4

lemma aθ_form (θ : ℝ) (hθ : θ < Real.log 2) :
    aθ θ = 1 / (1 + (1/4) * Real.exp (2 * θ)) := by
  have hM : tauB_mgf θ ≠ 0 := ne_of_gt (tauB_mgf_pos θ hθ)
  have hD : (1:ℝ) + (1/4) * Real.exp (2 * θ) ≠ 0 := ne_of_gt (by positivity)
  have h44 : Real.exp (4 * θ) = (Real.exp (2 * θ)) ^ 2 := by
    rw [show (4:ℝ) * θ = (2:ℕ) * (2 * θ) by push_cast; ring, Real.exp_nat_mul]
  unfold aθ
  rw [tauB_tilt_two, tauB_tilt_four, h44]
  field_simp
  ring

lemma aθ_bounds (θ : ℝ) (hθ : θ < Real.log 2) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (2/3 : ℝ) ≤ aθ θ ∧ aθ θ ≤ 8/9 := by
  rw [aθ_form θ hθ]
  obtain ⟨hlo, hhi⟩ := exp_two_theta_bounds θ hθ1 hθ2
  have hd : (0:ℝ) < 1 + (1/4) * Real.exp (2 * θ) := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    have hle : (2/3 : ℝ) * (1 + (1/4) * Real.exp (2 * θ)) ≤ (2/3) * (1 + (1/4) * 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    have hval : (2/3 : ℝ) * (1 + (1/4) * 2) = 1 := by norm_num
    linarith
  · rw [div_le_iff₀ hd]
    have hle : (8/9 : ℝ) * (1 + (1/4) * (1/2 : ℝ)) ≤ (8/9) * (1 + (1/4) * Real.exp (2 * θ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    have hval : (8/9 : ℝ) * (1 + (1/4) * (1/2 : ℝ)) = 1 := by norm_num
    linarith

lemma exp_quarter_le : Real.exp (1/4 : ℝ) ≤ 13/10 := by
  have hle : Real.exp (1/4 : ℝ) ^ 4 ≤ (13/10 : ℝ) ^ 4 := by
    have h1 : Real.exp (1/4 : ℝ) ^ 4 = Real.exp (1:ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    have h4 : (13/10 : ℝ) ^ 4 = 28561/10000 := by norm_num
    rw [h4]
    linarith [Real.exp_one_lt_d9]
  exact le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 13/10) hle

lemma tauB_mgf_le (θ : ℝ) (_hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    tauB_mgf θ ≤ 338/49 := by
  have hr0 : (0:ℝ) < Real.exp θ := Real.exp_pos θ
  have hr : Real.exp θ ≤ 13/10 := by
    have h1 : Real.exp θ ≤ Real.exp (1/4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans h1 exp_quarter_le
  have hden : (0:ℝ) < 1 - Real.exp θ / 2 := by linarith
  have hA : (Real.exp θ / 2) ^ 2 / (1 - Real.exp θ / 2) ^ 2 ≤ 169/49 := by
    rw [div_le_iff₀ (pow_pos hden 2)]
    have h1 : (Real.exp θ / 2) ^ 2 ≤ (13/20 : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      linarith
    have h2 : (7/20 : ℝ) ^ 2 ≤ (1 - Real.exp θ / 2) ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num) _ 2
      linarith
    have h2' : (169/49 : ℝ) * (7/20) ^ 2 ≤ (169/49) * (1 - Real.exp θ / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h3 : (169/49 : ℝ) * (7/20) ^ 2 = (13/20 : ℝ) ^ 2 := by norm_num
    linarith [h1, h2', h3]
  unfold tauB_mgf
  have hneg : (0:ℝ) ≤ (Real.exp θ) ^ 3 / 2 + ((Real.exp θ) ^ 4 + (Real.exp θ) ^ 5) / 4 := by positivity
  linarith [hA, hneg]

lemma pθ_ge (θ : ℝ) (hθ : θ < Real.log 2) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (1/25 : ℝ) ≤ pθ θ := by
  have hM : 0 < tauB_mgf θ := tauB_mgf_pos θ hθ
  have hMle : tauB_mgf θ ≤ 338/49 := tauB_mgf_le θ hθ1 hθ2
  have hnum : (9/32 : ℝ) ≤ (1/2) * Real.exp (2 * θ) + (1/8) * Real.exp (4 * θ) := by
    have h1 : (1/2 : ℝ) ≤ Real.exp (2 * θ) := (exp_two_theta_bounds θ hθ1 hθ2).1
    have h2 : (1/4 : ℝ) ≤ Real.exp (4 * θ) := by
      have h3 : Real.exp (-(1:ℝ)) ≤ Real.exp (4 * θ) := Real.exp_le_exp.mpr (by linarith)
      have h4 : (1/4 : ℝ) ≤ Real.exp (-(1:ℝ)) := by
        rw [Real.exp_neg, ← one_div]
        have he : Real.exp (1:ℝ) ≤ 4 := by
          have h := Real.exp_one_lt_d9
          linarith
        exact one_div_le_one_div_of_le (Real.exp_pos (1:ℝ)) he
      exact le_trans h4 h3
    linarith
  unfold pθ
  rw [tauB_tilt_two, tauB_tilt_four, ← add_div, le_div_iff₀ hM]
  have hle : (1/25 : ℝ) * tauB_mgf θ ≤ (1/25) * (338/49) :=
    mul_le_mul_of_nonneg_left hMle (by norm_num)
  linarith [hnum, hle]

lemma tauB_six : tauB 6 = 5 / 32 := by norm_num [tauB_eq, g76, pascalProb]

lemma tauB_tilt_six_pos (θ : ℝ) (hθ : θ < Real.log 2) : 0 < tauB_tilt θ 6 := by
  unfold tauB_tilt
  rw [tauB_six]
  apply div_pos _ (tauB_mgf_pos θ hθ)
  apply mul_pos (by norm_num)
  exact Real.exp_pos _

/-- The tilted `{2,4}` mass is strictly below 1 (there is mass at 6). -/
lemma pθ_lt_one (θ : ℝ) (hθ : θ < Real.log 2) : pθ θ < 1 := by
  have h6 : 0 < tauB_tilt θ 6 := tauB_tilt_six_pos θ hθ
  have hfin : tauB_tilt θ 2 + tauB_tilt θ 4 + tauB_tilt θ 6 ≤ 1 := by
    have hle := (summable_tauB_tilt θ hθ).sum_le_tsum {2, 4, 6}
      (fun b _ => tauB_tilt_nonneg θ hθ b)
    rw [tsum_tauB_tilt θ hθ] at hle
    have hsum3 : (∑ b ∈ ({2, 4, 6} : Finset ℕ), tauB_tilt θ b)
        = tauB_tilt θ 2 + tauB_tilt θ 4 + tauB_tilt θ 6 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum3] at hle
    exact hle
  unfold pθ
  linarith

/-- The remainder law in the tilted mixture. -/
noncomputable def tiltRest (θ : ℝ) (b : ℕ) : ℝ :=
  if b = 2 then 0 else if b = 4 then 0 else tauB_tilt θ b / (1 - pθ θ)

lemma tiltRest_eq (θ : ℝ) (b : ℕ) : tiltRest θ b
    = (if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b) * (1 - pθ θ)⁻¹ := by
  unfold tiltRest
  split_ifs with hb2 hb4
  · simp
  · simp
  · rw [div_eq_mul_inv]

lemma tiltRest_nonneg (θ : ℝ) (hθ : θ < Real.log 2) (b : ℕ) : 0 ≤ tiltRest θ b := by
  rw [tiltRest_eq]
  apply mul_nonneg _ (inv_nonneg.mpr (by have := pθ_lt_one θ hθ; linarith))
  split_ifs
  · exact le_refl 0
  · exact le_refl 0
  · exact tauB_tilt_nonneg θ hθ b

lemma tiltRest_zero (θ : ℝ) (hθ : θ < Real.log 2) : tiltRest θ 0 = 0 := by
  unfold tiltRest
  rw [if_neg (by norm_num), if_neg (by norm_num), tauB_tilt_zero θ hθ, zero_div]

lemma summable_tiltRest (θ : ℝ) (hθ : θ < Real.log 2) : Summable (tiltRest θ) := by
  have hsum_g : Summable (fun b : ℕ => if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b) := by
    apply Summable.of_nonneg_of_le (f := tauB_tilt θ)
    · intro b
      split_ifs
      · exact le_refl 0
      · exact le_refl 0
      · exact tauB_tilt_nonneg θ hθ b
    · intro b
      split_ifs
      · exact tauB_tilt_nonneg θ hθ b
      · exact tauB_tilt_nonneg θ hθ b
      · exact le_refl _
    · exact summable_tauB_tilt θ hθ
  have h2 : Summable (fun b : ℕ => (if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b) * (1 - pθ θ)⁻¹) :=
    hsum_g.mul_right _
  exact h2.congr (fun b => (tiltRest_eq θ b).symm)

lemma tiltRest_tsum (θ : ℝ) (hθ : θ < Real.log 2) : (∑' b : ℕ, tiltRest θ b) = 1 := by
  have hp0 : (0:ℝ) < 1 - pθ θ := by have := pθ_lt_one θ hθ; linarith
  have hdecomp : ∀ b : ℕ, tauB_tilt θ b
      = (if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b)
        + (if b = 2 then tauB_tilt θ 2 else 0) + (if b = 4 then tauB_tilt θ 4 else 0) := by
    intro b
    by_cases hb2 : b = 2
    · simp [hb2]
    · by_cases hb4 : b = 4
      · simp [hb4]
      · simp [hb2, hb4]
  have hs2 : (∑' b : ℕ, (if b = 2 then tauB_tilt θ 2 else (0:ℝ))) = tauB_tilt θ 2 :=
    tsum_ite_eq 2 (fun _ => tauB_tilt θ 2)
  have hs4 : (∑' b : ℕ, (if b = 4 then tauB_tilt θ 4 else (0:ℝ))) = tauB_tilt θ 4 :=
    tsum_ite_eq 4 (fun _ => tauB_tilt θ 4)
  have hsum_g : Summable (fun b : ℕ => if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b) := by
    apply Summable.of_nonneg_of_le (f := tauB_tilt θ)
    · intro b
      split_ifs
      · exact le_refl 0
      · exact le_refl 0
      · exact tauB_tilt_nonneg θ hθ b
    · intro b
      split_ifs
      · exact tauB_tilt_nonneg θ hθ b
      · exact tauB_tilt_nonneg θ hθ b
      · exact le_refl _
    · exact summable_tauB_tilt θ hθ
  have hsum_s2 : Summable (fun b : ℕ => (if b = 2 then tauB_tilt θ 2 else (0:ℝ))) :=
    summable_of_ne_finset_zero (s := {2}) (by
      intro b hb
      rw [Finset.mem_singleton] at hb
      rw [if_neg hb])
  have hsum_s4 : Summable (fun b : ℕ => (if b = 4 then tauB_tilt θ 4 else (0:ℝ))) :=
    summable_of_ne_finset_zero (s := {4}) (by
      intro b hb
      rw [Finset.mem_singleton] at hb
      rw [if_neg hb])
  have htot2 : (∑' b : ℕ, tauB_tilt θ b)
      = (∑' b : ℕ, (if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b))
        + (∑' b : ℕ, (if b = 2 then tauB_tilt θ 2 else (0:ℝ)))
        + (∑' b : ℕ, (if b = 4 then tauB_tilt θ 4 else (0:ℝ))) := by
    rw [← Summable.tsum_add hsum_g hsum_s2, ← Summable.tsum_add (hsum_g.add hsum_s2) hsum_s4]
    exact tsum_congr hdecomp
  rw [tsum_tauB_tilt θ hθ, hs2, hs4] at htot2
  have htot : (∑' b : ℕ, (if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b))
      = 1 - pθ θ := by
    show (∑' b : ℕ, (if b = 2 then (0:ℝ) else if b = 4 then 0 else tauB_tilt θ b))
      = 1 - (tauB_tilt θ 2 + tauB_tilt θ 4)
    linarith
  rw [tsum_congr (tiltRest_eq θ), tsum_mul_right, htot]
  exact mul_inv_cancel₀ (ne_of_gt hp0)

/-- The tilted τB is a mixture of a Bernoulli on `{2,4}` and the remainder. -/
lemma tauB_tilt_mixture (θ : ℝ) (hθ : θ < Real.log 2) (_hθ1 : -(1/4 : ℝ) ≤ θ) (_hθ2 : θ ≤ 1/4) (b : ℕ) :
    tauB_tilt θ b = pθ θ * bern (aθ θ) b + (1 - pθ θ) * tiltRest θ b := by
  have hsum : tauB_tilt θ 2 + tauB_tilt θ 4 ≠ 0 := by
    have h2 : 0 < tauB_tilt θ 2 := by
      rw [tauB_tilt_two]
      apply div_pos _ (tauB_mgf_pos θ hθ)
      apply mul_pos (by norm_num)
      exact Real.exp_pos _
    have h4 : 0 ≤ tauB_tilt θ 4 := tauB_tilt_nonneg θ hθ 4
    exact ne_of_gt (by linarith)
  have h1p : (1:ℝ) - pθ θ ≠ 0 := ne_of_gt (by have := pθ_lt_one θ hθ; linarith)
  by_cases hb2 : b = 2
  · subst hb2
    have hbern : bern (aθ θ) 2 = aθ θ := by simp [bern]
    have hrest : tiltRest θ 2 = 0 := by simp [tiltRest]
    rw [hbern, hrest, mul_zero, add_zero]
    have hpa : pθ θ * aθ θ = tauB_tilt θ 2 := by
      unfold pθ aθ
      rw [← mul_div_assoc, div_eq_iff hsum]
      ring
    exact hpa.symm
  · by_cases hb4 : b = 4
    · subst hb4
      have hbern : bern (aθ θ) 4 = 1 - aθ θ := by simp [bern]
      have hrest : tiltRest θ 4 = 0 := by simp [tiltRest]
      rw [hbern, hrest, mul_zero, add_zero]
      have hpa : pθ θ * (1 - aθ θ) = tauB_tilt θ 4 := by
        have h1 : 1 - tauB_tilt θ 2 / (tauB_tilt θ 2 + tauB_tilt θ 4)
            = tauB_tilt θ 4 / (tauB_tilt θ 2 + tauB_tilt θ 4) := by
          rw [eq_div_iff hsum, sub_mul, one_mul, div_mul_cancel₀ _ hsum]
          ring
        unfold pθ aθ
        rw [h1, ← mul_div_assoc, div_eq_iff hsum]
        ring
      exact hpa.symm
    · have hbern : bern (aθ θ) b = 0 := by simp [bern, hb2, hb4]
      have hrest : tiltRest θ b = tauB_tilt θ b / (1 - pθ θ) := by simp [tiltRest, hb2, hb4]
      rw [hbern, hrest, mul_zero, zero_add, ← mul_div_assoc, eq_comm, div_eq_iff h1p]
      ring

lemma bern_zero (a : ℝ) : bern a 0 = 0 := by simp [bern]

lemma tsum_bern (a : ℝ) : (∑' b : ℕ, bern a b) = 1 := by
  rw [tsum_eq_sum (s := ({2, 4} : Finset ℕ)) (by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [bern, hb.1, hb.2])]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have h2 : bern a 2 = a := by simp [bern]
  have h4 : bern a 4 = 1 - a := by simp [bern]
  rw [h2, h4]
  ring

/-- The tilted peak: the tilted τB fiber is at most `2500 / √(n+1)`. -/
lemma tilted_peak (θ : ℝ) (hθ : θ < Real.log 2) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT (tauB_tilt θ) n u ≤ 2500 / Real.sqrt ((n:ℝ) + 1) := by
  have haθ : (1/10 : ℝ) ≤ aθ θ ∧ aθ θ ≤ 9/10 := by
    obtain ⟨hlo, hhi⟩ := aθ_bounds θ hθ hθ1 hθ2
    constructor <;> linarith
  have hpθ0 : (0:ℝ) < pθ θ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/25) (pθ_ge θ hθ hθ1 hθ2)
  have hpθ1 : pθ θ ≤ 1 := le_of_lt (pθ_lt_one θ hθ)
  intro n hn u
  have hfun : tauB_tilt θ = fun b => pθ θ * bern (aθ θ) b + (1 - pθ θ) * tiltRest θ b := by
    funext b
    exact tauB_tilt_mixture θ hθ hθ1 hθ2 b
  rw [hfun]
  rw [fiberT_mixture (bern (aθ θ)) (tiltRest θ) (summable_bern (aθ θ))
    (bern_nonneg (aθ θ) (by linarith) (by linarith)) (bern_zero (aθ θ)) (tsum_bern (aθ θ))
    (summable_tiltRest θ hθ) (tiltRest_nonneg θ hθ) (tiltRest_zero θ hθ) (tiltRest_tsum θ hθ)
    (pθ θ) (le_of_lt hpθ0) hpθ1 n hn u]
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by
    have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith
  have hsp : (0:ℝ) < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr hn1
  have hsp2 : (0:ℝ) < Real.sqrt (((n:ℝ) + 1) * pθ θ) := Real.sqrt_pos.mpr (mul_pos hn1 hpθ0)
  have h5 : Real.sqrt (25:ℝ) = 5 := by
    rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((n:ℝ) + 1) ≤ 5 * Real.sqrt (((n:ℝ) + 1) * pθ θ) := by
    rw [← h5, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 25)]
    apply Real.sqrt_le_sqrt
    have hp25 : (1:ℝ) ≤ 25 * pθ θ := by
      have hge := pθ_ge θ hθ hθ1 hθ2
      linarith
    calc (n:ℝ) + 1 = ((n:ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((n:ℝ) + 1) * (25 * pθ θ) := mul_le_mul_of_nonneg_left hp25 (le_of_lt hn1)
      _ = 25 * (((n:ℝ) + 1) * pθ θ) := by ring
  have hkey : (1:ℝ) / Real.sqrt (((n:ℝ) + 1) * pθ θ) ≤ 5 / Real.sqrt ((n:ℝ) + 1) := by
    rw [div_le_iff₀ hsp2, div_mul_eq_mul_div, le_div_iff₀ hsp, one_mul]
    exact hsq
  calc (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * pθ θ ^ k * (1 - pθ θ) ^ (n - k)
        * convFiber (bern (aθ θ)) (tiltRest θ) k (n - k) u)
      ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * pθ θ ^ k * (1 - pθ θ) ^ (n - k)
        * (500 / Real.sqrt ((k:ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ _
        · exact convFiber_le (bern (aθ θ)) (tiltRest θ) (bern_nonneg (aθ θ) (by linarith) (by linarith))
            (tiltRest_nonneg θ hθ) (summable_bern (aθ θ)) (tsum_bern (aθ θ)) (summable_tiltRest θ hθ)
            (tiltRest_tsum θ hθ) (500 / Real.sqrt ((k:ℝ) + 1)) (by positivity) k (n - k) u
            (fun s => bern_peak (aθ θ) haθ.1 haθ.2 k s)
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hpθ0) _))
            (pow_nonneg (by linarith) _)
    _ = 500 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * pθ θ ^ k * (1 - pθ θ) ^ (n - k)
        / Real.sqrt ((k:ℝ) + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ ≤ 500 * (1 / Real.sqrt (((n:ℝ) + 1) * pθ θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact recip_sqrt_binom_sum (pθ θ) hpθ0 hpθ1 n
    _ ≤ 2500 / Real.sqrt ((n:ℝ) + 1) := by
        calc 500 * (1 / Real.sqrt (((n:ℝ) + 1) * pθ θ))
            ≤ 500 * (5 / Real.sqrt ((n:ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hkey (by norm_num)
          _ = 2500 / Real.sqrt ((n:ℝ) + 1) := by ring

/-! ### MGF envelope and the τB local bound.

The envelope `log M(θ) ≤ μθ + Kθ²` comes from the per-term Taylor bound
`e^y ≤ 1 + y + (y²/2) e^{|y|}` summed against τB, using the tilted second
moment `∑' b² τB(b) ρ^b ≤ 300` with `ρ = e^{1/4}`. Then `tauB_local`
combines `tilt_identity`, `tilted_peak`, and the envelope, optimizing θ
per deviation (capped at `|θ| ≤ 1/4`, which is what produces the `|y|`
regime of `chernoffEnv`).
-/

/-- Quadratic Taylor upper bound for `exp`, from its power series. -/
lemma exp_le_one_add_sq (x : ℝ) :
    Real.exp x ≤ 1 + x + (x ^ 2 / 2) * Real.exp |x| := by
  have hexp : ∀ y : ℝ, Real.exp y = ∑' n : ℕ, y ^ n / (Nat.factorial n : ℝ) := by
    intro y
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsumm : Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hsumm_abs : Summable (fun n : ℕ => |x| ^ n / (Nat.factorial n : ℝ)) :=
    Real.summable_pow_div_factorial |x|
  have hfact : ∀ n : ℕ, (2 : ℝ) * (Nat.factorial n : ℝ)
      ≤ (Nat.factorial (n + 2) : ℝ) := by
    intro n
    have h2n : (2 : ℕ) ≤ (n + 2) * (n + 1) := by
      have h := Nat.mul_le_mul (show 2 ≤ n + 2 by omega) (show 1 ≤ n + 1 by omega)
      simpa using h
    have h1 : Nat.factorial (n + 2) = (n + 2) * (n + 1) * Nat.factorial n := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
    calc (2 : ℝ) * (Nat.factorial n : ℝ)
        = ((2 * Nat.factorial n : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.factorial (n + 2) : ℝ) := by
          rw [h1]
          exact_mod_cast mul_le_mul_of_nonneg_right h2n (Nat.zero_le _)
  have hpt : ∀ n : ℕ, x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)
      ≤ (x ^ 2 / 2) * (|x| ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have hpos : (0:ℝ) < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have hle1 : x ^ (n + 2) ≤ |x| ^ (n + 2) := by
      calc x ^ (n + 2) ≤ |x ^ (n + 2)| := le_abs_self _
        _ = |x| ^ (n + 2) := by rw [abs_pow]
    have hle2 : |x| ^ (n + 2) = x ^ 2 * |x| ^ n := by
      rw [pow_add, sq_abs]
      ring
    rw [div_mul_div_comm]
    apply div_le_div₀ (by positivity) _ (by positivity) (hfact n)
    calc x ^ (n + 2) ≤ |x| ^ (n + 2) := hle1
      _ = x ^ 2 * |x| ^ n := hle2
  have hsumm_tail : Summable (fun n : ℕ => x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) :=
    (summable_nat_add_iff 2).mpr hsumm
  have htail : (∑' n : ℕ, x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
      ≤ (x ^ 2 / 2) * Real.exp |x| := by
    calc (∑' n : ℕ, x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
        ≤ ∑' n : ℕ, (x ^ 2 / 2) * (|x| ^ n / (Nat.factorial n : ℝ)) :=
          Summable.tsum_le_tsum hpt hsumm_tail (hsumm_abs.mul_left (x ^ 2 / 2))
      _ = (x ^ 2 / 2) * ∑' n : ℕ, |x| ^ n / (Nat.factorial n : ℝ) := tsum_mul_left
      _ = (x ^ 2 / 2) * Real.exp |x| := by rw [hexp]
  have hsumm1 : Summable (fun n : ℕ => x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsumm
  rw [hexp x, hsumm.tsum_eq_zero_add, hsumm1.tsum_eq_zero_add]
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  show 1 + (x + ∑' n : ℕ, x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
      ≤ 1 + x + (x ^ 2 / 2) * Real.exp |x|
  linarith [htail]

/-! ### The tilted second moment `∑' b² τB(b) ρ^b ≤ 300`, `ρ = e^{1/4}`. -/

/-- Summability of the cubic polynomial geometric series at general ratio. -/
lemma summable_cubic_geom_x (x : ℝ) (hx : ‖x‖ < 1) :
    Summable (fun b : ℕ => (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b) := by
  have h3 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 hx
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hx
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hx
  have heq : (fun b : ℕ => (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b)
      = (fun b : ℕ => (b : ℝ) ^ 3 * x ^ b - 3 * ((b : ℝ) ^ 2 * x ^ b)
          + 2 * ((b : ℝ) ^ 1 * x ^ b)) := by
    funext b
    rw [pow_one]
    ring
  rw [heq]
  exact ((h3.sub (h2.mul_left 3)).add (h1.mul_left 2))

/-- Summability of the quadratic polynomial geometric series at general ratio. -/
lemma summable_quad_geom_x (x : ℝ) (hx : ‖x‖ < 1) :
    Summable (fun b : ℕ => (b : ℝ) * ((b : ℝ) - 1) * x ^ b) := by
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hx
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hx
  have heq : (fun b : ℕ => (b : ℝ) * ((b : ℝ) - 1) * x ^ b)
      = (fun b : ℕ => (b : ℝ) ^ 2 * x ^ b - (b : ℝ) ^ 1 * x ^ b) := by
    funext b
    rw [pow_one]
    ring
  rw [heq]
  exact h2.sub h1

/-- Pointwise decomposition of `b² * g76 b * ρ^b`, `ρ = e^{1/4}`, mirroring
`b2_g76_eq` with `(ρ/2)^b` in place of `(1/2)^b`. -/
lemma b2_g76_rho_eq :
    (fun b : ℕ => (b : ℝ) ^ 2 * g76 b * (Real.exp (1/4 : ℝ)) ^ b)
      = (fun b : ℕ => (if 3 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2)
            * ((Real.exp (1/4 : ℝ)) / 2) ^ b else 0)
          + 2 * (if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1)
            * ((Real.exp (1/4 : ℝ)) / 2) ^ b else 0)
          - (if b = 3 then (9/4) * (Real.exp (1/4 : ℝ)) ^ 3 else 0)) := by
  funext b
  have h := congr_fun b2_g76_eq b
  have hxp : ((Real.exp (1/4 : ℝ)) / 2) ^ b
      = (Real.exp (1/4 : ℝ)) ^ b * (1/2 : ℝ) ^ b := by
    rw [show (Real.exp (1/4 : ℝ)) / 2 = (Real.exp (1/4 : ℝ)) * (1/2) by ring, mul_pow]
  rw [show (b : ℝ) ^ 2 * g76 b * (Real.exp (1/4 : ℝ)) ^ b
      = ((b : ℝ) ^ 2 * g76 b) * (Real.exp (1/4 : ℝ)) ^ b from by ring, h]
  by_cases h3 : 3 ≤ b <;> by_cases h2 : 2 ≤ b <;> by_cases h33 : b = 3
  · subst h33
    rw [if_pos h3, if_pos h2, if_pos h3, if_pos h2, if_pos rfl, if_pos rfl, hxp]
    ring
  · rw [if_pos h3, if_pos h2, if_pos h3, if_pos h2, if_neg h33, if_neg h33, hxp]
    ring
  · omega
  · omega
  · omega
  · rw [if_neg h3, if_pos h2, if_neg h3, if_pos h2, if_neg h33, if_neg h33, hxp]
    ring
  · omega
  · rw [if_neg h3, if_neg h2, if_neg h3, if_neg h2, if_neg h33, if_neg h33]
    ring

/-- Summability of the `if`-guarded cubic series at general ratio. -/
lemma summable_cubic_if_x (x : ℝ) (hx : ‖x‖ < 1) :
    Summable (fun b : ℕ => if 3 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * x ^ b
      else 0) := by
  rw [shift_three_eq]
  exact summable_cubic_geom_x x hx

/-- Summability of the `if`-guarded quadratic series at general ratio. -/
lemma summable_quad_if_x (x : ℝ) (hx : ‖x‖ < 1) :
    Summable (fun b : ℕ => if 2 ≤ b then (b : ℝ) * ((b : ℝ) - 1) * x ^ b else 0) := by
  rw [shift_two_eq]
  exact summable_quad_geom_x x hx

/-- Summability of `b² * g76 b * ρ^b`. -/
lemma summable_b2_g76_rho :
    Summable (fun b : ℕ => (b : ℝ) ^ 2 * g76 b * (Real.exp (1/4 : ℝ)) ^ b) := by
  have hx0 : (0:ℝ) < (Real.exp (1/4 : ℝ)) / 2 := by positivity
  have hx1 : (Real.exp (1/4 : ℝ)) / 2 < 1 := by
    have h := exp_quarter_le
    linarith
  have hnorm : ‖(Real.exp (1/4 : ℝ)) / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hs_pt3 : Summable (fun b : ℕ =>
      (if b = 3 then (9/4 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 3 else 0)) := by
    apply summable_of_ne_finset_zero (s := {3})
    intro b hb
    rw [Finset.mem_singleton] at hb
    rw [if_neg hb]
  rw [b2_g76_rho_eq]
  exact ((summable_cubic_if_x _ hnorm).add ((summable_quad_if_x _ hnorm).mul_left 2)).sub hs_pt3

/-- Exact tilted second moment of `g76`. -/
lemma tsum_b2_g76_rho :
    (∑' b : ℕ, (b : ℝ) ^ 2 * g76 b * (Real.exp (1/4 : ℝ)) ^ b)
      = 6 * ((Real.exp (1/4 : ℝ)) / 2) ^ 3 / (1 - (Real.exp (1/4 : ℝ)) / 2) ^ 4
        + 2 * (2 * ((Real.exp (1/4 : ℝ)) / 2) ^ 2 / (1 - (Real.exp (1/4 : ℝ)) / 2) ^ 3)
        - (9/4) * (Real.exp (1/4 : ℝ)) ^ 3 := by
  have hx0 : (0:ℝ) < (Real.exp (1/4 : ℝ)) / 2 := by positivity
  have hx1 : (Real.exp (1/4 : ℝ)) / 2 < 1 := by
    have h := exp_quarter_le
    linarith
  have hnorm : ‖(Real.exp (1/4 : ℝ)) / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hs_cubic := summable_cubic_if_x ((Real.exp (1/4 : ℝ)) / 2) hnorm
  have hs_quad := summable_quad_if_x ((Real.exp (1/4 : ℝ)) / 2) hnorm
  have hs_pt3 : Summable (fun b : ℕ =>
      (if b = 3 then (9/4 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 3 else 0)) := by
    apply summable_of_ne_finset_zero (s := {3})
    intro b hb
    rw [Finset.mem_singleton] at hb
    rw [if_neg hb]
  have hpt3 : (∑' b : ℕ, (if b = 3 then (9/4 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 3 else 0))
      = (9/4) * (Real.exp (1/4 : ℝ)) ^ 3 := by
    rw [tsum_eq_single 3 (by intro b hb; rw [if_neg hb])]
    simp
  rw [b2_g76_rho_eq, Summable.tsum_sub (hs_cubic.add (hs_quad.mul_left 2)) hs_pt3,
    Summable.tsum_add hs_cubic (hs_quad.mul_left 2),
    hs_quad.tsum_mul_left 2, tsum_shift_three _ hx0 hx1, tsum_shift_two _ hx0 hx1, hpt3]

/-- Exact tilted second moment of τB. -/
lemma tsum_b2_tauB_rho :
    (∑' b : ℕ, (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)
      = 2 * (6 * ((Real.exp (1/4 : ℝ)) / 2) ^ 3 / (1 - (Real.exp (1/4 : ℝ)) / 2) ^ 4
          + 2 * (2 * ((Real.exp (1/4 : ℝ)) / 2) ^ 2 / (1 - (Real.exp (1/4 : ℝ)) / 2) ^ 3)
          - (9/4) * (Real.exp (1/4 : ℝ)) ^ 3)
        - 4 * (Real.exp (1/4 : ℝ)) ^ 4 - (25/4) * (Real.exp (1/4 : ℝ)) ^ 5 := by
  have heq : (fun b : ℕ => (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)
      = (fun b : ℕ => 2 * ((b : ℝ) ^ 2 * g76 b * (Real.exp (1/4 : ℝ)) ^ b)
          - (1 / 4) * ((b : ℝ) ^ 2 * (if b = 4 then (1:ℝ) else 0)
              * (Real.exp (1/4 : ℝ)) ^ b)
          - (1 / 4) * ((b : ℝ) ^ 2 * (if b = 5 then (1:ℝ) else 0)
              * (Real.exp (1/4 : ℝ)) ^ b)) := by
    funext b
    rw [tauB_eq]
    ring
  have hs4 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) ^ 2 * (if b = 4 then (1:ℝ) else 0)
      * (Real.exp (1/4 : ℝ)) ^ b)) := by
    apply Summable.mul_left
    apply summable_of_ne_finset_zero (s := {4})
    intro b hb
    rw [Finset.mem_singleton] at hb
    simp [hb]
  have hs5 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) ^ 2 * (if b = 5 then (1:ℝ) else 0)
      * (Real.exp (1/4 : ℝ)) ^ b)) := by
    apply Summable.mul_left
    apply summable_of_ne_finset_zero (s := {5})
    intro b hb
    rw [Finset.mem_singleton] at hb
    simp [hb]
  have h4 : (∑' b : ℕ, (1 / 4 : ℝ) * ((b : ℝ) ^ 2 * (if b = 4 then (1:ℝ) else 0)
      * (Real.exp (1/4 : ℝ)) ^ b)) = (1 / 4) * 16 * (Real.exp (1/4 : ℝ)) ^ 4 := by
    rw [tsum_eq_single 4 (by intro b hb; simp [hb])]
    norm_num
    ring
  have h5 : (∑' b : ℕ, (1 / 4 : ℝ) * ((b : ℝ) ^ 2 * (if b = 5 then (1:ℝ) else 0)
      * (Real.exp (1/4 : ℝ)) ^ b)) = (1 / 4) * 25 * (Real.exp (1/4 : ℝ)) ^ 5 := by
    rw [tsum_eq_single 5 (by intro b hb; simp [hb])]
    norm_num
    ring
  rw [heq, Summable.tsum_sub ((summable_b2_g76_rho.mul_left 2).sub hs4) hs5,
    Summable.tsum_sub (summable_b2_g76_rho.mul_left 2) hs4,
    summable_b2_g76_rho.tsum_mul_left 2, tsum_b2_g76_rho, h4, h5]
  ring

/-- The tilted second moment is at most `300`. -/
lemma tsum_b2_tauB_rho_le :
    (∑' b : ℕ, (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b) ≤ 300 := by
  have hρ : (Real.exp (1/4 : ℝ)) ≤ 13/10 := exp_quarter_le
  have hx : (Real.exp (1/4 : ℝ)) / 2 ≤ 13/20 := by linarith
  have h1x : (7/20 : ℝ) ≤ 1 - (Real.exp (1/4 : ℝ)) / 2 := by linarith
  have hb1 : 6 * ((Real.exp (1/4 : ℝ)) / 2) ^ 3 / (1 - (Real.exp (1/4 : ℝ)) / 2) ^ 4
      ≤ 6 * (13/20 : ℝ) ^ 3 / (7/20 : ℝ) ^ 4 := by
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (by positivity) hx 3
    · exact pow_le_pow_left₀ (by norm_num) h1x 4
  have hb2 : 2 * (2 * ((Real.exp (1/4 : ℝ)) / 2) ^ 2 / (1 - (Real.exp (1/4 : ℝ)) / 2) ^ 3)
      ≤ 2 * (2 * (13/20 : ℝ) ^ 2 / (7/20 : ℝ) ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_left₀ (by positivity) hx 2
    · exact pow_le_pow_left₀ (by norm_num) h1x 3
  have hS : (∑' b : ℕ, (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)
      ≤ 2 * (6 * (13/20 : ℝ) ^ 3 / (7/20 : ℝ) ^ 4
          + 2 * (2 * (13/20 : ℝ) ^ 2 / (7/20 : ℝ) ^ 3)) := by
    rw [tsum_b2_tauB_rho]
    have hneg1 : (0:ℝ) ≤ (9/4) * (Real.exp (1/4 : ℝ)) ^ 3 := by positivity
    have hneg2 : (0:ℝ) ≤ 4 * (Real.exp (1/4 : ℝ)) ^ 4 + (25/4) * (Real.exp (1/4 : ℝ)) ^ 5 := by
      positivity
    linarith [hb1, hb2, hneg1, hneg2]
  have hnum : 2 * (6 * (13/20 : ℝ) ^ 3 / (7/20 : ℝ) ^ 4
      + 2 * (2 * (13/20 : ℝ) ^ 2 / (7/20 : ℝ) ^ 3)) ≤ 300 := by norm_num
  linarith [hS, hnum]

/-- Summability of `b * τB b`. -/
lemma summable_b_tauB : Summable (fun b : ℕ => (b : ℝ) * tauB b) := by
  have heq : (fun b : ℕ => (b : ℝ) * tauB b)
      = (fun b : ℕ => 2 * ((b : ℝ) * g76 b) - (1 / 4) * ((b : ℝ) * (if b = 4 then (1:ℝ) else 0))
          - (1 / 4) * ((b : ℝ) * (if b = 5 then (1:ℝ) else 0))) := by
    funext b
    rw [tauB_eq]
    ring
  rw [heq]
  have hs1 : Summable (fun b : ℕ => 2 * ((b : ℝ) * g76 b)) := summable_b_g76.mul_left 2
  have hs2 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) * (if b = 4 then (1:ℝ) else 0))) :=
    ((summable_ite_single 4).mul_left (4 : ℝ)).mul_left (1 / 4) |>.congr
      (fun b => by by_cases h : b = 4 <;> simp [h])
  have hs3 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) * (if b = 5 then (1:ℝ) else 0))) :=
    ((summable_ite_single 5).mul_left (5 : ℝ)).mul_left (1 / 4) |>.congr
      (fun b => by by_cases h : b = 5 <;> simp [h])
  exact (hs1.sub hs2).sub hs3

/-- Summability of `b² * τB b * ρ^b`. -/
lemma summable_b2_tauB_rho :
    Summable (fun b : ℕ => (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b) := by
  have heq : (fun b : ℕ => (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)
      = (fun b : ℕ => 2 * ((b : ℝ) ^ 2 * g76 b * (Real.exp (1/4 : ℝ)) ^ b)
          - (1 / 4) * ((b : ℝ) ^ 2 * (if b = 4 then (1:ℝ) else 0)
              * (Real.exp (1/4 : ℝ)) ^ b)
          - (1 / 4) * ((b : ℝ) ^ 2 * (if b = 5 then (1:ℝ) else 0)
              * (Real.exp (1/4 : ℝ)) ^ b)) := by
    funext b
    rw [tauB_eq]
    ring
  have hs4 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) ^ 2 * (if b = 4 then (1:ℝ) else 0)
      * (Real.exp (1/4 : ℝ)) ^ b)) := by
    apply Summable.mul_left
    apply summable_of_ne_finset_zero (s := {4})
    intro b hb
    rw [Finset.mem_singleton] at hb
    simp [hb]
  have hs5 : Summable (fun b : ℕ => (1 / 4 : ℝ) * ((b : ℝ) ^ 2 * (if b = 5 then (1:ℝ) else 0)
      * (Real.exp (1/4 : ℝ)) ^ b)) := by
    apply Summable.mul_left
    apply summable_of_ne_finset_zero (s := {5})
    intro b hb
    rw [Finset.mem_singleton] at hb
    simp [hb]
  rw [heq]
  exact ((summable_b2_g76_rho.mul_left 2).sub hs4).sub hs5

/-- MGF envelope: `log M(θ) ≤ μθ + 150θ²` for `|θ| ≤ 1/4`, from the per-term
Taylor bound summed against τB and the tilted second moment `≤ 300`. -/
lemma tauB_mgf_log_le (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    Real.log (tauB_mgf θ) ≤ (17/4) * θ + 150 * θ ^ 2 := by
  have hθlog : θ < Real.log 2 := by linarith [log_two_ge_half]
  have hM : 0 < tauB_mgf θ := tauB_mgf_pos θ hθlog
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθlog
  have hθabs : |θ| ≤ 1/4 := abs_le.mpr ⟨hθ1, hθ2⟩
  have hterm : ∀ b : ℕ, tauB b * (Real.exp θ) ^ b
      ≤ tauB b + θ * ((b : ℝ) * tauB b)
        + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b) := by
    intro b
    have hb0 : (0:ℝ) ≤ tauB b := tauB_nonneg b
    have hexp : (Real.exp θ) ^ b = Real.exp (θ * (b : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]
    have hexp_le : Real.exp |θ * (b : ℝ)| ≤ (Real.exp (1/4 : ℝ)) ^ b := by
      have h1 : Real.exp |θ * (b : ℝ)| ≤ Real.exp ((b : ℝ) * (1/4 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hbn : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
        rw [abs_mul, hbn]
        calc |θ| * (b : ℝ) ≤ (1/4) * (b : ℝ) :=
              mul_le_mul_of_nonneg_right hθabs (Nat.cast_nonneg b)
          _ = (b : ℝ) * (1/4) := by ring
      have h2 : Real.exp ((b : ℝ) * (1/4 : ℝ)) = (Real.exp (1/4 : ℝ)) ^ b := by
        rw [← Real.exp_nat_mul]
      rw [h2] at h1
      exact h1
    rw [hexp]
    calc tauB b * Real.exp (θ * (b : ℝ))
        ≤ tauB b * (1 + θ * (b : ℝ)
            + ((θ * (b : ℝ)) ^ 2 / 2) * (Real.exp (1/4 : ℝ)) ^ b) := by
          apply mul_le_mul_of_nonneg_left _ hb0
          calc Real.exp (θ * (b : ℝ))
              ≤ 1 + θ * (b : ℝ) + ((θ * (b : ℝ)) ^ 2 / 2) * Real.exp |θ * (b : ℝ)| :=
                exp_le_one_add_sq _
            _ ≤ 1 + θ * (b : ℝ) + ((θ * (b : ℝ)) ^ 2 / 2) * (Real.exp (1/4 : ℝ)) ^ b := by
                apply add_le_add_right
                exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = tauB b + θ * ((b : ℝ) * tauB b)
          + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b) := by ring
  have hsum_le : (∑' b : ℕ, tauB b * (Real.exp θ) ^ b)
      ≤ (∑' b : ℕ, (tauB b + θ * ((b : ℝ) * tauB b)
          + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b))) := by
    apply Summable.tsum_le_tsum hterm
    · exact summable_tauB_r (Real.exp θ) (Real.exp_pos θ) hexp2
    · exact (summable_tauB.add (summable_b_tauB.mul_left θ)).add
        (summable_b2_tauB_rho.mul_left (θ ^ 2 / 2))
  have htsum_rhs : (∑' b : ℕ, (tauB b + θ * ((b : ℝ) * tauB b)
      + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)))
      = 1 + θ * (17/4)
        + (θ ^ 2 / 2) * (∑' b : ℕ, (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b) := by
    rw [Summable.tsum_add (summable_tauB.add (summable_b_tauB.mul_left θ))
        (summable_b2_tauB_rho.mul_left (θ ^ 2 / 2)),
      Summable.tsum_add summable_tauB (summable_b_tauB.mul_left θ),
      (summable_b_tauB).tsum_mul_left θ,
      (summable_b2_tauB_rho).tsum_mul_left (θ ^ 2 / 2),
      tsum_tauB, tsum_b_tauB]
  have hMle : tauB_mgf θ ≤ 1 + (17/4) * θ + 150 * θ ^ 2 := by
    rw [← tauB_mgf_eq θ hθlog]
    calc (∑' b : ℕ, tauB b * (Real.exp θ) ^ b)
        ≤ (∑' b : ℕ, (tauB b + θ * ((b : ℝ) * tauB b)
            + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b))) := hsum_le
      _ = 1 + θ * (17/4)
          + (θ ^ 2 / 2) * (∑' b : ℕ, (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b) :=
            htsum_rhs
      _ ≤ 1 + (17/4) * θ + 150 * θ ^ 2 := by
          have hθ2nn : (0:ℝ) ≤ θ ^ 2 / 2 := by positivity
          have hle : (θ ^ 2 / 2)
              * (∑' b : ℕ, (b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)
              ≤ (θ ^ 2 / 2) * 300 := mul_le_mul_of_nonneg_left tsum_b2_tauB_rho_le hθ2nn
          linarith [hle]
  have h1y : (1:ℝ) + (17/4) * θ + 150 * θ ^ 2
      ≤ Real.exp ((17/4) * θ + 150 * θ ^ 2) := by
    have h := Real.add_one_le_exp ((17/4) * θ + 150 * θ ^ 2)
    linarith [h]
  have hlog : Real.log (tauB_mgf θ) ≤ (17/4) * θ + 150 * θ ^ 2 := by
    have h := Real.log_le_log hM (le_trans hMle h1y)
    rwa [Real.log_exp] at h
  exact hlog

/-- The τB local bound, by tilting: `fiberT τB n u ≤ 2500 · chernoffEnv(n, (u − μn)/32) / √(n+1)`. -/
lemma tauB_local (n : ℕ) (hn : 1 ≤ n) (u : ℕ) :
    fiberT tauB n u ≤ 2500 * chernoffEnv (n : ℝ) ((1/32 : ℝ) * ((u : ℝ) - (17/4) * (n : ℝ)))
      / Real.sqrt ((n : ℝ) + 1) := by
  set y : ℝ := (u : ℝ) - (17/4) * (n : ℝ) with hy
  have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hn1 : (0:ℝ) < (n : ℝ) + 1 := by
    have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsp : (0:ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1
  have hkey : ∀ θ : ℝ, |θ| ≤ 1/4 → θ < Real.log 2 →
      fiberT tauB n u ≤ 2500 * Real.exp (-θ * y + 150 * (n : ℝ) * θ ^ 2)
        / Real.sqrt ((n : ℝ) + 1) := by
    intro θ hθabs hθlog
    have hθ1 : -(1/4 : ℝ) ≤ θ := (abs_le.mp hθabs).1
    have hθ2 : θ ≤ 1/4 := (abs_le.mp hθabs).2
    have hpeak := tilted_peak θ hθlog hθ1 hθ2 n hn u
    have henv := tauB_mgf_log_le θ hθ1 hθ2
    have hident := tilt_identity θ hθlog n hn u
    have hMle : tauB_mgf θ ≤ Real.exp ((17/4) * θ + 150 * θ ^ 2) := by
      rw [← Real.exp_log (tauB_mgf_pos θ hθlog)]
      exact Real.exp_le_exp.mpr henv
    have hMn : (tauB_mgf θ) ^ n ≤ Real.exp ((n : ℝ) * ((17/4) * θ + 150 * θ ^ 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (tauB_mgf_pos θ hθlog)) hMle n
    rw [hident]
    calc Real.exp (-θ * (u : ℝ)) * (tauB_mgf θ) ^ n * fiberT (tauB_tilt θ) n u
        ≤ Real.exp (-θ * (u : ℝ)) * Real.exp ((n : ℝ) * ((17/4) * θ + 150 * θ ^ 2))
            * (2500 / Real.sqrt ((n : ℝ) + 1)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMn (Real.exp_nonneg _)) hpeak
            (fiberT_nonneg (tauB_tilt θ) (tauB_tilt_nonneg θ hθlog) n u) (by positivity)
      _ = 2500 * Real.exp (-θ * y + 150 * (n : ℝ) * θ ^ 2) / Real.sqrt ((n : ℝ) + 1) := by
          have hexp : Real.exp (-θ * (u : ℝ))
              * Real.exp ((n : ℝ) * ((17/4) * θ + 150 * θ ^ 2))
              = Real.exp (-θ * y + 150 * (n : ℝ) * θ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            have hu : (u : ℝ) = y + (17/4) * (n : ℝ) := by rw [hy]; ring
            rw [hu]
            ring
          rw [hexp]
          ring
  have hfin : ∀ θ : ℝ, |θ| ≤ 1/4 → θ < Real.log 2 →
      (-θ * y + 150 * (n : ℝ) * θ ^ 2)
        ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| →
      fiberT tauB n u ≤ 2500 * chernoffEnv (n : ℝ) ((1/32 : ℝ) * y)
        / Real.sqrt ((n : ℝ) + 1) := by
    intro θ hθabs hθlog hexp
    have hb := hkey θ hθabs hθlog
    have henv : Real.exp (-θ * y + 150 * (n : ℝ) * θ ^ 2)
        ≤ chernoffEnv (n : ℝ) ((1/32 : ℝ) * y) := by
      unfold chernoffEnv
      exact Real.exp_le_exp.mpr hexp
    calc fiberT tauB n u
        ≤ 2500 * Real.exp (-θ * y + 150 * (n : ℝ) * θ ^ 2) / Real.sqrt ((n : ℝ) + 1) := hb
      _ ≤ 2500 * chernoffEnv (n : ℝ) ((1/32 : ℝ) * y) / Real.sqrt ((n : ℝ) + 1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left henv (by norm_num)) (inv_nonneg.mpr (le_of_lt hsp))
  by_cases hsmall : |y| ≤ 75 * (n : ℝ)
  · -- small deviation: θ = y / (300n), Gaussian regime
    have hθabs : |y / (300 * (n : ℝ))| ≤ 1/4 := by
      rw [abs_div,
        abs_of_pos (show (0:ℝ) < 300 * (n : ℝ) from mul_pos (by norm_num) hnR),
        div_le_iff₀ (show (0:ℝ) < 300 * (n : ℝ) from mul_pos (by norm_num) hnR)]
      have e : (1/4 : ℝ) * (300 * (n : ℝ)) = 75 * (n : ℝ) := by ring
      rw [e]
      exact hsmall
    have hθlog : y / (300 * (n : ℝ)) < Real.log 2 := by
      have hθle : y / (300 * (n : ℝ)) ≤ 1/4 := le_trans (le_abs_self _) hθabs
      linarith [log_two_ge_half]
    have hexp_eq : -(y / (300 * (n : ℝ))) * y + 150 * (n : ℝ) * (y / (300 * (n : ℝ))) ^ 2
        = -(y ^ 2 / (600 * (n : ℝ))) := by
      field_simp
      ring
    have hA : ((1/32 : ℝ) * y) ^ 2 / (n : ℝ) = y ^ 2 / (1024 * (n : ℝ)) := by
      have hsq : ((1/32 : ℝ) * y) ^ 2 = y ^ 2 / 1024 := by ring
      rw [hsq, div_div]
    have hexp_le2 : -(y ^ 2 / (600 * (n : ℝ)))
        ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
      have hle : y ^ 2 / (1024 * (n : ℝ)) ≤ y ^ 2 / (600 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) _ _
        · exact mul_pos (by norm_num) hnR
        · exact mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hnR)
      have h1 : -(y ^ 2 / (600 * (n : ℝ))) ≤ -(((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) := by
        rw [hA]
        linarith [hle]
      exact le_trans h1 (by linarith [min_le_left (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y|])
    have hexp_le : -(y / (300 * (n : ℝ))) * y + 150 * (n : ℝ) * (y / (300 * (n : ℝ))) ^ 2
        ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
      rw [hexp_eq]
      exact hexp_le2
    exact hfin _ hθabs hθlog hexp_le
  · -- large deviation: θ = ±1/4, linear regime
    by_cases hy0 : 0 ≤ y
    · have hθabs : |(1/4 : ℝ)| ≤ 1/4 := by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      have hθlog : (1/4 : ℝ) < Real.log 2 := by linarith [log_two_ge_half]
      have hy75 : (75 : ℝ) * (n : ℝ) ≤ y := by
        rw [abs_of_nonneg hy0] at hsmall
        linarith [hsmall]
      have hexp1 : -(1/4 : ℝ) * y + 150 * (n : ℝ) * (1/4 : ℝ) ^ 2 ≤ -y / 8 := by
        have e : -(1/4 : ℝ) * y + 150 * (n : ℝ) * (1/4 : ℝ) ^ 2 = -y / 4 + 75 * (n : ℝ) / 8 := by
          ring
        rw [e]
        linarith [hy75]
      have hexp2 : -y / 8 ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
        have hB : |(1/32 : ℝ) * y| = y / 32 := by
          rw [abs_mul, abs_of_nonneg hy0, abs_of_nonneg (show (0:ℝ) ≤ 1/32 by norm_num)]
          ring
        have hmin : min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| ≤ y / 8 := by
          calc min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y|
              ≤ |(1/32 : ℝ) * y| := min_le_right _ _
            _ = y / 32 := hB
            _ ≤ y / 8 := by linarith [hy0]
        linarith [hmin]
      exact hfin _ hθabs hθlog (le_trans hexp1 hexp2)
    · have hθabs : |(-1/4 : ℝ)| ≤ 1/4 := by
        rw [abs_of_neg (by norm_num : (-1/4:ℝ) < 0)]
        norm_num
      have hθlog : (-1/4 : ℝ) < Real.log 2 := by linarith [log_two_ge_half]
      have hylt : y < 0 := lt_of_not_ge hy0
      have hy75 : (75 : ℝ) * (n : ℝ) ≤ -y := by
        rw [abs_of_neg hylt] at hsmall
        linarith [hsmall]
      have hexp1 : -(-1/4 : ℝ) * y + 150 * (n : ℝ) * (-1/4 : ℝ) ^ 2 ≤ -|y| / 8 := by
        rw [abs_of_neg hylt]
        have e : -(-1/4 : ℝ) * y + 150 * (n : ℝ) * (-1/4 : ℝ) ^ 2 = y / 4 + 75 * (n : ℝ) / 8 := by
          ring
        rw [e]
        linarith [hy75]
      have hexp2 : -|y| / 8 ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
        have hB : |(1/32 : ℝ) * y| = |y| / 32 := by
          rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/32 by norm_num)]
          ring
        have hmin : min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| ≤ |y| / 8 := by
          calc min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y|
              ≤ |(1/32 : ℝ) * y| := min_le_right _ _
            _ = |y| / 32 := hB
            _ ≤ |y| / 8 := by
                have hnn : (0:ℝ) ≤ |y| := abs_nonneg y
                linarith [hnn]
        linarith [hmin]
      exact hfin _ hθabs hθlog (le_trans hexp1 hexp2)

/-! ### The NegBinom factor: the geometric law `geomQ` (Geom(1/4)).

`holdProb j l = geomQ j * fiberT muB (j-1) (l-3)` in substance, so the
`k`-fold Hold sum factors (next step) as `fiberT geomQ k j * fiberT muB (j-k) (l-3k)`.
`fiberT geomQ k j` is the NegBinom(k, 1/4) PMF `C(j-1,k-1) (1/4)^k (3/4)^(j-k)`
(the sum of `k` iid Geom(1/4) variables, mean `4k`); this section proves its
local bound by the same tilting template as `tauB_local`, with a `{1,2}`
Bernoulli component in place of the `{2,4}` one.
-/

/-- The Geom(1/4) law (trials-counting): `P(J = b) = (1/4)(3/4)^(b-1)`. -/
noncomputable def geomQ (b : ℕ) : ℝ := if 1 ≤ b then (1/4) * (3/4) ^ (b - 1) else 0

lemma geomQ_nonneg (b : ℕ) : 0 ≤ geomQ b := by
  unfold geomQ
  split_ifs <;> positivity

lemma geomQ_zero : geomQ 0 = 0 := by simp [geomQ]

lemma geomQ_one : geomQ 1 = 1/4 := by simp [geomQ]

/-- Shifting a tsum by one: the `b = 0` term vanishes. -/
lemma tsum_shift_one_add (F : ℕ → ℝ) :
    (∑' b : ℕ, if 1 ≤ b then F (b - 1) else 0) = ∑' n : ℕ, F n := by
  apply tsum_eq_tsum_of_ne_zero_bij
    (fun p : Function.support (fun n : ℕ => F n) => (p : ℕ) + 1)
  · intro ⟨a, _⟩ ⟨b, _⟩ h
    have h2 : a + 1 = b + 1 := h
    have hab : a = b := by omega
    exact Subtype.ext hab
  · intro b hb
    have hb1 : 1 ≤ b := by
      by_contra hcon
      exact hb (by simp [hcon])
    refine ⟨⟨b - 1, ?_⟩, Nat.sub_add_cancel hb1⟩
    intro hF0
    apply hb
    show (if 1 ≤ b then F (b - 1) else 0) = 0
    rw [if_pos hb1]
    exact hF0
  · intro ⟨n, _⟩
    show (if 1 ≤ n + 1 then F (n + 1 - 1) else 0) = F n
    rw [if_pos (by omega : 1 ≤ n + 1)]
    simp

lemma summable_geomQ_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 4/3) :
    Summable (fun b : ℕ => geomQ b * r ^ b) := by
  have hnorm : ‖(3/4 : ℝ) * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (3/4 : ℝ) * r < (3/4) * (4/3) := mul_lt_mul_of_pos_left hr1 (by norm_num)
      _ = 1 := by norm_num
  have hshift : Summable (fun n : ℕ => geomQ (n + 1) * r ^ (n + 1)) := by
    have heq : (fun n : ℕ => geomQ (n + 1) * r ^ (n + 1))
        = fun n : ℕ => ((1/4 : ℝ) * r) * ((3/4 : ℝ) * r) ^ n := by
      funext n
      have h1 : geomQ (n + 1) = (1/4) * (3/4) ^ n := by
        unfold geomQ
        rw [if_pos (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega]
      rw [h1, pow_succ, mul_pow]
      ring
    rw [heq]
    have hgeo : Summable (fun n : ℕ => ((3/4 : ℝ) * r) ^ n) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hnorm
      simpa using h
    exact hgeo.mul_left _
  exact (summable_nat_add_iff 1).mp hshift

/-- Exact MGF of Geom(1/4): `∑' b, geomQ b * r^b = (r/4)/(1 - 3r/4)`. -/
lemma tsum_geomQ_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 4/3) :
    (∑' b : ℕ, geomQ b * r ^ b) = (1/4) * r / (1 - (3/4) * r) := by
  have hnorm : ‖(3/4 : ℝ) * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (3/4 : ℝ) * r < (3/4) * (4/3) := mul_lt_mul_of_pos_left hr1 (by norm_num)
      _ = 1 := by norm_num
  have heq : (fun b : ℕ => geomQ b * r ^ b)
      = fun b : ℕ => if 1 ≤ b then ((1/4 : ℝ) * r) * ((3/4 : ℝ) * r) ^ (b - 1) else 0 := by
    funext b
    by_cases hb : 1 ≤ b
    · rw [if_pos hb]
      have h1 : geomQ b = (1/4) * (3/4) ^ (b - 1) := by
        unfold geomQ; rw [if_pos hb]
      have hrw : r ^ b = r * r ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      rw [h1, hrw, mul_pow]
      ring
    · rw [if_neg hb]
      unfold geomQ
      rw [if_neg hb]
      simp
  rw [heq, tsum_shift_one_add (fun n : ℕ => ((1/4 : ℝ) * r) * ((3/4 : ℝ) * r) ^ n),
    tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm,
    div_eq_mul_inv ((1/4 : ℝ) * r) (1 - (3/4) * r)]

lemma summable_geomQ : Summable geomQ := by
  have h := summable_geomQ_r 1 (by norm_num) (by norm_num)
  simpa using h

lemma tsum_geomQ : (∑' b : ℕ, geomQ b) = 1 := by
  have h := tsum_geomQ_r 1 (by norm_num) (by norm_num)
  rw [show (∑' b : ℕ, geomQ b * (1:ℝ) ^ b) = ∑' b : ℕ, geomQ b from by simp] at h
  rw [h]
  norm_num

lemma summable_b_geomQ : Summable (fun b : ℕ => (b : ℝ) * geomQ b) := by
  have hnorm : ‖(3/4 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * geomQ (n + 1)) := by
    have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * geomQ (n + 1))
        = fun n : ℕ => (1/4) * (((n : ℝ) * (3/4) ^ n) + (3/4) ^ n) := by
      funext n
      have h1 : geomQ (n + 1) = (1/4) * (3/4) ^ n := by
        unfold geomQ
        rw [if_pos (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega]
      rw [h1]
      push_cast
      ring
    rw [heq]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have h1' : Summable (fun n : ℕ => (n : ℝ) * (3/4) ^ n) := by
      simpa using h1
    have h0 : Summable (fun n : ℕ => (3/4 : ℝ) ^ n) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hnorm
      simpa using h
    exact ((h1'.add h0).mul_left (1/4))
  exact (summable_nat_add_iff 1).mp hshift

/-- The Geom(1/4) mean is `4`. -/
lemma tsum_b_geomQ : (∑' b : ℕ, (b : ℝ) * geomQ b) = 4 := by
  have hnorm : ‖(3/4 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num
  have heq : (fun b : ℕ => (b : ℝ) * geomQ b)
      = fun b : ℕ => if 1 ≤ b then (1/4 : ℝ) * ((((b - 1 : ℕ)) : ℝ) + 1) * (3/4) ^ (b - 1)
        else 0 := by
    funext b
    by_cases hb : 1 ≤ b
    · rw [if_pos hb]
      have h1 : geomQ b = (1/4) * (3/4) ^ (b - 1) := by
        unfold geomQ; rw [if_pos hb]
      rw [h1]
      have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub hb
      rw [hcast]
      ring
    · rw [if_neg hb]
      unfold geomQ; rw [if_neg hb]; simp
  rw [heq, tsum_shift_one_add (fun n : ℕ => (1/4 : ℝ) * ((((n : ℕ)) : ℝ) + 1) * (3/4) ^ n)]
  have hchoose : (∑' n : ℕ, ((n : ℝ) + 1) * (3/4) ^ n) = 1 / (1 - (3/4 : ℝ)) ^ 2 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    simpa [Nat.choose_one_right] using h
  have hsum : (∑' n : ℕ, (1/4 : ℝ) * ((((n : ℕ)) : ℝ) + 1) * (3/4) ^ n)
      = (1/4) * (∑' n : ℕ, ((n : ℝ) + 1) * (3/4) ^ n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  rw [hsum, hchoose]
  norm_num

/-- Exact quadratic geometric series: `∑' n, (n+1)² x^n = 2/(1-x)³ - 1/(1-x)²`. -/
lemma tsum_succ_sq_geom (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * x ^ n) = 2 / (1 - x) ^ 3 - 1 / (1 - x) ^ 2 := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have h2 : (∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n) = 2 / (1 - x) ^ 3 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hnorm
    have h2' : (∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n)
        = 2 * ∑' n : ℕ, ((n + 2 : ℕ).choose 2 : ℝ) * x ^ n := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← two_mul_choose_two n]
      ring
    rw [h2', h]
    ring
  have h1 : (∑' n : ℕ, ((n : ℝ) + 1) * x ^ n) = 1 / (1 - x) ^ 2 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    simpa [Nat.choose_one_right] using h
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n) := by
    have h2s := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hnorm
    have h1s := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have h0s : Summable (fun n : ℕ => x ^ n) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hnorm
      simpa using h
    have heq : (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n)
        = fun n : ℕ => ((n : ℝ) ^ 2 * x ^ n + 3 * ((n : ℝ) ^ 1 * x ^ n) + 2 * x ^ n) := by
      funext n; rw [pow_one]; ring
    rw [heq]
    exact ((h2s.add (h1s.mul_left 3)).add (h0s.mul_left 2))
  have hsum1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) := by
    have h1s := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have h0s : Summable (fun n : ℕ => x ^ n) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hnorm
      simpa using h
    have heq : (fun n : ℕ => ((n : ℝ) + 1) * x ^ n)
        = fun n : ℕ => ((n : ℝ) ^ 1 * x ^ n + x ^ n) := by
      funext n; rw [pow_one]; ring
    rw [heq]
    exact h1s.add h0s
  have hdecomp : (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * x ^ n)
      = fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n - ((n : ℝ) + 1) * x ^ n := by
    funext n; ring
  rw [hdecomp, hsum2.tsum_sub hsum1, h2, h1]

lemma summable_b2_geomQ_rho :
    Summable (fun b : ℕ => (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b) := by
  have hx : (3/4 : ℝ) * Real.exp (1/4 : ℝ) < 1 := by
    have h := exp_quarter_le; linarith
  have hnorm : ‖(3/4 : ℝ) * Real.exp (1/4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hx
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * geomQ (n + 1)
      * (Real.exp (1/4 : ℝ)) ^ (n + 1)) := by
    have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * geomQ (n + 1)
        * (Real.exp (1/4 : ℝ)) ^ (n + 1))
        = fun n : ℕ => (Real.exp (1/4 : ℝ) / 4) * ((((n : ℝ) + 1) ^ 2)
          * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n) := by
      funext n
      have h1 : geomQ (n + 1) = (1/4) * (3/4) ^ n := by
        unfold geomQ
        rw [if_pos (by omega : 1 ≤ n + 1), show n + 1 - 1 = n by omega]
      rw [h1, pow_succ]
      push_cast
      rw [mul_pow]
      ring
    rw [heq]
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hnorm
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    have h0 : Summable (fun n : ℕ => ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n) := by
      have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hnorm
      simpa using h
    have hsq : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2
        * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n) := by
      have heq2 : (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n)
          = fun n : ℕ => ((n : ℝ) ^ 2 * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n
            + 2 * ((n : ℝ) ^ 1 * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n)
            + ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n) := by
        funext n; rw [pow_one]; ring
      rw [heq2]
      exact ((h2.add (h1.mul_left 2)).add h0)
    exact hsq.mul_left _
  exact (summable_nat_add_iff 1).mp hshift

/-- Exact tilted second moment of Geom(1/4) at `ρ = e^{1/4}`. -/
lemma tsum_b2_geomQ_rho :
    (∑' b : ℕ, (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b)
      = (Real.exp (1/4 : ℝ) / 4) * (2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3
          - 1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2) := by
  have hρ : (0:ℝ) < Real.exp (1/4 : ℝ) := Real.exp_pos _
  have hx : (3/4 : ℝ) * Real.exp (1/4 : ℝ) < 1 := by
    have h := exp_quarter_le; linarith
  have hx0 : (0:ℝ) < (3/4) * Real.exp (1/4 : ℝ) := by positivity
  have heq : (fun b : ℕ => (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b)
      = fun b : ℕ => if 1 ≤ b then (((((b - 1 : ℕ)) : ℝ) + 1) ^ 2 * (Real.exp (1/4 : ℝ) / 4)
          * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ (b - 1)) else 0 := by
    funext b
    by_cases hb : 1 ≤ b
    · rw [if_pos hb]
      have h1 : geomQ b = (1/4) * (3/4) ^ (b - 1) := by
        unfold geomQ; rw [if_pos hb]
      have hrw : (Real.exp (1/4 : ℝ)) ^ b
          = Real.exp (1/4 : ℝ) * (Real.exp (1/4 : ℝ)) ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      rw [h1, hrw, mul_pow]
      have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub hb
      rw [hcast]
      ring
    · rw [if_neg hb]
      unfold geomQ; rw [if_neg hb]; simp
  rw [heq, tsum_shift_one_add (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (Real.exp (1/4 : ℝ) / 4)
    * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n)]
  have hsq := tsum_succ_sq_geom ((3/4) * Real.exp (1/4 : ℝ)) hx0 hx
  have hmass : (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (Real.exp (1/4 : ℝ) / 4)
        * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n)
      = (Real.exp (1/4 : ℝ) / 4) * (∑' n : ℕ, ((n : ℝ) + 1) ^ 2
          * ((3/4 : ℝ) * Real.exp (1/4 : ℝ)) ^ n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  rw [hmass, hsq]

/-- The tilted second moment of Geom(1/4) is at most `50000`. -/
lemma tsum_b2_geomQ_rho_le :
    (∑' b : ℕ, (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b) ≤ 50000 := by
  rw [tsum_b2_geomQ_rho]
  have hρ : Real.exp (1/4 : ℝ) ≤ 13/10 := exp_quarter_le
  have hx : (3/4 : ℝ) * Real.exp (1/4 : ℝ) ≤ 39/40 := by linarith
  have h1x : (1/40 : ℝ) ≤ 1 - (3/4) * Real.exp (1/4 : ℝ) := by linarith
  have hpos : (0:ℝ) < 1 - (3/4) * Real.exp (1/4 : ℝ) := by linarith
  have hc0 : (0:ℝ) ≤ 2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3
      - 1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 := by
    have hle : 1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2
        ≤ 2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1:ℝ) * (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3
          = (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2
              * (1 - (3/4) * Real.exp (1/4 : ℝ)) := by ring
        _ ≤ (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hx0 : (0:ℝ) ≤ (3/4) * Real.exp (1/4 : ℝ) := by positivity
            linarith
        _ = (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 := by ring
        _ ≤ 2 * (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 := by
            have h1x2 : (0:ℝ) ≤ (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 := by positivity
            linarith
    linarith [hle]
  have hb : 2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3
      - 1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 ≤ 2 * (40:ℝ)^3 := by
    have h2 : (1:ℝ) / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3 ≤ 40^3 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3)]
      have hcube : ((1/40 : ℝ)) ^ 3 ≤ (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) h1x 3
      have hmul := mul_le_mul_of_nonneg_left hcube (show (0:ℝ) ≤ (40:ℝ)^3 by positivity)
      rw [show (40:ℝ)^3 * (1/40)^3 = 1 by norm_num] at hmul
      exact hmul
    have h1 : 2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3 ≤ 2 * (40:ℝ)^3 := by
      calc 2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3
          = 2 * (1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ 2 * 40^3 := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h2nn : (0:ℝ) ≤ 1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2 := by positivity
    linarith [h1, h2nn]
  calc (Real.exp (1/4 : ℝ) / 4) * (2 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 3
        - 1 / (1 - (3/4) * Real.exp (1/4 : ℝ)) ^ 2)
      ≤ (13/10 / 4) * (2 * (40:ℝ)^3) :=
        mul_le_mul (by linarith [Real.exp_pos (1/4 : ℝ)]) hb hc0 (by norm_num)
    _ = 41600 := by norm_num
    _ ≤ 50000 := by norm_num

/-! ### Tilting Geom(1/4).

Mirror of the τB tilting section: the MGF `M(θ) = (e^θ/4)/(1 - 3e^θ/4)`,
defined for `θ < log(4/3)` (note `log(4/3) > 1/4` since `e^{1/4} ≤ 13/10 < 4/3`),
and the tilt identity for `geomQ` fibers.
-/

/-- The Geom(1/4) moment-generating function, in closed form. -/
noncomputable def geomQ_mgf (θ : ℝ) : ℝ :=
  (1/4) * Real.exp θ / (1 - (3/4) * Real.exp θ)

lemma geomQ_mgf_eq (θ : ℝ) (hθ : θ < Real.log (4/3)) :
    (∑' b : ℕ, geomQ b * (Real.exp θ) ^ b) = geomQ_mgf θ := by
  have hexp : 0 < Real.exp θ := Real.exp_pos θ
  have hexp2 : Real.exp θ < 4/3 := by
    rw [← Real.exp_log (show (0:ℝ) < 4/3 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  exact tsum_geomQ_r (Real.exp θ) hexp hexp2

lemma geomQ_mgf_pos (θ : ℝ) (hθ : θ < Real.log (4/3)) : 0 < geomQ_mgf θ := by
  rw [← geomQ_mgf_eq θ hθ]
  have hexp2 : Real.exp θ < 4/3 := by
    rw [← Real.exp_log (show (0:ℝ) < 4/3 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum := summable_geomQ_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have h1 : geomQ 1 * (Real.exp θ) ^ 1 ≤ ∑' b : ℕ, geomQ b * (Real.exp θ) ^ b := by
    apply hsum.le_tsum 1
    intro j _
    exact mul_nonneg (geomQ_nonneg j) (by positivity)
  have h1pos : 0 < geomQ 1 * (Real.exp θ) ^ 1 := by
    rw [geomQ_one]
    positivity
  linarith [h1, h1pos]

/-- The exponentially tilted Geom(1/4). -/
noncomputable def geomQ_tilt (θ : ℝ) (b : ℕ) : ℝ :=
  geomQ b * Real.exp (θ * (b : ℝ)) / geomQ_mgf θ

lemma geomQ_tilt_nonneg (θ : ℝ) (hθ : θ < Real.log (4/3)) (b : ℕ) :
    0 ≤ geomQ_tilt θ b := by
  unfold geomQ_tilt
  apply div_nonneg _ (le_of_lt (geomQ_mgf_pos θ hθ))
  exact mul_nonneg (geomQ_nonneg b) (Real.exp_nonneg _)

lemma geomQ_tilt_zero (θ : ℝ) (hθ : θ < Real.log (4/3)) : geomQ_tilt θ 0 = 0 := by
  unfold geomQ_tilt
  rw [geomQ_zero]
  simp

lemma summable_geomQ_tilt (θ : ℝ) (hθ : θ < Real.log (4/3)) :
    Summable (geomQ_tilt θ) := by
  have hexp2 : Real.exp θ < 4/3 := by
    rw [← Real.exp_log (show (0:ℝ) < 4/3 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum : Summable (fun b : ℕ => geomQ b * (Real.exp θ) ^ b) :=
    summable_geomQ_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have heq : geomQ_tilt θ = fun b : ℕ => (geomQ b * (Real.exp θ) ^ b) / geomQ_mgf θ := by
    funext b
    unfold geomQ_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  rw [heq]
  exact hsum.div_const _

lemma tsum_geomQ_tilt (θ : ℝ) (hθ : θ < Real.log (4/3)) :
    (∑' b : ℕ, geomQ_tilt θ b) = 1 := by
  have hM : geomQ_mgf θ ≠ 0 := ne_of_gt (geomQ_mgf_pos θ hθ)
  have hexp2 : Real.exp θ < 4/3 := by
    rw [← Real.exp_log (show (0:ℝ) < 4/3 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum : Summable (fun b : ℕ => geomQ b * (Real.exp θ) ^ b) :=
    summable_geomQ_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have heq : geomQ_tilt θ = fun b : ℕ => (geomQ b * (Real.exp θ) ^ b) / geomQ_mgf θ := by
    funext b
    unfold geomQ_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  have heq2 : (fun b : ℕ => geomQ b * (Real.exp θ) ^ b / geomQ_mgf θ)
      = fun b : ℕ => (geomQ_mgf θ)⁻¹ * (geomQ b * (Real.exp θ) ^ b) := by
    funext b; rw [div_eq_inv_mul]
  rw [heq, heq2, hsum.tsum_mul_left, geomQ_mgf_eq θ hθ, inv_mul_cancel₀ hM]

/-- Exponential tilting identity for Geom(1/4) fibers. -/
lemma geomQ_tilt_identity (θ : ℝ) (hθ : θ < Real.log (4/3)) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT geomQ n u
        = Real.exp (-θ * (u:ℝ)) * (geomQ_mgf θ) ^ n * fiberT (geomQ_tilt θ) n u := by
  have hM : geomQ_mgf θ ≠ 0 := ne_of_gt (geomQ_mgf_pos θ hθ)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u
    rw [fiberT_one, fiberT_one]
    show geomQ u = Real.exp (-θ * (u:ℝ)) * (geomQ_mgf θ) ^ 1 * geomQ_tilt θ u
    have hexp : Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (u:ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [pow_one]
    calc geomQ u = Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (u:ℝ)) * geomQ u := by
            rw [hexp]; simp
      _ = Real.exp (-θ * (u:ℝ)) * (geomQ_mgf θ) * geomQ_tilt θ u := by
            unfold geomQ_tilt
            rw [mul_assoc (Real.exp (-θ * (u:ℝ))) (geomQ_mgf θ)
              (geomQ u * Real.exp (θ * (u:ℝ)) / geomQ_mgf θ), mul_div_cancel₀ _ hM]
            ring
  | succ n hn ih =>
    intro u
    rw [fiberT_cons_sub geomQ summable_geomQ geomQ_nonneg geomQ_zero hn u,
      fiberT_cons_sub (geomQ_tilt θ) (summable_geomQ_tilt θ hθ) (geomQ_tilt_nonneg θ hθ)
        (geomQ_tilt_zero θ hθ) hn u]
    have hsum1 : Summable (fun b : ℕ => geomQ b * fiberT geomQ n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := geomQ)
      · intro b
        exact mul_nonneg (geomQ_nonneg b) (fiberT_nonneg geomQ geomQ_nonneg n (u - b))
      · intro b
        calc geomQ b * fiberT geomQ n (u - b) ≤ geomQ b * 1 :=
              mul_le_mul_of_nonneg_left
                (fiberT_le_one geomQ geomQ_nonneg summable_geomQ tsum_geomQ n (u - b))
                (geomQ_nonneg b)
          _ = geomQ b := mul_one _
      · exact summable_geomQ
    have hsum2 : Summable (fun b : ℕ => geomQ_tilt θ b * fiberT (geomQ_tilt θ) n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := geomQ_tilt θ)
      · intro b
        exact mul_nonneg (geomQ_tilt_nonneg θ hθ b)
          (fiberT_nonneg (geomQ_tilt θ) (geomQ_tilt_nonneg θ hθ) n (u - b))
      · intro b
        calc geomQ_tilt θ b * fiberT (geomQ_tilt θ) n (u - b) ≤ geomQ_tilt θ b * 1 :=
              mul_le_mul_of_nonneg_left
                (fiberT_le_one (geomQ_tilt θ) (geomQ_tilt_nonneg θ hθ)
                  (summable_geomQ_tilt θ hθ) (tsum_geomQ_tilt θ hθ) n (u - b))
                (geomQ_tilt_nonneg θ hθ b)
          _ = geomQ_tilt θ b := mul_one _
      · exact summable_geomQ_tilt θ hθ
    have hpt : ∀ b : ℕ, geomQ b * fiberT geomQ n (u - b)
        = Real.exp (-θ * (u:ℝ)) * (geomQ_mgf θ) ^ (n + 1)
          * (geomQ_tilt θ b * fiberT (geomQ_tilt θ) n (u - b)) := by
      intro b
      by_cases hle : b ≤ u
      · have hcast : ((u - b : ℕ) : ℝ) = (u:ℝ) - (b:ℝ) := Nat.cast_sub hle
        have hih := ih (u - b)
        rw [hcast] at hih
        have hexp1 : Real.exp (-θ * ((u:ℝ) - (b:ℝ)))
            = Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (b:ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have htilt : geomQ b * Real.exp (θ * (b:ℝ)) = geomQ_mgf θ * geomQ_tilt θ b := by
          unfold geomQ_tilt
          rw [mul_div_cancel₀ _ hM]
        calc geomQ b * fiberT geomQ n (u - b)
            = geomQ b * (Real.exp (-θ * ((u:ℝ) - (b:ℝ))) * (geomQ_mgf θ) ^ n
                * fiberT (geomQ_tilt θ) n (u - b)) := by rw [hih]
          _ = Real.exp (-θ * (u:ℝ)) * (geomQ b * Real.exp (θ * (b:ℝ))) * (geomQ_mgf θ) ^ n
                * fiberT (geomQ_tilt θ) n (u - b) := by
              rw [hexp1]; ring
          _ = Real.exp (-θ * (u:ℝ)) * (geomQ_mgf θ * geomQ_tilt θ b) * (geomQ_mgf θ) ^ n
                * fiberT (geomQ_tilt θ) n (u - b) := by rw [htilt]
          _ = Real.exp (-θ * (u:ℝ)) * (geomQ_mgf θ) ^ (n + 1)
                * (geomQ_tilt θ b * fiberT (geomQ_tilt θ) n (u - b)) := by
              rw [pow_succ]; ring
      · have hub : u - b = 0 := by omega
        rw [hub, fiberT_zero_sum geomQ geomQ_zero hn,
          fiberT_zero_sum (geomQ_tilt θ) (geomQ_tilt_zero θ hθ) hn]
        simp
    rw [tsum_congr hpt]
    exact hsum2.tsum_mul_left _

/-! ### The tilted peak for Geom(1/4): the `{1,2}` Bernoulli component.

The tilted Geom(1/4) has a Bernoulli component on `{1,2}` with success
probability `aQθ = 1 / (1 + (3/4) e^θ)` (≈ 4/7 at θ = 0), so the general-`a`
binomial peak applies. This section mirrors the `{2,4}` `bern` section.
-/

/-- Bernoulli law on `{1, 2}`: mass `a` at 1, `1 - a` at 2. -/
noncomputable def bern12 (a : ℝ) (b : ℕ) : ℝ :=
  if b = 1 then a else if b = 2 then 1 - a else 0

lemma bern12_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (b : ℕ) : 0 ≤ bern12 a b := by
  unfold bern12
  split_ifs <;> linarith

lemma summable_bern12 (a : ℝ) : Summable (bern12 a) := by
  have h : bern12 a = fun b : ℕ => a * (if b = 1 then (1 : ℝ) else 0)
      + (1 - a) * (if b = 2 then (1 : ℝ) else 0) := by
    funext b
    unfold bern12
    by_cases h1 : b = 1 <;> by_cases h2 : b = 2 <;> simp [h1, h2]
  rw [h]
  exact Summable.add ((summable_ite_single 1).mul_left _)
    ((summable_ite_single 2).mul_left _)

/-- A tsum against `bern12` collapses to the two supporting points. -/
lemma bern12_tsum_collapse (a : ℝ) (F : ℕ → ℝ) :
    (∑' b : ℕ, bern12 a b * F b) = a * F 1 + (1 - a) * F 2 := by
  calc (∑' b : ℕ, bern12 a b * F b)
      = ∑ b ∈ ({1, 2} : Finset ℕ), bern12 a b * F b := by
        apply tsum_eq_sum
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        unfold bern12
        rw [if_neg (by omega : ¬ b = 1), if_neg (by omega : ¬ b = 2)]
        simp
    _ = a * F 1 + (1 - a) * F 2 := by
        rw [Finset.sum_insert (by simp), Finset.sum_singleton]
        simp [bern12]

/-- A `bern12` fiber vanishes below the minimum sum `g`. -/
lemma bern12_fiber_eq_zero_of_lt (a : ℝ) (g s : ℕ) (h : s < g) :
    fiberT (bern12 a) g s = 0 := by
  show (∑' bs : List ℕ, if bs.length = g ∧ bs.sum = s then (bs.map (bern12 a)).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = g ∧ bs.sum = s then (bs.map (bern12 a)).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = g ∧ bs.sum = s
    · have hex : ∃ x ∈ bs, x < 1 := by
        by_contra hcon
        push_neg at hcon
        have hsum : bs.length * 1 ≤ bs.sum := by
          have h := List.sum_le_sum (l := bs) (f := fun _ => 1) (g := fun x => x)
            (fun x hx => hcon x hx)
          simpa using h
        omega
      obtain ⟨x, hxmem, hxlt⟩ := hex
      have h0 : bern12 a x = 0 := by
        unfold bern12
        rw [if_neg (by omega : ¬ x = 1), if_neg (by omega : ¬ x = 2)]
      have h0mem : (0 : ℝ) ∈ bs.map (bern12 a) := List.mem_map.mpr ⟨x, hxmem, h0⟩
      rw [ite_eq_left hcond, List.prod_eq_zero_iff.mpr h0mem]
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- A `bern12` fiber vanishes above the maximum sum `2g`. -/
lemma bern12_fiber_eq_zero_of_gt (a : ℝ) (g s : ℕ) (h : 2 * g < s) :
    fiberT (bern12 a) g s = 0 := by
  show (∑' bs : List ℕ, if bs.length = g ∧ bs.sum = s then (bs.map (bern12 a)).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = g ∧ bs.sum = s then (bs.map (bern12 a)).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = g ∧ bs.sum = s
    · have hex : ∃ x ∈ bs, 2 < x := by
        by_contra hcon
        push_neg at hcon
        have hsum : bs.sum ≤ bs.length * 2 := by
          have h := List.sum_le_sum (l := bs) (f := fun x => x) (g := fun _ => 2)
            (fun x hx => hcon x hx)
          simpa using h
        omega
      obtain ⟨x, hxmem, hxlt⟩ := hex
      have h0 : bern12 a x = 0 := by
        unfold bern12
        rw [if_neg (by omega : ¬ x = 1), if_neg (by omega : ¬ x = 2)]
      have h0mem : (0 : ℝ) ∈ bs.map (bern12 a) := List.mem_map.mpr ⟨x, hxmem, h0⟩
      rw [ite_eq_left hcond, List.prod_eq_zero_iff.mpr h0mem]
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- Exact fiber formula for the `{1,2}` Bernoulli component: `k` entries equal
to 2 among `g` entries, the rest equal to 1. -/
lemma bern12_fiber (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (g k : ℕ) (hk : k ≤ g) :
    fiberT (bern12 a) g (g + k)
      = (Nat.choose g k : ℝ) * a ^ (g - k) * (1 - a) ^ k := by
  have hbern0 : bern12 a 0 = 0 := by unfold bern12; simp
  induction g generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    show fiberT (bern12 a) 0 (0 + 0) = _
    rw [fiberT_zero]
    simp
  | succ g ih =>
    by_cases hg0 : g = 0
    · subst hg0
      rw [fiberT_one]
      interval_cases k <;> simp [bern12]
    · have hcons := fiberT_cons_sub (bern12 a) (summable_bern12 a) (bern12_nonneg a ha0 ha1)
        hbern0 (m := g) (by omega) ((g + 1) + k)
      rw [hcons, bern12_tsum_collapse]
      have e1 : (g + 1) + k - 1 = g + k := by omega
      rw [e1]
      by_cases hk0 : k = 0
      · subst hk0
        have h2 : (g + 1) + 0 - 2 = g - 1 := by omega
        rw [h2, bern12_fiber_eq_zero_of_lt a g (g - 1) (by omega), ih 0 (by omega)]
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
          mul_zero, add_zero]
        rw [pow_succ]
        ring
      · by_cases hkg : k = g + 1
        · subst hkg
          have h3 : (g + 1) + (g + 1) - 2 = g + g := by omega
          rw [h3, bern12_fiber_eq_zero_of_gt a g (g + (g + 1)) (by omega),
            ih g (by omega)]
          simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
            mul_zero, add_zero]
          rw [pow_succ]
          ring
        · have hk' : k ≤ g := by omega
          have e2 : (g + 1) + k - 2 = g + (k - 1) := by omega
          rw [e2, ih k hk', ih (k - 1) (by omega)]
          have hPascal : (Nat.choose (g + 1) k : ℝ)
              = (Nat.choose g k : ℝ) + (Nat.choose g (k - 1) : ℝ) := by
            have h := Nat.choose_succ_succ g (k - 1)
            have hk1 : (k - 1).succ = k := by omega
            rw [hk1] at h
            have h' : (Nat.choose (g + 1) k : ℝ)
                = (Nat.choose g (k - 1) : ℝ) + (Nat.choose g k : ℝ) := by exact_mod_cast h
            rw [h', add_comm]
          rw [hPascal]
          have hexp1 : g - (k - 1) = (g - k) + 1 := by omega
          have hexp2 : (g + 1) - k = (g - k) + 1 := by omega
          rw [hexp1, hexp2, pow_succ]
          have hkey : (1 - a) ^ k = (1 - a) ^ (k - 1) * (1 - a) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [hkey]
          ring

/-- A list with all entries in `{1, 2}` has sum `length + (# of 2s)`. -/
lemma bern12_sum_form (bs : List ℕ) (h : ∀ x ∈ bs, x = 1 ∨ x = 2) :
    ∃ m, m ≤ bs.length ∧ bs.sum = bs.length + m := by
  induction bs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    have hx : x = 1 ∨ x = 2 := h x (by simp)
    obtain ⟨m, hm, hsum⟩ := ih (fun y hy => h y (by simp [hy]))
    cases hx with
    | inl hx1 =>
      refine ⟨m, Nat.le_succ_of_le hm, ?_⟩
      simp only [List.sum_cons, List.length_cons]
      rw [hx1]
      omega
    | inr hx2 =>
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
      simp only [List.sum_cons, List.length_cons]
      rw [hx2]
      omega

/-- A `bern12` fiber vanishes unless the sum has the form `k + m`. -/
lemma bern12_fiber_eq_zero (a : ℝ) (k t : ℕ) (h : ¬∃ m, m ≤ k ∧ t = k + m) :
    fiberT (bern12 a) k t = 0 := by
  show (∑' bs : List ℕ, if bs.length = k ∧ bs.sum = t then (bs.map (bern12 a)).prod else 0) = 0
  have hfun : (fun bs : List ℕ => if bs.length = k ∧ bs.sum = t then (bs.map (bern12 a)).prod else 0)
      = fun _ => 0 := by
    funext bs
    by_cases hcond : bs.length = k ∧ bs.sum = t
    · rw [ite_eq_left hcond]
      by_contra hprod
      have hne : ∀ x ∈ bs, bern12 a x ≠ 0 := by
        intro x hx h0
        apply hprod
        exact List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨x, hx, h0⟩)
      have hall : ∀ x ∈ bs, x = 1 ∨ x = 2 := by
        intro x hx
        by_contra hcon
        apply hne x hx
        unfold bern12
        push_neg at hcon
        rw [if_neg hcon.1, if_neg hcon.2]
      obtain ⟨m, hm, hsum⟩ := bern12_sum_form bs hall
      apply h
      rw [hcond.1] at hm
      rw [hcond.1, hcond.2] at hsum
      exact ⟨m, hm, hsum⟩
    · rw [ite_eq_right hcond]
  rw [hfun, tsum_zero]

/-- Peak bound for the `{1,2}` Bernoulli fiber, from the general-`a` binomial peak. -/
lemma bern12_peak (a : ℝ) (ha10 : (1 : ℝ) / 10 ≤ a) (ha90 : a ≤ 9 / 10) (k t : ℕ) :
    fiberT (bern12 a) k t ≤ 500 / Real.sqrt ((k : ℝ) + 1) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1 : a < 1 := by linarith
  by_cases ht : ∃ m, m ≤ k ∧ t = k + m
  · obtain ⟨m, hm, rfl⟩ := ht
    rw [bern12_fiber a (by linarith) (by linarith) k m hm]
    have h := binom_gen_peak k a ha10 ha90 (k - m) (by omega)
    have hC : (Nat.choose k (k - m) : ℝ) = (Nat.choose k m : ℝ) := by
      have h' : Nat.choose k (k - m) = Nat.choose k m := by
        have h1 := Nat.choose_symm (show k - m ≤ k by omega)
        have h2 : k - (k - m) = m := by omega
        rw [h2] at h1
        exact h1.symm
      exact_mod_cast h'
    have h2 : k - (k - m) = m := by omega
    rw [hC, h2] at h
    exact h
  · rw [bern12_fiber_eq_zero a k t ht]
    positivity

lemma bern12_zero (a : ℝ) : bern12 a 0 = 0 := by simp [bern12]

lemma tsum_bern12 (a : ℝ) : (∑' b : ℕ, bern12 a b) = 1 := by
  rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ)) (by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [bern12, hb.1, hb.2])]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : bern12 a 1 = a := by simp [bern12]
  have h2 : bern12 a 2 = 1 - a := by simp [bern12]
  rw [h1, h2]
  ring

/-! ### The tilted Geom(1/4) as a mixture.

`geomQ_tilt θ 1 + geomQ_tilt θ 2 = 1 - (9/16) e^{2θ} ≥ 1/16` for `|θ| ≤ 1/4`
(the identity is exact; the bound uses `e^{1/2} ≤ 5/3`), so the tilted law
is a mixture of `bern12 (aQθ θ)` with mass `pQθ θ ≥ 1/25` and a remainder.
-/

lemma exp_half_le_five_thirds : Real.exp (1/2 : ℝ) ≤ 5/3 := by
  have hle : Real.exp (1/2 : ℝ) ^ 2 ≤ (5/3 : ℝ) ^ 2 := by
    have h1 : Real.exp (1/2 : ℝ) ^ 2 = Real.exp (1:ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    have h2 : (5/3 : ℝ) ^ 2 = 25/9 := by norm_num
    rw [h2]
    linarith [Real.exp_one_lt_d9]
  exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 5/3) hle

lemma geomQ_tilt_one (θ : ℝ) : geomQ_tilt θ 1 = (1/4) * Real.exp θ / geomQ_mgf θ := by
  have h : θ * ((1 : ℕ) : ℝ) = θ := by push_cast; ring
  unfold geomQ_tilt
  rw [geomQ_one, h]

lemma geomQ_tilt_two (θ : ℝ) :
    geomQ_tilt θ 2 = (3/16) * Real.exp (2 * θ) / geomQ_mgf θ := by
  have h : θ * ((2 : ℕ) : ℝ) = 2 * θ := by push_cast; ring
  have h2 : geomQ 2 = 3/16 := by norm_num [geomQ]
  unfold geomQ_tilt
  rw [h2, h]

lemma geomQ_three : geomQ 3 = 9/64 := by norm_num [geomQ]

/-- The Bernoulli parameter of the tilted `{1,2}` component. -/
noncomputable def aQθ (θ : ℝ) : ℝ := geomQ_tilt θ 1 / (geomQ_tilt θ 1 + geomQ_tilt θ 2)

/-- The mass of the tilted `{1,2}` component. -/
noncomputable def pQθ (θ : ℝ) : ℝ := geomQ_tilt θ 1 + geomQ_tilt θ 2

lemma aQθ_form (θ : ℝ) (hθ : θ < Real.log (4/3)) :
    aQθ θ = 1 / (1 + (3/4) * Real.exp θ) := by
  have hM : geomQ_mgf θ ≠ 0 := ne_of_gt (geomQ_mgf_pos θ hθ)
  have hD : (1:ℝ) + (3/4) * Real.exp θ ≠ 0 := ne_of_gt (by positivity)
  have h22 : Real.exp (2 * θ) = (Real.exp θ) ^ 2 := by
    rw [show (2:ℝ) * θ = (2:ℕ) * θ by push_cast; ring, Real.exp_nat_mul]
  unfold aQθ
  rw [geomQ_tilt_one, geomQ_tilt_two, h22]
  field_simp
  ring

lemma exp_theta_bounds (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (10/13 : ℝ) ≤ Real.exp θ ∧ Real.exp θ ≤ 13/10 := by
  have h1 : Real.exp (-(1/4) : ℝ) ≤ Real.exp θ := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp θ ≤ Real.exp (1/4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (10/13 : ℝ) ≤ Real.exp (-(1/4) : ℝ) := by
    rw [Real.exp_neg, show (10/13 : ℝ) = 1 / (13/10) by norm_num, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) exp_quarter_le
  exact ⟨le_trans h3 h1, le_trans h2 exp_quarter_le⟩

lemma aQθ_bounds (θ : ℝ) (hθ : θ < Real.log (4/3)) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (40/79 : ℝ) ≤ aQθ θ ∧ aQθ θ ≤ 26/41 := by
  rw [aQθ_form θ hθ]
  obtain ⟨hlo, hhi⟩ := exp_theta_bounds θ hθ1 hθ2
  have hd : (0:ℝ) < 1 + (3/4) * Real.exp θ := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    have hle : (40/79 : ℝ) * (1 + (3/4) * Real.exp θ) ≤ (40/79) * (1 + (3/4) * (13/10)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    have hval : (40/79 : ℝ) * (1 + (3/4) * (13/10)) = 1 := by norm_num
    linarith
  · rw [div_le_iff₀ hd]
    have hle : (26/41 : ℝ) * (1 + (3/4) * (10/13)) ≤ (26/41) * (1 + (3/4) * Real.exp θ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    have hval : (26/41 : ℝ) * (1 + (3/4) * (10/13)) = 1 := by norm_num
    linarith

/-- Exact mass of the tilted `{1,2}` component: `1 - (9/16) e^{2θ}`. -/
lemma pQθ_form (θ : ℝ) (hθ : θ < Real.log (4/3)) :
    pQθ θ = 1 - (9/16) * Real.exp (2 * θ) := by
  have hM : geomQ_mgf θ ≠ 0 := ne_of_gt (geomQ_mgf_pos θ hθ)
  have hexp2 : Real.exp θ < 4/3 := by
    rw [← Real.exp_log (show (0:ℝ) < 4/3 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hden : (1:ℝ) - (3/4) * Real.exp θ ≠ 0 := ne_of_gt (by linarith)
  have h22 : Real.exp (2 * θ) = (Real.exp θ) ^ 2 := by
    rw [show (2:ℝ) * θ = (2:ℕ) * θ by push_cast; ring, Real.exp_nat_mul]
  unfold pQθ
  rw [geomQ_tilt_one, geomQ_tilt_two, h22]
  unfold geomQ_mgf
  field_simp
  ring

lemma pQθ_ge (θ : ℝ) (hθ : θ < Real.log (4/3)) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (1/25 : ℝ) ≤ pQθ θ := by
  rw [pQθ_form θ hθ]
  have h2 : Real.exp (2 * θ) ≤ 5/3 := by
    have h : Real.exp (2 * θ) ≤ Real.exp (1/2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans h exp_half_le_five_thirds
  have hle : (9/16 : ℝ) * Real.exp (2 * θ) ≤ (9/16) * (5/3) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hval : (1:ℝ) - (9/16) * (5/3) = 1/16 := by norm_num
  linarith

lemma geomQ_tilt_three_pos (θ : ℝ) (hθ : θ < Real.log (4/3)) : 0 < geomQ_tilt θ 3 := by
  unfold geomQ_tilt
  rw [geomQ_three]
  apply div_pos _ (geomQ_mgf_pos θ hθ)
  apply mul_pos (by norm_num)
  exact Real.exp_pos _

/-- The tilted `{1,2}` mass is strictly below 1 (there is mass at 3). -/
lemma pQθ_lt_one (θ : ℝ) (hθ : θ < Real.log (4/3)) : pQθ θ < 1 := by
  have h3 : 0 < geomQ_tilt θ 3 := geomQ_tilt_three_pos θ hθ
  have hfin : geomQ_tilt θ 1 + geomQ_tilt θ 2 + geomQ_tilt θ 3 ≤ 1 := by
    have hle := (summable_geomQ_tilt θ hθ).sum_le_tsum {1, 2, 3}
      (fun b _ => geomQ_tilt_nonneg θ hθ b)
    rw [tsum_geomQ_tilt θ hθ] at hle
    have hsum3 : (∑ b ∈ ({1, 2, 3} : Finset ℕ), geomQ_tilt θ b)
        = geomQ_tilt θ 1 + geomQ_tilt θ 2 + geomQ_tilt θ 3 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum3] at hle
    exact hle
  unfold pQθ
  linarith

/-- The remainder law in the tilted mixture. -/
noncomputable def tiltRestQ (θ : ℝ) (b : ℕ) : ℝ :=
  if b = 1 then 0 else if b = 2 then 0 else geomQ_tilt θ b / (1 - pQθ θ)

lemma tiltRestQ_eq (θ : ℝ) (b : ℕ) : tiltRestQ θ b
    = (if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b) * (1 - pQθ θ)⁻¹ := by
  unfold tiltRestQ
  split_ifs with hb1 hb2
  · simp
  · simp
  · rw [div_eq_mul_inv]

lemma tiltRestQ_nonneg (θ : ℝ) (hθ : θ < Real.log (4/3)) (b : ℕ) : 0 ≤ tiltRestQ θ b := by
  rw [tiltRestQ_eq]
  apply mul_nonneg _ (inv_nonneg.mpr (by have := pQθ_lt_one θ hθ; linarith))
  split_ifs
  · exact le_refl 0
  · exact le_refl 0
  · exact geomQ_tilt_nonneg θ hθ b

lemma tiltRestQ_zero (θ : ℝ) (hθ : θ < Real.log (4/3)) : tiltRestQ θ 0 = 0 := by
  unfold tiltRestQ
  rw [if_neg (by norm_num), if_neg (by norm_num), geomQ_tilt_zero θ hθ, zero_div]

lemma summable_tiltRestQ (θ : ℝ) (hθ : θ < Real.log (4/3)) : Summable (tiltRestQ θ) := by
  have hsum_g : Summable (fun b : ℕ => if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b) := by
    apply Summable.of_nonneg_of_le (f := geomQ_tilt θ)
    · intro b
      split_ifs
      · exact le_refl 0
      · exact le_refl 0
      · exact geomQ_tilt_nonneg θ hθ b
    · intro b
      split_ifs
      · exact geomQ_tilt_nonneg θ hθ b
      · exact geomQ_tilt_nonneg θ hθ b
      · exact le_refl _
    · exact summable_geomQ_tilt θ hθ
  have h2 : Summable (fun b : ℕ => (if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b) * (1 - pQθ θ)⁻¹) :=
    hsum_g.mul_right _
  exact h2.congr (fun b => (tiltRestQ_eq θ b).symm)

lemma tiltRestQ_tsum (θ : ℝ) (hθ : θ < Real.log (4/3)) : (∑' b : ℕ, tiltRestQ θ b) = 1 := by
  have hp0 : (0:ℝ) < 1 - pQθ θ := by have := pQθ_lt_one θ hθ; linarith
  have hdecomp : ∀ b : ℕ, geomQ_tilt θ b
      = (if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b)
        + (if b = 1 then geomQ_tilt θ 1 else 0) + (if b = 2 then geomQ_tilt θ 2 else 0) := by
    intro b
    by_cases hb1 : b = 1
    · simp [hb1]
    · by_cases hb2 : b = 2
      · simp [hb2]
      · simp [hb1, hb2]
  have hs1 : (∑' b : ℕ, (if b = 1 then geomQ_tilt θ 1 else (0:ℝ))) = geomQ_tilt θ 1 :=
    tsum_ite_eq 1 (fun _ => geomQ_tilt θ 1)
  have hs2 : (∑' b : ℕ, (if b = 2 then geomQ_tilt θ 2 else (0:ℝ))) = geomQ_tilt θ 2 :=
    tsum_ite_eq 2 (fun _ => geomQ_tilt θ 2)
  have hsum_g : Summable (fun b : ℕ => if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b) := by
    apply Summable.of_nonneg_of_le (f := geomQ_tilt θ)
    · intro b
      split_ifs
      · exact le_refl 0
      · exact le_refl 0
      · exact geomQ_tilt_nonneg θ hθ b
    · intro b
      split_ifs
      · exact geomQ_tilt_nonneg θ hθ b
      · exact geomQ_tilt_nonneg θ hθ b
      · exact le_refl _
    · exact summable_geomQ_tilt θ hθ
  have hsum_s1 : Summable (fun b : ℕ => (if b = 1 then geomQ_tilt θ 1 else (0:ℝ))) :=
    summable_of_ne_finset_zero (s := {1}) (by
      intro b hb
      rw [Finset.mem_singleton] at hb
      rw [if_neg hb])
  have hsum_s2 : Summable (fun b : ℕ => (if b = 2 then geomQ_tilt θ 2 else (0:ℝ))) :=
    summable_of_ne_finset_zero (s := {2}) (by
      intro b hb
      rw [Finset.mem_singleton] at hb
      rw [if_neg hb])
  have htot2 : (∑' b : ℕ, geomQ_tilt θ b)
      = (∑' b : ℕ, (if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b))
        + (∑' b : ℕ, (if b = 1 then geomQ_tilt θ 1 else (0:ℝ)))
        + (∑' b : ℕ, (if b = 2 then geomQ_tilt θ 2 else (0:ℝ))) := by
    rw [← Summable.tsum_add hsum_g hsum_s1, ← Summable.tsum_add (hsum_g.add hsum_s1) hsum_s2]
    exact tsum_congr hdecomp
  rw [tsum_geomQ_tilt θ hθ, hs1, hs2] at htot2
  have htot : (∑' b : ℕ, (if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b))
      = 1 - pQθ θ := by
    show (∑' b : ℕ, (if b = 1 then (0:ℝ) else if b = 2 then 0 else geomQ_tilt θ b))
      = 1 - (geomQ_tilt θ 1 + geomQ_tilt θ 2)
    linarith
  rw [tsum_congr (tiltRestQ_eq θ), tsum_mul_right, htot]
  exact mul_inv_cancel₀ (ne_of_gt hp0)

/-- The tilted Geom(1/4) is a mixture of a Bernoulli on `{1,2}` and the remainder. -/
lemma geomQ_tilt_mixture (θ : ℝ) (hθ : θ < Real.log (4/3)) (_hθ1 : -(1/4 : ℝ) ≤ θ) (_hθ2 : θ ≤ 1/4) (b : ℕ) :
    geomQ_tilt θ b = pQθ θ * bern12 (aQθ θ) b + (1 - pQθ θ) * tiltRestQ θ b := by
  have hsum : geomQ_tilt θ 1 + geomQ_tilt θ 2 ≠ 0 := by
    have h1 : 0 < geomQ_tilt θ 1 := by
      rw [geomQ_tilt_one]
      apply div_pos _ (geomQ_mgf_pos θ hθ)
      apply mul_pos (by norm_num)
      exact Real.exp_pos _
    have h2 : 0 ≤ geomQ_tilt θ 2 := geomQ_tilt_nonneg θ hθ 2
    exact ne_of_gt (by linarith)
  have h1p : (1:ℝ) - pQθ θ ≠ 0 := ne_of_gt (by have := pQθ_lt_one θ hθ; linarith)
  by_cases hb1 : b = 1
  · subst hb1
    have hbern : bern12 (aQθ θ) 1 = aQθ θ := by simp [bern12]
    have hrest : tiltRestQ θ 1 = 0 := by simp [tiltRestQ]
    rw [hbern, hrest, mul_zero, add_zero]
    have hpa : pQθ θ * aQθ θ = geomQ_tilt θ 1 := by
      unfold pQθ aQθ
      rw [← mul_div_assoc, div_eq_iff hsum]
      ring
    exact hpa.symm
  · by_cases hb2 : b = 2
    · subst hb2
      have hbern : bern12 (aQθ θ) 2 = 1 - aQθ θ := by simp [bern12]
      have hrest : tiltRestQ θ 2 = 0 := by simp [tiltRestQ]
      rw [hbern, hrest, mul_zero, add_zero]
      have hpa : pQθ θ * (1 - aQθ θ) = geomQ_tilt θ 2 := by
        have h1 : 1 - geomQ_tilt θ 1 / (geomQ_tilt θ 1 + geomQ_tilt θ 2)
            = geomQ_tilt θ 2 / (geomQ_tilt θ 1 + geomQ_tilt θ 2) := by
          rw [eq_div_iff hsum, sub_mul, one_mul, div_mul_cancel₀ _ hsum]
          ring
        unfold pQθ aQθ
        rw [h1, ← mul_div_assoc, div_eq_iff hsum]
        ring
      exact hpa.symm
    · have hbern : bern12 (aQθ θ) b = 0 := by simp [bern12, hb1, hb2]
      have hrest : tiltRestQ θ b = geomQ_tilt θ b / (1 - pQθ θ) := by simp [tiltRestQ, hb1, hb2]
      rw [hbern, hrest, mul_zero, zero_add, ← mul_div_assoc, eq_comm, div_eq_iff h1p]
      ring

/-- The tilted peak: the tilted Geom(1/4) fiber is at most `2500 / √(n+1)`. -/
lemma geomQ_tilted_peak (θ : ℝ) (hθ : θ < Real.log (4/3)) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT (geomQ_tilt θ) n u ≤ 2500 / Real.sqrt ((n:ℝ) + 1) := by
  have haQθ : (1/10 : ℝ) ≤ aQθ θ ∧ aQθ θ ≤ 9/10 := by
    obtain ⟨hlo, hhi⟩ := aQθ_bounds θ hθ hθ1 hθ2
    constructor <;> linarith
  have hpQθ0 : (0:ℝ) < pQθ θ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/25) (pQθ_ge θ hθ hθ1 hθ2)
  have hpQθ1 : pQθ θ ≤ 1 := le_of_lt (pQθ_lt_one θ hθ)
  intro n hn u
  have hfun : geomQ_tilt θ = fun b => pQθ θ * bern12 (aQθ θ) b + (1 - pQθ θ) * tiltRestQ θ b := by
    funext b
    exact geomQ_tilt_mixture θ hθ hθ1 hθ2 b
  rw [hfun]
  rw [fiberT_mixture (bern12 (aQθ θ)) (tiltRestQ θ) (summable_bern12 (aQθ θ))
    (bern12_nonneg (aQθ θ) (by linarith) (by linarith)) (bern12_zero (aQθ θ)) (tsum_bern12 (aQθ θ))
    (summable_tiltRestQ θ hθ) (tiltRestQ_nonneg θ hθ) (tiltRestQ_zero θ hθ) (tiltRestQ_tsum θ hθ)
    (pQθ θ) (le_of_lt hpQθ0) hpQθ1 n hn u]
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by
    have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith
  have hsp : (0:ℝ) < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr hn1
  have hsp2 : (0:ℝ) < Real.sqrt (((n:ℝ) + 1) * pQθ θ) := Real.sqrt_pos.mpr (mul_pos hn1 hpQθ0)
  have h5 : Real.sqrt (25:ℝ) = 5 := by
    rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((n:ℝ) + 1) ≤ 5 * Real.sqrt (((n:ℝ) + 1) * pQθ θ) := by
    rw [← h5, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 25)]
    apply Real.sqrt_le_sqrt
    have hp25 : (1:ℝ) ≤ 25 * pQθ θ := by
      have hge := pQθ_ge θ hθ hθ1 hθ2
      linarith
    calc (n:ℝ) + 1 = ((n:ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((n:ℝ) + 1) * (25 * pQθ θ) := mul_le_mul_of_nonneg_left hp25 (le_of_lt hn1)
      _ = 25 * (((n:ℝ) + 1) * pQθ θ) := by ring
  have hkey : (1:ℝ) / Real.sqrt (((n:ℝ) + 1) * pQθ θ) ≤ 5 / Real.sqrt ((n:ℝ) + 1) := by
    rw [div_le_iff₀ hsp2, div_mul_eq_mul_div, le_div_iff₀ hsp, one_mul]
    exact hsq
  calc (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * pQθ θ ^ k * (1 - pQθ θ) ^ (n - k)
        * convFiber (bern12 (aQθ θ)) (tiltRestQ θ) k (n - k) u)
      ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * pQθ θ ^ k * (1 - pQθ θ) ^ (n - k)
        * (500 / Real.sqrt ((k:ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ _
        · exact convFiber_le (bern12 (aQθ θ)) (tiltRestQ θ) (bern12_nonneg (aQθ θ) (by linarith) (by linarith))
            (tiltRestQ_nonneg θ hθ) (summable_bern12 (aQθ θ)) (tsum_bern12 (aQθ θ)) (summable_tiltRestQ θ hθ)
            (tiltRestQ_tsum θ hθ) (500 / Real.sqrt ((k:ℝ) + 1)) (by positivity) k (n - k) u
            (fun s => bern12_peak (aQθ θ) haQθ.1 haQθ.2 k s)
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hpQθ0) _))
            (pow_nonneg (by linarith) _)
    _ = 500 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * pQθ θ ^ k * (1 - pQθ θ) ^ (n - k)
        / Real.sqrt ((k:ℝ) + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ ≤ 500 * (1 / Real.sqrt (((n:ℝ) + 1) * pQθ θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact recip_sqrt_binom_sum (pQθ θ) hpQθ0 hpQθ1 n
    _ ≤ 2500 / Real.sqrt ((n:ℝ) + 1) := by
        calc 500 * (1 / Real.sqrt (((n:ℝ) + 1) * pQθ θ))
            ≤ 500 * (5 / Real.sqrt ((n:ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hkey (by norm_num)
          _ = 2500 / Real.sqrt ((n:ℝ) + 1) := by ring

/-! ### MGF envelope and the NegBinom local bound.

Mirror of the τB envelope/local section, with mean `4` (instead of `17/4`),
tilted second moment `≤ 50000` (instead of `300`), envelope constant `25000`
(instead of `150`), and `chernoffEnv` scale `1/400` (instead of `1/32`).
-/

lemma log_four_thirds_gt_quarter : (1/4 : ℝ) < Real.log (4/3) := by
  have h : Real.exp (1/4 : ℝ) < 4/3 := lt_of_le_of_lt exp_quarter_le (by norm_num)
  have h2 : (1/4 : ℝ) = Real.log (Real.exp (1/4 : ℝ)) := (Real.log_exp _).symm
  rw [h2]
  exact Real.log_lt_log (Real.exp_pos _) h

lemma geomQ_mgf_log_le (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    Real.log (geomQ_mgf θ) ≤ 4 * θ + 25000 * θ ^ 2 := by
  have hθlog : θ < Real.log (4/3) := by linarith [log_four_thirds_gt_quarter]
  have hM : 0 < geomQ_mgf θ := geomQ_mgf_pos θ hθlog
  have hexp2 : Real.exp θ < 4/3 := by
    rw [← Real.exp_log (show (0:ℝ) < 4/3 by norm_num)]
    exact Real.exp_lt_exp.mpr hθlog
  have hθabs : |θ| ≤ 1/4 := abs_le.mpr ⟨hθ1, hθ2⟩
  have hterm : ∀ b : ℕ, geomQ b * (Real.exp θ) ^ b
      ≤ geomQ b + θ * ((b : ℝ) * geomQ b)
        + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b) := by
    intro b
    have hb0 : (0:ℝ) ≤ geomQ b := geomQ_nonneg b
    have hexp : (Real.exp θ) ^ b = Real.exp (θ * (b : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]
    have hexp_le : Real.exp |θ * (b : ℝ)| ≤ (Real.exp (1/4 : ℝ)) ^ b := by
      have h1 : Real.exp |θ * (b : ℝ)| ≤ Real.exp ((b : ℝ) * (1/4 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hbn : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
        rw [abs_mul, hbn]
        calc |θ| * (b : ℝ) ≤ (1/4) * (b : ℝ) :=
              mul_le_mul_of_nonneg_right hθabs (Nat.cast_nonneg b)
          _ = (b : ℝ) * (1/4) := by ring
      have h2 : Real.exp ((b : ℝ) * (1/4 : ℝ)) = (Real.exp (1/4 : ℝ)) ^ b := by
        rw [← Real.exp_nat_mul]
      rw [h2] at h1
      exact h1
    rw [hexp]
    calc geomQ b * Real.exp (θ * (b : ℝ))
        ≤ geomQ b * (1 + θ * (b : ℝ)
            + ((θ * (b : ℝ)) ^ 2 / 2) * (Real.exp (1/4 : ℝ)) ^ b) := by
          apply mul_le_mul_of_nonneg_left _ hb0
          calc Real.exp (θ * (b : ℝ))
              ≤ 1 + θ * (b : ℝ) + ((θ * (b : ℝ)) ^ 2 / 2) * Real.exp |θ * (b : ℝ)| :=
                exp_le_one_add_sq _
            _ ≤ 1 + θ * (b : ℝ) + ((θ * (b : ℝ)) ^ 2 / 2) * (Real.exp (1/4 : ℝ)) ^ b := by
                apply add_le_add_right
                exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = geomQ b + θ * ((b : ℝ) * geomQ b)
          + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b) := by ring
  have hsum_le : (∑' b : ℕ, geomQ b * (Real.exp θ) ^ b)
      ≤ (∑' b : ℕ, (geomQ b + θ * ((b : ℝ) * geomQ b)
          + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b))) := by
    apply Summable.tsum_le_tsum hterm
    · exact summable_geomQ_r (Real.exp θ) (Real.exp_pos θ) hexp2
    · exact (summable_geomQ.add (summable_b_geomQ.mul_left θ)).add
        (summable_b2_geomQ_rho.mul_left (θ ^ 2 / 2))
  have htsum_rhs : (∑' b : ℕ, (geomQ b + θ * ((b : ℝ) * geomQ b)
      + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b)))
      = 1 + θ * 4
        + (θ ^ 2 / 2) * (∑' b : ℕ, (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b) := by
    rw [Summable.tsum_add (summable_geomQ.add (summable_b_geomQ.mul_left θ))
        (summable_b2_geomQ_rho.mul_left (θ ^ 2 / 2)),
      Summable.tsum_add summable_geomQ (summable_b_geomQ.mul_left θ),
      (summable_b_geomQ).tsum_mul_left θ,
      (summable_b2_geomQ_rho).tsum_mul_left (θ ^ 2 / 2),
      tsum_geomQ, tsum_b_geomQ]
  have hMle : geomQ_mgf θ ≤ 1 + 4 * θ + 25000 * θ ^ 2 := by
    rw [← geomQ_mgf_eq θ hθlog]
    calc (∑' b : ℕ, geomQ b * (Real.exp θ) ^ b)
        ≤ (∑' b : ℕ, (geomQ b + θ * ((b : ℝ) * geomQ b)
            + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b))) := hsum_le
      _ = 1 + θ * 4
          + (θ ^ 2 / 2) * (∑' b : ℕ, (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b) :=
            htsum_rhs
      _ ≤ 1 + 4 * θ + 25000 * θ ^ 2 := by
          have hθ2nn : (0:ℝ) ≤ θ ^ 2 / 2 := by positivity
          have hle : (θ ^ 2 / 2)
              * (∑' b : ℕ, (b : ℝ) ^ 2 * geomQ b * (Real.exp (1/4 : ℝ)) ^ b)
              ≤ (θ ^ 2 / 2) * 50000 := mul_le_mul_of_nonneg_left tsum_b2_geomQ_rho_le hθ2nn
          linarith [hle]
  have h1y : (1:ℝ) + 4 * θ + 25000 * θ ^ 2
      ≤ Real.exp (4 * θ + 25000 * θ ^ 2) := by
    have h := Real.add_one_le_exp (4 * θ + 25000 * θ ^ 2)
    linarith [h]
  have hlog : Real.log (geomQ_mgf θ) ≤ 4 * θ + 25000 * θ ^ 2 := by
    have h := Real.log_le_log hM (le_trans hMle h1y)
    rwa [Real.log_exp] at h
  exact hlog

/-- The NegBinom local bound, by tilting: `fiberT geomQ k j ≤ 2500 · chernoffEnv(k, (j − 4k)/400) / √(k+1)`. -/
lemma negBinom_local (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    fiberT geomQ k j ≤ 2500 * chernoffEnv (k : ℝ) ((1/400 : ℝ) * ((j : ℝ) - 4 * (k : ℝ)))
      / Real.sqrt ((k : ℝ) + 1) := by
  set y : ℝ := (j : ℝ) - 4 * (k : ℝ) with hy
  have hkR : (0:ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkR' : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hk1 : (0:ℝ) < (k : ℝ) + 1 := by
    have h0 : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hsp : (0:ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1
  have hkey : ∀ θ : ℝ, |θ| ≤ 1/4 → θ < Real.log (4/3) →
      fiberT geomQ k j ≤ 2500 * Real.exp (-θ * y + 25000 * (k : ℝ) * θ ^ 2)
        / Real.sqrt ((k : ℝ) + 1) := by
    intro θ hθabs hθlog
    have hθ1 : -(1/4 : ℝ) ≤ θ := (abs_le.mp hθabs).1
    have hθ2 : θ ≤ 1/4 := (abs_le.mp hθabs).2
    have hpeak := geomQ_tilted_peak θ hθlog hθ1 hθ2 k hk j
    have henv := geomQ_mgf_log_le θ hθ1 hθ2
    have hident := geomQ_tilt_identity θ hθlog k hk j
    have hMle : geomQ_mgf θ ≤ Real.exp (4 * θ + 25000 * θ ^ 2) := by
      rw [← Real.exp_log (geomQ_mgf_pos θ hθlog)]
      exact Real.exp_le_exp.mpr henv
    have hMn : (geomQ_mgf θ) ^ k ≤ Real.exp ((k : ℝ) * (4 * θ + 25000 * θ ^ 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (geomQ_mgf_pos θ hθlog)) hMle k
    rw [hident]
    calc Real.exp (-θ * (j : ℝ)) * (geomQ_mgf θ) ^ k * fiberT (geomQ_tilt θ) k j
        ≤ Real.exp (-θ * (j : ℝ)) * Real.exp ((k : ℝ) * (4 * θ + 25000 * θ ^ 2))
            * (2500 / Real.sqrt ((k : ℝ) + 1)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMn (Real.exp_nonneg _)) hpeak
            (fiberT_nonneg (geomQ_tilt θ) (geomQ_tilt_nonneg θ hθlog) k j) (by positivity)
      _ = 2500 * Real.exp (-θ * y + 25000 * (k : ℝ) * θ ^ 2) / Real.sqrt ((k : ℝ) + 1) := by
          have hexp : Real.exp (-θ * (j : ℝ))
              * Real.exp ((k : ℝ) * (4 * θ + 25000 * θ ^ 2))
              = Real.exp (-θ * y + 25000 * (k : ℝ) * θ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            have hj : (j : ℝ) = y + 4 * (k : ℝ) := by rw [hy]; ring
            rw [hj]
            ring
          rw [hexp]
          ring
  have hfin : ∀ θ : ℝ, |θ| ≤ 1/4 → θ < Real.log (4/3) →
      (-θ * y + 25000 * (k : ℝ) * θ ^ 2)
        ≤ -min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| →
      fiberT geomQ k j ≤ 2500 * chernoffEnv (k : ℝ) ((1/400 : ℝ) * y)
        / Real.sqrt ((k : ℝ) + 1) := by
    intro θ hθabs hθlog hexp
    have hb := hkey θ hθabs hθlog
    have henv : Real.exp (-θ * y + 25000 * (k : ℝ) * θ ^ 2)
        ≤ chernoffEnv (k : ℝ) ((1/400 : ℝ) * y) := by
      unfold chernoffEnv
      exact Real.exp_le_exp.mpr hexp
    calc fiberT geomQ k j
        ≤ 2500 * Real.exp (-θ * y + 25000 * (k : ℝ) * θ ^ 2) / Real.sqrt ((k : ℝ) + 1) := hb
      _ ≤ 2500 * chernoffEnv (k : ℝ) ((1/400 : ℝ) * y) / Real.sqrt ((k : ℝ) + 1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left henv (by norm_num)) (inv_nonneg.mpr (le_of_lt hsp))
  by_cases hsmall : |y| ≤ 12500 * (k : ℝ)
  · -- small deviation: θ = y / (50000k), Gaussian regime
    have hθabs : |y / (50000 * (k : ℝ))| ≤ 1/4 := by
      rw [abs_div,
        abs_of_pos (show (0:ℝ) < 50000 * (k : ℝ) from mul_pos (by norm_num) hkR),
        div_le_iff₀ (show (0:ℝ) < 50000 * (k : ℝ) from mul_pos (by norm_num) hkR)]
      have e : (1/4 : ℝ) * (50000 * (k : ℝ)) = 12500 * (k : ℝ) := by ring
      rw [e]
      exact hsmall
    have hθlog : y / (50000 * (k : ℝ)) < Real.log (4/3) := by
      have hθle : y / (50000 * (k : ℝ)) ≤ 1/4 := le_trans (le_abs_self _) hθabs
      linarith [log_four_thirds_gt_quarter]
    have hexp_eq : -(y / (50000 * (k : ℝ))) * y + 25000 * (k : ℝ) * (y / (50000 * (k : ℝ))) ^ 2
        = -(y ^ 2 / (100000 * (k : ℝ))) := by
      field_simp
      ring
    have hA : ((1/400 : ℝ) * y) ^ 2 / (k : ℝ) = y ^ 2 / (160000 * (k : ℝ)) := by
      have hsq : ((1/400 : ℝ) * y) ^ 2 = y ^ 2 / 160000 := by ring
      rw [hsq, div_div]
    have hexp_le2 : -(y ^ 2 / (100000 * (k : ℝ)))
        ≤ -min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| := by
      have hle : y ^ 2 / (160000 * (k : ℝ)) ≤ y ^ 2 / (100000 * (k : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) _ _
        · exact mul_pos (by norm_num) hkR
        · exact mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hkR)
      have h1 : -(y ^ 2 / (100000 * (k : ℝ))) ≤ -(((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) := by
        rw [hA]
        linarith [hle]
      exact le_trans h1 (by linarith [min_le_left (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y|])
    have hexp_le : -(y / (50000 * (k : ℝ))) * y + 25000 * (k : ℝ) * (y / (50000 * (k : ℝ))) ^ 2
        ≤ -min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| := by
      rw [hexp_eq]
      exact hexp_le2
    exact hfin _ hθabs hθlog hexp_le
  · -- large deviation: θ = ±1/4, linear regime
    by_cases hy0 : 0 ≤ y
    · have hθabs : |(1/4 : ℝ)| ≤ 1/4 := by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      have hθlog : (1/4 : ℝ) < Real.log (4/3) := log_four_thirds_gt_quarter
      have hy12500 : (12500 : ℝ) * (k : ℝ) ≤ y := by
        rw [abs_of_nonneg hy0] at hsmall
        linarith [hsmall]
      have hexp1 : -(1/4 : ℝ) * y + 25000 * (k : ℝ) * (1/4 : ℝ) ^ 2 ≤ -y / 8 := by
        have e : -(1/4 : ℝ) * y + 25000 * (k : ℝ) * (1/4 : ℝ) ^ 2 = -y / 4 + 3125 * (k : ℝ) / 2 := by
          ring
        rw [e]
        linarith [hy12500]
      have hexp2 : -y / 8 ≤ -min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| := by
        have hB : |(1/400 : ℝ) * y| = y / 400 := by
          rw [abs_mul, abs_of_nonneg hy0, abs_of_nonneg (show (0:ℝ) ≤ 1/400 by norm_num)]
          ring
        have hmin : min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| ≤ y / 8 := by
          calc min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y|
              ≤ |(1/400 : ℝ) * y| := min_le_right _ _
            _ = y / 400 := hB
            _ ≤ y / 8 := by linarith [hy0]
        linarith [hmin]
      exact hfin _ hθabs hθlog (le_trans hexp1 hexp2)
    · have hθabs : |(-1/4 : ℝ)| ≤ 1/4 := by
        rw [abs_of_neg (by norm_num : (-1/4:ℝ) < 0)]
        norm_num
      have hθlog : (-1/4 : ℝ) < Real.log (4/3) := by linarith [log_four_thirds_gt_quarter]
      have hylt : y < 0 := lt_of_not_ge hy0
      have hy12500 : (12500 : ℝ) * (k : ℝ) ≤ -y := by
        rw [abs_of_neg hylt] at hsmall
        linarith [hsmall]
      have hexp1 : -(-1/4 : ℝ) * y + 25000 * (k : ℝ) * (-1/4 : ℝ) ^ 2 ≤ -|y| / 8 := by
        rw [abs_of_neg hylt]
        have e : -(-1/4 : ℝ) * y + 25000 * (k : ℝ) * (-1/4 : ℝ) ^ 2 = y / 4 + 3125 * (k : ℝ) / 2 := by
          ring
        rw [e]
        linarith [hy12500]
      have hexp2 : -|y| / 8 ≤ -min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| := by
        have hB : |(1/400 : ℝ) * y| = |y| / 400 := by
          rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/400 by norm_num)]
          ring
        have hmin : min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y| ≤ |y| / 8 := by
          calc min (((1/400 : ℝ) * y) ^ 2 / (k : ℝ)) |(1/400 : ℝ) * y|
              ≤ |(1/400 : ℝ) * y| := min_le_right _ _
            _ = |y| / 400 := hB
            _ ≤ |y| / 8 := by
                have hnn : (0:ℝ) ≤ |y| := abs_nonneg y
                linarith [hnn]
        linarith [hmin]
      exact hfin _ hθabs hθlog (le_trans hexp1 hexp2)

/-! ### Single-Hold factorization.

`holdProb j l` is the law of one Hold step: `j-1` conditioned-Pascal draws
summing to `l-3`, then a final `b = 3` with probability `1/4`.  The `j-1`
draws are iid `muB = (4/3) * g76`, and the first component `j` is exactly
`Geom(1/4)`-distributed, so the single-Hold law factors as
`geomQ j * fiberT muB (j-1) (l-3)`.
-/

/-- `geomQ` closed form. -/
lemma geomQ_apply (j : ℕ) (hj : 1 ≤ j) : geomQ j = (1/4) * (3/4) ^ (j - 1) := by
  unfold geomQ
  rw [if_pos hj]

lemma muB_zero : muB 0 = 0 := by simp [muB, g76]

/-- Scaling a fiber by a constant factor. -/
lemma fiberT_smul (c : ℝ) (f : ℕ → ℝ) (hfn : ∀ b, 0 ≤ f b) (hf : Summable f) (m s : ℕ) :
    fiberT (fun b => c * f b) m s = c ^ m * fiberT f m s := by
  have hprod : ∀ bs : List ℕ, (bs.map (fun b => c * f b)).prod = c ^ bs.length * (bs.map f).prod := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, List.length_cons,
        pow_succ]
      ring
  have hsum : Summable (fun bs : List ℕ => if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0) := by
    apply Summable.of_nonneg_of_le (f := fun bs : List ℕ => if bs.length = m then (bs.map f).prod else 0)
    · intro bs
      by_cases h : bs.length = m ∧ bs.sum = s
      · rw [ite_eq_left h]
        exact List.prod_nonneg (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact hfn y)
      · rw [ite_eq_right h]
    · intro bs
      by_cases h : bs.length = m ∧ bs.sum = s
      · rw [ite_eq_left h, ite_eq_left h.1]
      · rw [ite_eq_right h]
        by_cases h2 : bs.length = m
        · rw [ite_eq_left h2]
          exact List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact hfn y)
        · rw [ite_eq_right h2]
    · exact (list_tsum_prod f hfn hf m).1
  show (∑' bs : List ℕ, if bs.length = m ∧ bs.sum = s then ((bs.map (fun b => c * f b)).prod) else 0)
      = c ^ m * (∑' bs : List ℕ, if bs.length = m ∧ bs.sum = s then (bs.map f).prod else 0)
  rw [← hsum.tsum_mul_left]
  apply tsum_congr
  intro bs
  by_cases h : bs.length = m ∧ bs.sum = s
  · rw [ite_eq_left h, ite_eq_left h, hprod bs, h.1]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The `muB` fiber is the `g76` fiber scaled by `(4/3)^m`. -/
lemma fiberT_muB_scale (m s : ℕ) :
    fiberT muB m s = (4/3 : ℝ) ^ m * fiberT g76 m s :=
  fiberT_smul (4/3) g76 g76_nonneg summable_g76 m s

/-- Single-Hold factorization: the `j`-th Hold component is `Geom(1/4)`,
the `j-1` conditioned draws are iid `muB`. -/
lemma holdProb_eq_geomQ_fiberT (j l : ℕ) (hj : 1 ≤ j) (hl : 3 ≤ l) :
    holdProb j l = geomQ j * fiberT muB (j - 1) (l - 3) := by
  have hiff : ∀ bs : List ℕ, (bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3)
      ↔ (bs.length = j - 1 ∧ bs.sum = l - 3) := by
    intro bs
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      have h2 : (bs.sum : ℤ) = ((l - 3 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hl]
        exact h.2
      exact_mod_cast h2
    · intro h
      refine ⟨h.1, ?_⟩
      have h2 : (bs.sum : ℤ) = ((l - 3 : ℕ) : ℤ) := by exact_mod_cast h.2
      rw [Nat.cast_sub hl] at h2
      exact h2
  have hge : fiberT g76 (j - 1) (l - 3)
      = ∑' bs : List ℕ, (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0) := by
    show (∑' bs : List ℕ, if bs.length = j - 1 ∧ bs.sum = l - 3 then (bs.map g76).prod else 0) = _
    apply tsum_congr
    intro bs
    by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
    · rw [ite_eq_left h, ite_eq_left ((hiff bs).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hcon => h ((hiff bs).mpr hcon))]
  rw [holdProb_eq_g76 j l hj, ← hge, fiberT_muB_scale, geomQ_apply j hj]
  have h34 : (3/4 : ℝ) ^ (j - 1) * (4/3 : ℝ) ^ (j - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc (1/4 : ℝ) * fiberT g76 (j - 1) (l - 3)
      = (1/4) * ((3/4 : ℝ) ^ (j - 1) * (4/3 : ℝ) ^ (j - 1)) * fiberT g76 (j - 1) (l - 3) := by
        rw [h34]; ring
    _ = (1/4) * (3/4) ^ (j - 1) * ((4/3 : ℝ) ^ (j - 1) * fiberT g76 (j - 1) (l - 3)) := by ring

/-- A Hold step always has `l ≥ 3` (the final draw contributes 3). -/
lemma holdProb_eq_zero_of_lt_three (j l : ℕ) (hj : 1 ≤ j) (hl : l < 3) :
    holdProb j l = 0 := by
  rw [holdProb_eq_g76 j l hj]
  have hfun : (fun bs : List ℕ =>
      (if bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3 then (bs.map g76).prod else 0))
      = fun _ => 0 := by
    funext bs
    by_cases h : bs.length = j - 1 ∧ (bs.sum : ℤ) = (l : ℤ) - 3
    · exfalso
      have hnn : (0 : ℤ) ≤ (bs.sum : ℤ) := Int.natCast_nonneg _
      have hl3 : (l : ℤ) < 3 := by exact_mod_cast hl
      omega
    · rw [ite_eq_right h]
  rw [hfun, tsum_zero, mul_zero]

/-- `holdProb` is a probability mass function on `ℕ × ℕ`. -/
lemma summable_holdProb_pair : Summable (fun v : ℕ × ℕ => holdProb v.1 v.2) := by
  rw [summable_prod_of_nonneg (fun v => holdProb_nonneg v.1 v.2)]
  refine ⟨?_, ?_⟩
  · intro j
    by_cases hj : 1 ≤ j
    · exact holdProb_summable_j j hj
    · have h0 : j = 0 := by omega
      subst h0
      simp only [holdProb_zero]
      exact summable_zero
  · have hshift : Summable (fun j : ℕ => if 1 ≤ j then (1/4 : ℝ) * (3/4) ^ (j - 1) else 0) := by
      have h1 : Summable (fun j : ℕ => (1/4 : ℝ) * (3/4) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) < 1)).mul_left (1/4)
      have h2 : (fun j : ℕ => (1/4 : ℝ) * (3/4) ^ j)
          = (fun j : ℕ => (if 1 ≤ j + 1 then (1/4 : ℝ) * (3/4) ^ (j + 1 - 1) else 0)) := by
        funext j
        simp
      rw [h2] at h1
      exact (summable_nat_add_iff (f := fun j : ℕ => if 1 ≤ j then (1/4 : ℝ) * (3/4) ^ (j - 1) else 0) 1).mp h1
    refine hshift.congr (fun j => ?_)
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, holdProb_mass_j j hj]
    · rw [if_neg hj]
      have h0 : j = 0 := by omega
      subst h0
      simp [holdProb_zero]

/-! ### Pair-list infrastructure for the `k`-fold factorization.

The `holdChernoff` tsum is over lists of pairs `(j, l)`, so the `ℕ`-list
machinery (`tsum_list_cons`, `list_tsum_prod`) needs pair analogues.
-/

/-- Pair version of `list_tsum_prod`: fixed-length lists of Hold steps have
total mass 1. -/
lemma pair_list_tsum_prod :
    ∀ m : ℕ, Summable (fun vs : List (ℕ × ℕ) =>
        if vs.length = m then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) ∧
      (∑' vs : List (ℕ × ℕ),
        (if vs.length = m then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)) = 1 := by
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := {[]})
      intro vs hvs
      simp only [Finset.mem_singleton] at hvs
      by_cases hbl : vs.length = 0
      · exact absurd (List.length_eq_zero_iff.mp hbl) hvs
      · simp [hbl]
    · rw [tsum_eq_single []]
      · simp
      · intro vs hvs
        by_cases hbl : vs.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hbl) hvs
        · simp [hbl]
  | succ m ih =>
    have hgnorm : (fun x : ℕ × ℕ => ‖holdProb x.1 x.2‖) = (fun v => holdProb v.1 v.2) := by
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (holdProb_nonneg x.1 x.2)]
    have hsumG : Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
        (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun v : ℕ × ℕ => holdProb v.1 v.2)
        (g := fun vs : List (ℕ × ℕ) => if vs.length = m then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
      · rw [hgnorm]
        exact summable_holdProb_pair
      · have heq : (fun vs : List (ℕ × ℕ) =>
              ‖if vs.length = m then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0‖)
            = (fun vs : List (ℕ × ℕ) =>
              if vs.length = m then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
          funext vs
          by_cases hb : vs.length = m
          · rw [ite_eq_left hb, Real.norm_eq_abs,
              abs_of_nonneg (List.prod_nonneg (fun x hx => by
                simp only [List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact holdProb_nonneg y.1 y.2))]
          · rw [ite_eq_right hb, norm_zero]
        rw [heq]
        exact ih.1
    have hi : Function.Injective
        (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) => p.1.1 :: p.1.2) := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ h
      dsimp only at h
      injection h with h1 h2
      exact Subtype.ext (Prod.ext h1 h2)
    have hf : Function.support (fun a : List (ℕ × ℕ) =>
          if a.length = m + 1 then ((a.map (fun v => holdProb v.1 v.2)).prod) else 0) ⊆
        Set.range (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) => p.1.1 :: p.1.2) := by
      intro a ha
      have hne : (if a.length = m + 1 then ((a.map (fun v => holdProb v.1 v.2)).prod) else 0) ≠ 0 := ha
      by_cases hlen : a.length = m + 1
      · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
          cases a with
          | nil => simp at hlen
          | cons x b => exact ⟨x, b, rfl⟩
        have hb : b.length = m := by
          have h2 : (x :: b).length = m + 1 := hlen
          simpa using h2
        have hprod : holdProb x.1 x.2 * ((b.map (fun v => holdProb v.1 v.2)).prod) ≠ 0 := by
          have h2 : (((x :: b).map (fun v => holdProb v.1 v.2)).prod) ≠ 0 := by
            rw [ite_eq_left hlen] at hne
            exact hne
          simpa [List.map_cons, List.prod_cons] using h2
        have hGne : holdProb x.1 x.2 *
            (if b.length = m then ((b.map (fun v => holdProb v.1 v.2)).prod) else 0) ≠ 0 := by
          rw [ite_eq_left hb]
          exact hprod
        exact ⟨⟨(x, b), hGne⟩, rfl⟩
      · exact absurd (ite_eq_right hlen) hne
    have hfg : ∀ x : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)),
        (if ((fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) => p.1.1 :: p.1.2) x).length = m + 1
          then (((fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) => p.1.1 :: p.1.2) x).map (fun v => holdProb v.1 v.2)).prod else 0)
        = holdProb x.1.1.1 x.1.1.2 *
          (if x.1.2.length = m then ((x.1.2.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
      intro ⟨p, hp⟩
      have hpne : holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0) ≠ 0 := hp
      have hplen : p.2.length = m := by
        by_contra hcon
        apply hpne
        rw [ite_eq_right hcon, mul_zero]
      show (if (p.1 :: p.2).length = m + 1 then (((p.1 :: p.2).map (fun v => holdProb v.1 v.2)).prod) else 0) =
        holdProb p.1.1 p.1.2 * (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)
      rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.map_cons, List.prod_cons]
    have hval : (∑' a : List (ℕ × ℕ), (if a.length = m + 1 then ((a.map (fun v => holdProb v.1 v.2)).prod) else 0))
        = ∑' p : (ℕ × ℕ) × List (ℕ × ℕ), (holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) :=
      tsum_eq_tsum_of_ne_zero_bij
        (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) => p.1.1 :: p.1.2) hi hf hfg
    have hsumF : Summable (fun a : List (ℕ × ℕ) => if a.length = m + 1 then ((a.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
    have hprod : (∑' p : (ℕ × ℕ) × List (ℕ × ℕ), (holdProb p.1.1 p.1.2 *
          (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)))
        = (∑' v : ℕ × ℕ, holdProb v.1 v.2) * (∑' v : ℕ × ℕ, holdProb v.1 v.2) ^ m := by
      have htsum : (∑' p : (ℕ × ℕ) × List (ℕ × ℕ), (holdProb p.1.1 p.1.2 *
            (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0)))
          = (∑' v : ℕ × ℕ, holdProb v.1 v.2) *
            (∑' vs : List (ℕ × ℕ), (if vs.length = m then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)) :=
        (Summable.tsum_mul_tsum summable_holdProb_pair ih.1 hsumG).symm
      rw [htsum, ih.2, holdProb_total_mass, one_pow, mul_one]
    refine ⟨hsumF, ?_⟩
    rw [hval, hprod, holdProb_total_mass, one_pow, mul_one]

/-- Pair version of `tsum_list_cons`: peel the first pair off a list of pairs. -/
lemma tsum_list_cons_pair (Φ : List (ℕ × ℕ) → ℝ) (m : ℕ) (s : ℕ × ℕ)
    (hsum : Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0))
    (hsum_fib : ∀ b : ℕ × ℕ, Summable (fun bs : List (ℕ × ℕ) =>
      if bs.length = m ∧ b + bs.sum = s then Φ (b :: bs) else 0)) :
    (∑' vs : List (ℕ × ℕ), if vs.length = m + 1 ∧ vs.sum = s then Φ vs else 0)
      = ∑' b : ℕ × ℕ, ∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ b + bs.sum = s then Φ (b :: bs) else 0 := by
  have hi : Function.Injective
      (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) => p.1.1 :: p.1.2) := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ h
    dsimp only at h
    injection h with h1 h2
    exact Subtype.ext (Prod.ext h1 h2)
  have hf : Function.support (fun a : List (ℕ × ℕ) => if a.length = m + 1 ∧ a.sum = s then Φ a else 0) ⊆
      Set.range (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) => p.1.1 :: p.1.2) := by
    intro a ha
    have hne : (if a.length = m + 1 ∧ a.sum = s then Φ a else 0) ≠ 0 := ha
    by_cases hPc : a.length = m + 1 ∧ a.sum = s
    · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
        cases a with
        | nil => simp at hPc
        | cons x b => exact ⟨x, b, rfl⟩
      have hb : b.length = m := by
        have h2 : (x :: b).length = m + 1 := hPc.1
        simpa using h2
      have hsum : x + b.sum = s := by
        have h2 : (x :: b).sum = s := hPc.2
        simpa using h2
      have hΦ : Φ (x :: b) ≠ 0 := by
        have hPc' : (x :: b).length = m + 1 ∧ (x :: b).sum = s := ⟨by simp [hb], by simp [hsum]⟩
        rw [ite_eq_left hPc'] at hne
        exact hne
      have hGne : (if b.length = m ∧ x + b.sum = s then Φ (x :: b) else 0) ≠ 0 := by
        rw [ite_eq_left ⟨hb, hsum⟩]
        exact hΦ
      exact ⟨⟨(x, b), hGne⟩, rfl⟩
    · exact absurd (ite_eq_right hPc) hne
  have hfg : ∀ x : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0),
      (if (x.1.1 :: x.1.2).length = m + 1 ∧ (x.1.1 :: x.1.2).sum = s then Φ (x.1.1 :: x.1.2) else 0)
      = (if x.1.2.length = m ∧ x.1.1 + x.1.2.sum = s then Φ (x.1.1 :: x.1.2) else 0) := by
    intro ⟨p, hp⟩
    have hplen : p.2.length = m := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.1)]
    have hpsum : p.1 + p.2.sum = s := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.2)]
    have hcond : (p.1 :: p.2).length = m + 1 ∧ (p.1 :: p.2).sum = s := by
      refine ⟨by simp [hplen], by simp [hpsum]⟩
    rw [ite_eq_left hcond, ite_eq_left ⟨hplen, hpsum⟩]
  have hval : (∑' vs : List (ℕ × ℕ), if vs.length = m + 1 ∧ vs.sum = s then Φ vs else 0)
      = ∑' p : (ℕ × ℕ) × List (ℕ × ℕ), (if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) :=
    tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.1 + p.2.sum = s then Φ (p.1 :: p.2) else 0) => p.1.1 :: p.1.2) hi hf hfg
  rw [hval, hsum.tsum_prod' hsum_fib]

/-- Convolution identity for fibers: splitting a list of length `m + r` at
`m` gives the convolution of the two fibers. The `if t ≤ s` guard is
needed: without it the identity fails at `r = 0` (the right side would be a
tail sum). -/
lemma fiberT_split (f : ℕ → ℝ) (hfn : ∀ b, 0 ≤ f b) (hf : Summable f) (hf0 : f 0 = 0)
    (htsum : ∑' b, f b = 1) : ∀ (m r s : ℕ),
    fiberT f (m + r) s = ∑' t : ℕ, if t ≤ s then fiberT f m t * fiberT f r (s - t) else 0 := by
  intro m
  induction m with
  | zero =>
    intro r s
    rw [Nat.zero_add]
    have hF : ∀ t : ℕ, t ≠ 0 →
        (if t ≤ s then fiberT f 0 t * fiberT f r (s - t) else 0) = 0 := by
      intro t ht
      by_cases hle : t ≤ s
      · rw [if_pos hle, fiberT_zero, if_neg ht, zero_mul]
      · rw [if_neg hle]
    rw [tsum_eq_single 0 hF]
    simp [fiberT_zero]
  | succ m ih =>
    intro r s
    by_cases hr : r = 0
    · subst hr
      rw [Nat.add_zero]
      have hF : ∀ t : ℕ, t ≠ s →
          (if t ≤ s then fiberT f (m + 1) t * fiberT f 0 (s - t) else 0) = 0 := by
        intro t ht
        by_cases hle : t ≤ s
        · rw [if_pos hle, fiberT_zero, if_neg (by omega : s - t ≠ 0), mul_zero]
        · rw [if_neg hle]
      rw [tsum_eq_single s hF]
      simp [fiberT_zero]
    · by_cases hm : m = 0
      · subst hm
        have hL : fiberT f (0 + 1 + r) s = ∑' b : ℕ, f b * fiberT f r (s - b) := by
          have h1 : (0 : ℕ) + 1 + r = r + 1 := by omega
          rw [h1, fiberT_cons_sub f hf hfn hf0 (show 1 ≤ r by omega) s]
        rw [hL]
        apply tsum_congr
        intro t
        by_cases hle : t ≤ s
        · rw [if_pos hle]
          show f t * fiberT f r (s - t) = fiberT f 1 t * fiberT f r (s - t)
          rw [fiberT_one]
        · rw [if_neg hle]
          have hsb : s - t = 0 := by omega
          rw [hsb, fiberT_zero_sum f hf0 (show 1 ≤ r by omega), mul_zero]
      · -- Main step: `m ≥ 1`, `r ≥ 1`. Reindex `(b, t) ↦ (t + b, b)`.
        have hm1 : 1 ≤ m := by omega
        have hr1 : 1 ≤ r := by omega
        have hsum_inner : ∀ b : ℕ, Summable (fun t : ℕ =>
            if t ≤ s - b then fiberT f m t * fiberT f r (s - b - t) else 0) := by
          intro b
          apply Summable.of_nonneg_of_le (f := fun t => fiberT f m t)
          · intro t
            by_cases h : t ≤ s - b
            · rw [if_pos h]
              exact mul_nonneg (fiberT_nonneg f hfn m t) (fiberT_nonneg f hfn r (s - b - t))
            · rw [if_neg h]
          · intro t
            by_cases h : t ≤ s - b
            · rw [if_pos h]
              calc fiberT f m t * fiberT f r (s - b - t)
                  ≤ fiberT f m t * 1 :=
                    mul_le_mul_of_nonneg_left (fiberT_le_one f hfn hf htsum r (s - b - t))
                      (fiberT_nonneg f hfn m t)
                _ = fiberT f m t := mul_one _
            · rw [if_neg h]
              exact fiberT_nonneg f hfn m t
          · exact summable_fiberT f hfn hf htsum m
        have hsum_inner' : ∀ b : ℕ, Summable (fun t : ℕ =>
            if t ≤ s - b then f b * fiberT f m t * fiberT f r (s - b - t) else 0) := by
          intro b
          apply Summable.of_nonneg_of_le (f := fun t => f b * fiberT f m t)
          · intro t
            by_cases h : t ≤ s - b
            · rw [if_pos h]
              exact mul_nonneg (mul_nonneg (hfn b) (fiberT_nonneg f hfn m t))
                (fiberT_nonneg f hfn r (s - b - t))
            · rw [if_neg h]
          · intro t
            by_cases h : t ≤ s - b
            · rw [if_pos h]
              calc f b * fiberT f m t * fiberT f r (s - b - t)
                  ≤ f b * fiberT f m t * 1 :=
                    mul_le_mul_of_nonneg_left (fiberT_le_one f hfn hf htsum r (s - b - t))
                      (mul_nonneg (hfn b) (fiberT_nonneg f hfn m t))
                _ = f b * fiberT f m t := mul_one _
            · rw [if_neg h]
              exact mul_nonneg (hfn b) (fiberT_nonneg f hfn m t)
          · exact (summable_fiberT f hfn hf htsum m).mul_left (f b)
        have hsum_pair : Summable (fun p : ℕ × ℕ =>
            if p.2 ≤ s - p.1 then f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2) else 0) := by
          apply Summable.of_nonneg_of_le (f := fun p : ℕ × ℕ => f p.1 * fiberT f m p.2)
          · intro p
            by_cases h : p.2 ≤ s - p.1
            · rw [if_pos h]
              exact mul_nonneg (mul_nonneg (hfn p.1) (fiberT_nonneg f hfn m p.2))
                (fiberT_nonneg f hfn r (s - p.1 - p.2))
            · rw [if_neg h]
          · intro p
            by_cases h : p.2 ≤ s - p.1
            · rw [if_pos h]
              calc f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2)
                  ≤ f p.1 * fiberT f m p.2 * 1 :=
                    mul_le_mul_of_nonneg_left (fiberT_le_one f hfn hf htsum r (s - p.1 - p.2))
                      (mul_nonneg (hfn p.1) (fiberT_nonneg f hfn m p.2))
                _ = f p.1 * fiberT f m p.2 := mul_one _
            · rw [if_neg h]
              exact mul_nonneg (hfn p.1) (fiberT_nonneg f hfn m p.2)
          · apply summable_mul_of_summable_norm (f := f) (g := fun t => fiberT f m t)
            · have heq : (fun x : ℕ => ‖f x‖) = f := by
                funext x
                rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
              rw [heq]
              exact hf
            · have heq : (fun t : ℕ => ‖fiberT f m t‖) = (fun t => fiberT f m t) := by
                funext t
                rw [Real.norm_eq_abs, abs_of_nonneg (fiberT_nonneg f hfn m t)]
              rw [heq]
              exact summable_fiberT f hfn hf htsum m
        have hsum_shift : ∀ t : ℕ, Summable (fun b : ℕ => f b * fiberT f m (t - b)) := by
          intro t
          apply Summable.of_nonneg_of_le (f := f)
          · intro b
            exact mul_nonneg (hfn b) (fiberT_nonneg f hfn m (t - b))
          · intro b
            calc f b * fiberT f m (t - b) ≤ f b * 1 :=
                  mul_le_mul_of_nonneg_left (fiberT_le_one f hfn hf htsum m (t - b)) (hfn b)
              _ = f b := mul_one _
          · exact hf
        have hsum_fibG : ∀ t : ℕ, Summable (fun b : ℕ =>
            if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0) := by
          intro t
          by_cases hle : t ≤ s
          · have heq : (fun b : ℕ => if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0)
                = (fun b : ℕ => f b * fiberT f m (t - b) * fiberT f r (s - t)) := by
              funext b
              rw [if_pos hle]
            rw [heq]
            exact (hsum_shift t).mul_right (fiberT f r (s - t))
          · have hfun : (fun b : ℕ => if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0)
                = fun _ => 0 := by
              funext b
              rw [if_neg hle]
            rw [hfun]
            exact summable_zero
        have hnonnegG : ∀ q : ℕ × ℕ, 0 ≤ (if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0) := by
          intro q
          by_cases h : q.1 ≤ s
          · rw [if_pos h]
            exact mul_nonneg (mul_nonneg (hfn q.2) (fiberT_nonneg f hfn m (q.1 - q.2)))
              (fiberT_nonneg f hfn r (s - q.1))
          · rw [if_neg h]
        have hsum_pairG : Summable (fun q : ℕ × ℕ =>
            if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0) := by
          rw [summable_prod_of_nonneg hnonnegG]
          refine ⟨hsum_fibG, ?_⟩
          have hval : (fun t : ℕ => ∑' b : ℕ,
              (if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0))
              = (fun t : ℕ => if t ≤ s then fiberT f (m + 1) t * fiberT f r (s - t) else 0) := by
            funext t
            by_cases hle : t ≤ s
            · have heq : (fun b : ℕ => if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0)
                  = (fun b : ℕ => f b * fiberT f m (t - b) * fiberT f r (s - t)) := by
                funext b
                rw [if_pos hle]
              rw [heq, if_pos hle, (hsum_shift t).tsum_mul_right (fiberT f r (s - t)),
                fiberT_cons_sub f hf hfn hf0 hm1 t]
            · have hfun : (fun b : ℕ => if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0)
                  = fun _ => 0 := by
                funext b
                rw [if_neg hle]
              rw [hfun, tsum_zero, if_neg hle]
          rw [hval]
          apply Summable.of_nonneg_of_le (f := fun t => fiberT f (m + 1) t)
          · intro t
            by_cases h : t ≤ s
            · rw [if_pos h]
              exact mul_nonneg (fiberT_nonneg f hfn (m + 1) t) (fiberT_nonneg f hfn r (s - t))
            · rw [if_neg h]
          · intro t
            by_cases h : t ≤ s
            · rw [if_pos h]
              calc fiberT f (m + 1) t * fiberT f r (s - t)
                  ≤ fiberT f (m + 1) t * 1 :=
                    mul_le_mul_of_nonneg_left (fiberT_le_one f hfn hf htsum r (s - t))
                      (fiberT_nonneg f hfn (m + 1) t)
                _ = fiberT f (m + 1) t := mul_one _
            · rw [if_neg h]
              exact fiberT_nonneg f hfn (m + 1) t
          · exact summable_fiberT f hfn hf htsum (m + 1)
        have hLHS : fiberT f (m + 1 + r) s
            = ∑' p : ℕ × ℕ, (if p.2 ≤ s - p.1 then f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2) else 0) := by
          have h1 : m + 1 + r = (m + r) + 1 := by omega
          have hconv : (∑' b : ℕ, f b * fiberT f (m + r) (s - b))
              = ∑' b : ℕ, ∑' t : ℕ, (if t ≤ s - b then f b * fiberT f m t * fiberT f r (s - b - t) else 0) := by
            apply tsum_congr
            intro b
            rw [ih r (s - b), ← (hsum_inner b).tsum_mul_left]
            apply tsum_congr
            intro t
            by_cases h : t ≤ s - b
            · rw [if_pos h, if_pos h]; ring
            · rw [if_neg h, if_neg h, mul_zero]
          rw [h1, fiberT_cons_sub f hf hfn hf0 (show 1 ≤ m + r by omega) s, hconv,
            ← hsum_pair.tsum_prod' hsum_inner']
        have hRHS : (∑' t : ℕ, if t ≤ s then fiberT f (m + 1) t * fiberT f r (s - t) else 0)
            = ∑' q : ℕ × ℕ, (if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0) := by
          have hconv2 : (∑' t : ℕ, if t ≤ s then fiberT f (m + 1) t * fiberT f r (s - t) else 0)
              = ∑' t : ℕ, ∑' b : ℕ, (if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0) := by
            apply tsum_congr
            intro t
            by_cases hle : t ≤ s
            · rw [if_pos hle, fiberT_cons_sub f hf hfn hf0 hm1 t, ← (hsum_shift t).tsum_mul_right]
              apply tsum_congr
              intro b
              rw [if_pos hle]
            · rw [if_neg hle]
              have hfun : (fun b : ℕ => if t ≤ s then f b * fiberT f m (t - b) * fiberT f r (s - t) else 0)
                  = fun _ => 0 := by
                funext b
                rw [if_neg hle]
              rw [hfun, tsum_zero]
          rw [hconv2, hsum_pairG.tsum_prod' hsum_fibG]
        have hlt_of_ne : ∀ (t' b : ℕ),
            (if t' ≤ s then f b * fiberT f m (t' - b) * fiberT f r (s - t') else 0) ≠ 0 → b < t' := by
          intro t' b hne
          by_contra hcon
          push_neg at hcon
          apply hne
          by_cases hle : t' ≤ s
          · rw [if_pos hle]
            have hsub : t' - b = 0 := by omega
            rw [hsub, fiberT_zero_sum f hf0 hm1, mul_zero, zero_mul]
          · rw [if_neg hle]
        have hi : Function.Injective
            (fun x : Function.support (fun q : ℕ × ℕ =>
              if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0) =>
              (x.1.2, x.1.1 - x.1.2)) := by
          intro ⟨⟨t₁, b₁⟩, h₁⟩ ⟨⟨t₂, b₂⟩, h₂⟩ h
          dsimp only at h
          have hb : b₁ = b₂ := congrArg Prod.fst h
          have ht : t₁ - b₁ = t₂ - b₂ := congrArg Prod.snd h
          have hl₁ : b₁ < t₁ := hlt_of_ne t₁ b₁ h₁
          have hl₂ : b₂ < t₂ := hlt_of_ne t₂ b₂ h₂
          have ht' : t₁ = t₂ := by omega
          exact Subtype.ext (Prod.ext ht' hb)
        have hf : Function.support (fun p : ℕ × ℕ =>
            if p.2 ≤ s - p.1 then f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2) else 0) ⊆
            Set.range (fun x : Function.support (fun q : ℕ × ℕ =>
              if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0) =>
              (x.1.2, x.1.1 - x.1.2)) := by
          intro p hp
          have hle : p.2 ≤ s - p.1 := by
            by_contra hcon
            have hzero : (if p.2 ≤ s - p.1 then f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2) else 0) = 0 :=
              if_neg hcon
            exact hp hzero
          have hprod : f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2) ≠ 0 := by
            intro hzero
            apply hp
            show (if p.2 ≤ s - p.1 then f p.1 * fiberT f m p.2 * fiberT f r (s - p.1 - p.2) else 0) = 0
            rw [if_pos hle, hzero]
          have hp1 : p.1 ≤ s := by
            by_contra hcon
            push_neg at hcon
            have hp2 : p.2 = 0 := by omega
            apply hprod
            rw [hp2, fiberT_zero_sum f hf0 hm1, mul_zero, zero_mul]
          have hGq : (if (p.2 + p.1) ≤ s then
              f p.1 * fiberT f m ((p.2 + p.1) - p.1) * fiberT f r (s - (p.2 + p.1)) else 0) ≠ 0 := by
            rw [if_pos (by omega : p.2 + p.1 ≤ s), Nat.add_sub_cancel]
            have hsub : s - (p.2 + p.1) = s - p.1 - p.2 := by omega
            rw [hsub]
            exact hprod
          exact ⟨⟨(p.2 + p.1, p.1), hGq⟩, by simp⟩
        have hfg : ∀ x : Function.support (fun q : ℕ × ℕ =>
            if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0),
            (if (x.1.2, x.1.1 - x.1.2).2 ≤ s - (x.1.2, x.1.1 - x.1.2).1 then
              f (x.1.2, x.1.1 - x.1.2).1 * fiberT f m (x.1.2, x.1.1 - x.1.2).2 *
                fiberT f r (s - (x.1.2, x.1.1 - x.1.2).1 - (x.1.2, x.1.1 - x.1.2).2) else 0)
            = (if x.1.1 ≤ s then f x.1.2 * fiberT f m (x.1.1 - x.1.2) * fiberT f r (s - x.1.1) else 0) := by
          intro ⟨⟨t', b⟩, hx⟩
          have hlt : b < t' := hlt_of_ne t' b hx
          have hle : t' ≤ s := by
            by_contra hcon
            have hzero : (if t' ≤ s then f b * fiberT f m (t' - b) * fiberT f r (s - t') else 0) = 0 :=
              if_neg hcon
            exact hx hzero
          show (if t' - b ≤ s - b then f b * fiberT f m (t' - b) * fiberT f r (s - b - (t' - b)) else 0)
              = (if t' ≤ s then f b * fiberT f m (t' - b) * fiberT f r (s - t') else 0)
          rw [if_pos (by omega : t' - b ≤ s - b), if_pos hle]
          have hsub : s - b - (t' - b) = s - t' := by omega
          rw [hsub]
        rw [hLHS, hRHS]
        exact tsum_eq_tsum_of_ne_zero_bij
          (fun x : Function.support (fun q : ℕ × ℕ =>
            if q.1 ≤ s then f q.2 * fiberT f m (q.1 - q.2) * fiberT f r (s - q.1) else 0) =>
            (x.1.2, x.1.1 - x.1.2)) hi hf hfg

/-- A `geomQ` fiber vanishes below its length (every draw is `≥ 1`). -/
lemma fiberT_geomQ_eq_zero_of_lt : ∀ (k s : ℕ), s < k → fiberT geomQ k s = 0 := by
  intro k
  induction k with
  | zero =>
    intro s h
    omega
  | succ k ih =>
    intro s hs
    by_cases hk : k = 0
    · subst hk
      rw [fiberT_one]
      have h0 : s = 0 := by omega
      rw [h0, geomQ_zero]
    · rw [fiberT_cons_sub geomQ summable_geomQ geomQ_nonneg geomQ_zero (show 1 ≤ k by omega) s]
      have hfun : (fun b : ℕ => geomQ b * fiberT geomQ k (s - b)) = fun _ => 0 := by
        funext b
        by_cases hb : b = 0
        · rw [hb, geomQ_zero, zero_mul]
        · have hlt : s - b < k := by omega
          rw [ih (s - b) hlt, mul_zero]
      rw [hfun, tsum_zero]

/-- Shifting a tsum by a constant. -/
lemma tsum_shift_add (G : ℕ → ℝ) (k : ℕ) :
    (∑' b, if k ≤ b then G b else 0) = ∑' c, G (c + k) := by
  apply tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support (fun c => G (c + k)) => x.1 + k)
  · intro ⟨c, _⟩ ⟨c', _⟩ h
    dsimp only at h
    have hcc : c = c' := by omega
    exact Subtype.ext hcc
  · intro b hb
    have hkb : k ≤ b := by
      by_contra hcon
      exact hb (by simp [hcon])
    have hG : G ((b - k) + k) ≠ 0 := by
      have h2 : (b - k) + k = b := by omega
      rw [h2]
      intro hGb
      exact hb (by simp [hkb, hGb])
    exact ⟨⟨(b - k), hG⟩, Nat.sub_add_cancel hkb⟩
  · intro ⟨c, hc⟩
    rw [if_pos (by omega : k ≤ c + k)]

/-- Summability of the `k`-fold Hold tsum summand. -/
lemma summable_holdSum (k : ℕ) (j l : ℕ) :
    Summable (fun bs : List (ℕ × ℕ) =>
      if bs.length = k ∧ bs.sum = (j, l) then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
  apply Summable.of_nonneg_of_le (f := fun bs : List (ℕ × ℕ) =>
    if bs.length = k then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0)
  · intro bs
    by_cases h : bs.length = k ∧ bs.sum = (j, l)
    · rw [if_pos h]
      exact List.prod_nonneg (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact holdProb_nonneg y.1 y.2)
    · rw [if_neg h]
  · intro bs
    by_cases h : bs.length = k ∧ bs.sum = (j, l)
    · rw [if_pos h, if_pos h.1]
    · rw [if_neg h]
      by_cases h2 : bs.length = k
      · rw [if_pos h2]
        exact List.prod_nonneg (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact holdProb_nonneg y.1 y.2)
      · rw [if_neg h2]
  · exact (pair_list_tsum_prod k).1

/-- The `b`-summand in the factor evaluation has finite support. -/
lemma summable_factor_b (a k j l : ℕ) :
    Summable (fun b : ℕ => if 3 ≤ b ∧ b ≤ l - 3 * k then
      fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc 3 (l - 3 * k))
  intro b hb
  exact if_neg (fun h => hb (Finset.mem_Icc.mpr h))

/-- The inner `b`-sum in the factor evaluation is a single `muB` fiber. -/
lemma factor_bsum (a k j l : ℕ) (ha : 1 ≤ a) (hak : a ≤ j - k) (hkl : 3 * (k + 1) ≤ l) :
    (∑' b : ℕ, if 3 ≤ b ∧ b ≤ l - 3 * k then
      fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0)
    = fiberT muB (j - k - 1) (l - 3 * (k + 1)) := by
  have hshift : (∑' b : ℕ, if 3 ≤ b ∧ b ≤ l - 3 * k then
        fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0)
      = ∑' c : ℕ, if c ≤ l - 3 * (k + 1) then
          fiberT muB (a - 1) c * fiberT muB (j - a - k) (l - 3 * (k + 1) - c) else 0 := by
    have h1 : (∑' b : ℕ, if 3 ≤ b ∧ b ≤ l - 3 * k then
          fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0)
        = ∑' b : ℕ, if 3 ≤ b then
            (if b ≤ l - 3 * k then fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0) else 0 := by
      apply tsum_congr
      intro b
      by_cases h3 : 3 ≤ b
      · rw [if_pos h3]
        by_cases hle : b ≤ l - 3 * k
        · rw [if_pos ⟨h3, hle⟩, if_pos hle]
        · rw [if_neg (fun h => hle h.2), if_neg hle]
      · rw [if_neg h3, if_neg (fun h => h3 h.1)]
    have h2 := tsum_shift_add (fun b : ℕ => if b ≤ l - 3 * k then
      fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0) 3
    rw [h1, h2]
    apply tsum_congr
    intro c
    by_cases hc : c ≤ l - 3 * (k + 1)
    · have hle : c + 3 ≤ l - 3 * k := by omega
      rw [if_pos hle, if_pos hc]
      have e1 : c + 3 - 3 = c := by omega
      have e2 : l - (c + 3) - 3 * k = l - 3 * (k + 1) - c := by omega
      rw [e1, e2]
    · have hle : ¬ (c + 3 ≤ l - 3 * k) := by omega
      rw [if_neg hle, if_neg hc]
  rw [hshift, ← fiberT_split muB muB_nonneg summable_muB muB_zero tsum_muB]
  have hidx : (a - 1) + (j - a - k) = j - k - 1 := by omega
  rw [hidx]

/-- The outer `a`-sum in the factor evaluation, `k ≥ 1` case. -/
lemma factor_asum (k j : ℕ) (hk : 1 ≤ k) (hj : k + 1 ≤ j) :
    (∑' a : ℕ, if 1 ≤ a ∧ a ≤ j - k then geomQ a * fiberT geomQ k (j - a) else 0)
    = fiberT geomQ (k + 1) j := by
  have hcongr : ∀ a : ℕ, (if 1 ≤ a ∧ a ≤ j - k then geomQ a * fiberT geomQ k (j - a) else 0)
      = geomQ a * fiberT geomQ k (j - a) := by
    intro a
    by_cases ha : 1 ≤ a ∧ a ≤ j - k
    · rw [if_pos ha]
    · rw [if_neg ha]
      by_cases h0 : a = 0
      · rw [h0, geomQ_zero, zero_mul]
      · have hlt : j - a < k := by omega
        rw [fiberT_geomQ_eq_zero_of_lt k (j - a) hlt, mul_zero]
  rw [tsum_congr hcongr, fiberT_cons_sub geomQ summable_geomQ geomQ_nonneg geomQ_zero hk j]

/-- The outer `a`-sum in the factor evaluation, `k = 0` case. -/
lemma factor_asum_zero (j : ℕ) (hj : 1 ≤ j) :
    (∑' a : ℕ, if 1 ≤ a ∧ a ≤ j then geomQ a * fiberT geomQ 0 (j - a) else 0)
    = fiberT geomQ 1 j := by
  rw [fiberT_one]
  rw [tsum_eq_single j]
  · rw [if_pos ⟨hj, Nat.le_refl j⟩, fiberT_zero]
    simp
  · intro a ha
    by_cases hguard : 1 ≤ a ∧ a ≤ j
    · rw [if_pos hguard]
      have hlt : a < j := by
        by_contra hcon
        push_neg at hcon
        apply ha
        omega
      rw [fiberT_zero, if_neg (by omega : j - a ≠ 0), mul_zero]
    · rw [if_neg hguard]

set_option maxHeartbeats 400000 in
lemma holdChernoff_factor : ∀ (k j l : ℕ),
    (∑' vs : List (ℕ × ℕ),
      if vs.length = k ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
      = if k ≤ j ∧ 3 * k ≤ l then fiberT geomQ k j * fiberT muB (j - k) (l - 3 * k) else 0 := by
  intro k
  induction k with
  | zero =>
    intro j l
    have hL : (∑' vs : List (ℕ × ℕ),
        if vs.length = 0 ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
        = if (j, l) = (0, 0) then 1 else 0 := by
      rw [tsum_eq_single []]
      · by_cases h : (j, l) = (0, 0)
        · rw [if_pos h, if_pos ⟨rfl, h.symm⟩]
          simp
        · rw [if_neg h]
          rw [if_neg (fun hcon => h (by simpa using hcon.2.symm))]
      · intro vs hvs
        by_cases hcond : vs.length = 0 ∧ vs.sum = (j, l)
        · exfalso
          apply hvs
          exact List.length_eq_zero_iff.mp hcond.1
        · rw [if_neg hcond]
    have hR : (if 0 ≤ j ∧ 3 * 0 ≤ l then fiberT geomQ 0 j * fiberT muB (j - 0) (l - 3 * 0) else 0)
        = if (j, l) = (0, 0) then 1 else 0 := by
      rw [if_pos ⟨Nat.zero_le j, Nat.zero_le l⟩]
      simp only [Nat.sub_zero, Nat.mul_zero]
      rw [fiberT_zero]
      by_cases hj : j = 0
      · subst hj
        rw [if_pos rfl, fiberT_zero]
        by_cases hl : l = 0
        · subst hl
          simp
        · rw [if_neg hl]
          simp [hl]
      · rw [if_neg hj]
        simp [hj]
    rw [hL, hR]
  | succ k ih =>
    intro j l
    have hsum : Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        if p.2.length = k ∧ p.1 + p.2.sum = (j, l) then
          (((p.1 :: p.2).map (fun v => holdProb v.1 v.2)).prod) else 0) := by
      apply Summable.of_nonneg_of_le (f := fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        holdProb p.1.1 p.1.2 * (if p.2.length = k then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0))
      · intro p
        by_cases h : p.2.length = k ∧ p.1 + p.2.sum = (j, l)
        · rw [if_pos h]
          exact List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2)
        · rw [if_neg h]
      · intro p
        by_cases h : p.2.length = k ∧ p.1 + p.2.sum = (j, l)
        · rw [if_pos h, if_pos h.1]
          simp [List.map_cons, List.prod_cons]
        · rw [if_neg h]
          by_cases h2 : p.2.length = k
          · rw [if_pos h2]
            exact mul_nonneg (holdProb_nonneg p.1.1 p.1.2) (List.prod_nonneg (fun x hx => by
              simp only [List.mem_map] at hx
              obtain ⟨y, _, rfl⟩ := hx
              exact holdProb_nonneg y.1 y.2))
          · rw [if_neg h2]
            simp
      · apply summable_mul_of_summable_norm (f := fun v : ℕ × ℕ => holdProb v.1 v.2)
          (g := fun bs : List (ℕ × ℕ) => if bs.length = k then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0)
        · have heq : (fun v : ℕ × ℕ => ‖holdProb v.1 v.2‖) = (fun v : ℕ × ℕ => holdProb v.1 v.2) := by
            funext v
            rw [Real.norm_eq_abs, abs_of_nonneg (holdProb_nonneg v.1 v.2)]
          rw [heq]
          exact summable_holdProb_pair
        · have heq : (fun bs : List (ℕ × ℕ) => ‖if bs.length = k then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0‖)
              = (fun bs : List (ℕ × ℕ) => if bs.length = k then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
            funext bs
            rw [Real.norm_eq_abs, abs_of_nonneg]
            by_cases h2 : bs.length = k
            · rw [if_pos h2]
              exact List.prod_nonneg (fun x hx => by
                simp only [List.mem_map] at hx
                obtain ⟨y, _, rfl⟩ := hx
                exact holdProb_nonneg y.1 y.2)
            · rw [if_neg h2]
          rw [heq]
          exact (pair_list_tsum_prod k).1
    have hsum_fib : ∀ v : ℕ × ℕ, Summable (fun bs : List (ℕ × ℕ) =>
        if bs.length = k ∧ v + bs.sum = (j, l) then
          (((v :: bs).map (fun v => holdProb v.1 v.2)).prod) else 0) := by
      intro v
      apply Summable.of_nonneg_of_le (f := fun bs : List (ℕ × ℕ) =>
        holdProb v.1 v.2 * (if bs.length = k then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0))
      · intro bs
        by_cases h : bs.length = k ∧ v + bs.sum = (j, l)
        · rw [if_pos h]
          exact List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2)
        · rw [if_neg h]
      · intro bs
        by_cases h : bs.length = k ∧ v + bs.sum = (j, l)
        · rw [if_pos h, if_pos h.1]
          simp [List.map_cons, List.prod_cons]
        · rw [if_neg h]
          by_cases h2 : bs.length = k
          · rw [if_pos h2]
            exact mul_nonneg (holdProb_nonneg v.1 v.2) (List.prod_nonneg (fun x hx => by
              simp only [List.mem_map] at hx
              obtain ⟨y, _, rfl⟩ := hx
              exact holdProb_nonneg y.1 y.2))
          · rw [if_neg h2]
            simp
      · exact (pair_list_tsum_prod k).1.mul_left (holdProb v.1 v.2)
    have hcons : (∑' vs : List (ℕ × ℕ), if vs.length = k + 1 ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
        = ∑' v : ℕ × ℕ, ∑' bs : List (ℕ × ℕ), if bs.length = k ∧ v + bs.sum = (j, l) then (((v :: bs).map (fun v => holdProb v.1 v.2)).prod) else 0 :=
      tsum_list_cons_pair _ k (j, l) hsum hsum_fib
    have hinner : ∀ v : ℕ × ℕ,
        (∑' bs : List (ℕ × ℕ), if bs.length = k ∧ v + bs.sum = (j, l) then
          (((v :: bs).map (fun v => holdProb v.1 v.2)).prod) else 0)
        = if v.1 ≤ j ∧ v.2 ≤ l then holdProb v.1 v.2 * (∑' bs : List (ℕ × ℕ),
            if bs.length = k ∧ bs.sum = (j - v.1, l - v.2) then
              ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) else 0 := by
      intro v
      by_cases hv : v.1 ≤ j ∧ v.2 ≤ l
      · rw [if_pos hv]
        have hcond : ∀ bs : List (ℕ × ℕ),
            (bs.length = k ∧ v + bs.sum = (j, l)) ↔ (bs.length = k ∧ bs.sum = (j - v.1, l - v.2)) := by
          intro bs
          constructor
          · intro h
            refine ⟨h.1, ?_⟩
            have hsum := h.2
            apply Prod.ext
            · show bs.sum.1 = j - v.1
              have h1 : v.1 + bs.sum.1 = j := congrArg Prod.fst hsum
              omega
            · show bs.sum.2 = l - v.2
              have h2 : v.2 + bs.sum.2 = l := congrArg Prod.snd hsum
              omega
          · intro h
            refine ⟨h.1, ?_⟩
            apply Prod.ext
            · show v.1 + bs.sum.1 = j
              have h1 : bs.sum.1 = j - v.1 := congrArg Prod.fst h.2
              omega
            · show v.2 + bs.sum.2 = l
              have h1 : bs.sum.2 = l - v.2 := congrArg Prod.snd h.2
              omega
        have hprod : ∀ bs : List (ℕ × ℕ),
            (if bs.length = k ∧ v + bs.sum = (j, l) then
              (((v :: bs).map (fun v => holdProb v.1 v.2)).prod) else 0)
            = holdProb v.1 v.2 * (if bs.length = k ∧ bs.sum = (j - v.1, l - v.2) then
                ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
          intro bs
          by_cases h : bs.length = k ∧ bs.sum = (j - v.1, l - v.2)
          · rw [if_pos h, if_pos ((hcond bs).mpr h)]
            simp [List.map_cons, List.prod_cons]
          · rw [if_neg h, if_neg (fun h' => h ((hcond bs).mp h')), mul_zero]
        rw [tsum_congr hprod, (summable_holdSum k (j - v.1) (l - v.2)).tsum_mul_left (holdProb v.1 v.2)]
      · rw [if_neg hv]
        have hfun : (fun bs : List (ℕ × ℕ) => if bs.length = k ∧ v + bs.sum = (j, l) then
            (((v :: bs).map (fun v => holdProb v.1 v.2)).prod) else 0) = fun _ => 0 := by
          funext bs
          rw [if_neg]
          intro h
          apply hv
          constructor
          · have h1 : v.1 + bs.sum.1 = j := congrArg Prod.fst h.2
            omega
          · have h2 : v.2 + bs.sum.2 = l := congrArg Prod.snd h.2
            omega
        rw [hfun, tsum_zero]
    have hIH : ∀ v : ℕ × ℕ, (if v.1 ≤ j ∧ v.2 ≤ l then holdProb v.1 v.2 * (∑' bs : List (ℕ × ℕ),
        if bs.length = k ∧ bs.sum = (j - v.1, l - v.2) then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) else 0)
      = if v.1 ≤ j ∧ v.2 ≤ l then holdProb v.1 v.2 * (if k ≤ j - v.1 ∧ 3 * k ≤ l - v.2 then
          fiberT geomQ k (j - v.1) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k) else 0) else 0 := by
      intro v
      by_cases hv : v.1 ≤ j ∧ v.2 ≤ l
      · rw [if_pos hv, if_pos hv, ih (j - v.1) (l - v.2)]
      · rw [if_neg hv, if_neg hv]
    rw [hcons, tsum_congr hinner, tsum_congr hIH]
    by_cases hfin : k + 1 ≤ j ∧ 3 * (k + 1) ≤ l
    · rw [if_pos hfin]
      have hexp : ∀ v : ℕ × ℕ,
          (if v.1 ≤ j ∧ v.2 ≤ l then holdProb v.1 v.2 * (if k ≤ j - v.1 ∧ 3 * k ≤ l - v.2 then
            fiberT geomQ k (j - v.1) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k) else 0) else 0)
          = if 1 ≤ v.1 ∧ 3 ≤ v.2 ∧ v.1 ≤ j - k ∧ v.2 ≤ l - 3 * k then
              geomQ v.1 * fiberT geomQ k (j - v.1) *
                (fiberT muB (v.1 - 1) (v.2 - 3) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k))
            else 0 := by
        intro v
        by_cases hguard : 1 ≤ v.1 ∧ 3 ≤ v.2 ∧ v.1 ≤ j - k ∧ v.2 ≤ l - 3 * k
        · have h1 : 1 ≤ v.1 := hguard.1
          have h2 : 3 ≤ v.2 := hguard.2.1
          have h3 : v.1 ≤ j - k := hguard.2.2.1
          have h4 : v.2 ≤ l - 3 * k := hguard.2.2.2
          rw [if_pos hguard]
          have hv : v.1 ≤ j ∧ v.2 ≤ l := ⟨by omega, by omega⟩
          have hih : k ≤ j - v.1 ∧ 3 * k ≤ l - v.2 := ⟨by omega, by omega⟩
          rw [if_pos hv, if_pos hih, holdProb_eq_geomQ_fiberT v.1 v.2 h1 h2]
          ring
        · rw [if_neg hguard]
          by_cases hv : v.1 ≤ j ∧ v.2 ≤ l
          · rw [if_pos hv]
            by_cases hih : k ≤ j - v.1 ∧ 3 * k ≤ l - v.2
            · rw [if_pos hih]
              by_cases h1 : 1 ≤ v.1
              · have h2 : v.2 < 3 := by
                  by_contra hcon
                  push_neg at hcon
                  exact hguard ⟨h1, hcon, by omega, by omega⟩
                rw [holdProb_eq_zero_of_lt_three v.1 v.2 h1 h2]
                simp
              · have h10 : v.1 = 0 := by omega
                rw [h10, holdProb_zero]
                simp
            · rw [if_neg hih]
              simp
          · rw [if_neg hv]
      rw [tsum_congr hexp]
      have hFsum : Summable (fun v : ℕ × ℕ => if 1 ≤ v.1 ∧ 3 ≤ v.2 ∧ v.1 ≤ j - k ∧ v.2 ≤ l - 3 * k then
          geomQ v.1 * fiberT geomQ k (j - v.1) * (fiberT muB (v.1 - 1) (v.2 - 3) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k)) else 0) := by
        apply Summable.of_nonneg_of_le (f := fun v : ℕ × ℕ => holdProb v.1 v.2)
        · intro v
          by_cases h : 1 ≤ v.1 ∧ 3 ≤ v.2 ∧ v.1 ≤ j - k ∧ v.2 ≤ l - 3 * k
          · rw [if_pos h]
            exact mul_nonneg (mul_nonneg (geomQ_nonneg v.1) (fiberT_nonneg geomQ geomQ_nonneg k (j - v.1)))
              (mul_nonneg (fiberT_nonneg muB muB_nonneg (v.1 - 1) (v.2 - 3)) (fiberT_nonneg muB muB_nonneg (j - v.1 - k) (l - v.2 - 3 * k)))
          · rw [if_neg h]
        · intro v
          by_cases h : 1 ≤ v.1 ∧ 3 ≤ v.2 ∧ v.1 ≤ j - k ∧ v.2 ≤ l - 3 * k
          · rw [if_pos h]
            obtain ⟨h1, h2, -, -⟩ := h
            have hle1 : fiberT geomQ k (j - v.1) ≤ 1 := fiberT_le_one geomQ geomQ_nonneg summable_geomQ tsum_geomQ k (j - v.1)
            have hle2 : fiberT muB (j - v.1 - k) (l - v.2 - 3 * k) ≤ 1 := fiberT_le_one muB muB_nonneg summable_muB tsum_muB (j - v.1 - k) (l - v.2 - 3 * k)
            have hnn : 0 ≤ holdProb v.1 v.2 := holdProb_nonneg v.1 v.2
            calc geomQ v.1 * fiberT geomQ k (j - v.1) * (fiberT muB (v.1 - 1) (v.2 - 3) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k))
                = holdProb v.1 v.2 * fiberT geomQ k (j - v.1) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k) := by
                  rw [holdProb_eq_geomQ_fiberT v.1 v.2 h1 h2]; ring
              _ ≤ holdProb v.1 v.2 * 1 * 1 := by
                  apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_left hle1 hnn
                  · exact hle2
                  · exact fiberT_nonneg muB muB_nonneg (j - v.1 - k) (l - v.2 - 3 * k)
                  · exact mul_nonneg hnn zero_le_one
              _ = holdProb v.1 v.2 := by ring
          · rw [if_neg h]
            exact holdProb_nonneg v.1 v.2
        · exact summable_holdProb_pair
      have hFfib : ∀ a : ℕ, Summable (fun b : ℕ => if 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k then
          geomQ a * fiberT geomQ k (j - a) * (fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k)) else 0) := by
        intro a
        apply Summable.of_nonneg_of_le (f := fun b : ℕ => holdProb a b)
        · intro b
          by_cases h : 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k
          · rw [if_pos h]
            exact mul_nonneg (mul_nonneg (geomQ_nonneg a) (fiberT_nonneg geomQ geomQ_nonneg k (j - a)))
              (mul_nonneg (fiberT_nonneg muB muB_nonneg (a - 1) (b - 3)) (fiberT_nonneg muB muB_nonneg (j - a - k) (l - b - 3 * k)))
          · rw [if_neg h]
        · intro b
          by_cases h : 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k
          · rw [if_pos h]
            obtain ⟨h1, h2, -, -⟩ := h
            have hle1 : fiberT geomQ k (j - a) ≤ 1 := fiberT_le_one geomQ geomQ_nonneg summable_geomQ tsum_geomQ k (j - a)
            have hle2 : fiberT muB (j - a - k) (l - b - 3 * k) ≤ 1 := fiberT_le_one muB muB_nonneg summable_muB tsum_muB (j - a - k) (l - b - 3 * k)
            have hnn : 0 ≤ holdProb a b := holdProb_nonneg a b
            calc geomQ a * fiberT geomQ k (j - a) * (fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k))
                = holdProb a b * fiberT geomQ k (j - a) * fiberT muB (j - a - k) (l - b - 3 * k) := by
                  rw [holdProb_eq_geomQ_fiberT a b h1 h2]; ring
              _ ≤ holdProb a b * 1 * 1 := by
                  apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_left hle1 hnn
                  · exact hle2
                  · exact fiberT_nonneg muB muB_nonneg (j - a - k) (l - b - 3 * k)
                  · exact mul_nonneg hnn zero_le_one
              _ = holdProb a b := by ring
          · rw [if_neg h]
            exact holdProb_nonneg a b
        · by_cases ha : 1 ≤ a
          · exact holdProb_summable_j a ha
          · have h0 : a = 0 := by omega
            have hfun : (fun b : ℕ => holdProb a b) = fun _ => 0 := by
              funext b
              rw [h0, holdProb_zero]
            rw [hfun]
            exact summable_zero
      rw [hFsum.tsum_prod' hFfib]
      have hbsum : ∀ a : ℕ, (∑' b : ℕ, if 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k then
          geomQ a * fiberT geomQ k (j - a) * (fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k)) else 0)
          = (if 1 ≤ a ∧ a ≤ j - k then geomQ a * fiberT geomQ k (j - a) else 0) * fiberT muB (j - k - 1) (l - 3 * (k + 1)) := by
        intro a
        by_cases ha : 1 ≤ a ∧ a ≤ j - k
        · rw [if_pos ha]
          have hF : ∀ b : ℕ, (if 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k then
              geomQ a * fiberT geomQ k (j - a) * (fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k)) else 0)
              = geomQ a * fiberT geomQ k (j - a) *
                (if 3 ≤ b ∧ b ≤ l - 3 * k then fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k) else 0) := by
            intro b
            by_cases hb : 3 ≤ b ∧ b ≤ l - 3 * k
            · have hguard : 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k := ⟨ha.1, hb.1, ha.2, hb.2⟩
              rw [if_pos hguard, if_pos hb]
            · have hguard : ¬ (1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k) := by
                intro h
                exact hb ⟨h.2.1, h.2.2.2⟩
              rw [if_neg hguard, if_neg hb, mul_zero]
          rw [tsum_congr hF, (summable_factor_b a k j l).tsum_mul_left (geomQ a * fiberT geomQ k (j - a)),
            factor_bsum a k j l ha.1 ha.2 hfin.2]
        · rw [if_neg ha]
          have hfun : (fun b : ℕ => if 1 ≤ a ∧ 3 ≤ b ∧ a ≤ j - k ∧ b ≤ l - 3 * k then
              geomQ a * fiberT geomQ k (j - a) * (fiberT muB (a - 1) (b - 3) * fiberT muB (j - a - k) (l - b - 3 * k)) else 0) = fun _ => 0 := by
            funext b
            rw [if_neg (fun h => ha ⟨h.1, h.2.2.1⟩)]
          rw [hfun, tsum_zero]
          simp
      rw [tsum_congr hbsum]
      have hAsum : Summable (fun a : ℕ => if 1 ≤ a ∧ a ≤ j - k then geomQ a * fiberT geomQ k (j - a) else 0) := by
        apply Summable.of_nonneg_of_le (f := geomQ)
        · intro a
          by_cases h : 1 ≤ a ∧ a ≤ j - k
          · rw [if_pos h]
            exact mul_nonneg (geomQ_nonneg a) (fiberT_nonneg geomQ geomQ_nonneg k (j - a))
          · rw [if_neg h]
        · intro a
          by_cases h : 1 ≤ a ∧ a ≤ j - k
          · rw [if_pos h]
            calc geomQ a * fiberT geomQ k (j - a) ≤ geomQ a * 1 :=
                  mul_le_mul_of_nonneg_left (fiberT_le_one geomQ geomQ_nonneg summable_geomQ tsum_geomQ k (j - a)) (geomQ_nonneg a)
              _ = geomQ a := mul_one _
          · rw [if_neg h]
            exact geomQ_nonneg a
        · exact summable_geomQ
      rw [hAsum.tsum_mul_right (fiberT muB (j - k - 1) (l - 3 * (k + 1)))]
      by_cases hk0 : k = 0
      · rw [hk0]
        simp only [Nat.sub_zero]
        rw [factor_asum_zero j (by omega : 1 ≤ j)]
      · have hk1 : 1 ≤ k := by omega
        rw [factor_asum k j hk1 hfin.1]
        have e1 : j - k - 1 = j - (k + 1) := by omega
        rw [e1]
    · rw [if_neg hfin]
      have hzero : ∀ v : ℕ × ℕ, (if v.1 ≤ j ∧ v.2 ≤ l then holdProb v.1 v.2 * (if k ≤ j - v.1 ∧ 3 * k ≤ l - v.2 then
          fiberT geomQ k (j - v.1) * fiberT muB (j - v.1 - k) (l - v.2 - 3 * k) else 0) else 0) = 0 := by
        intro v
        by_cases hv : v.1 ≤ j ∧ v.2 ≤ l
        · rw [if_pos hv]
          by_cases hih : k ≤ j - v.1 ∧ 3 * k ≤ l - v.2
          · rw [if_pos hih]
            by_cases h1 : 1 ≤ v.1
            · by_cases h2 : 3 ≤ v.2
              · exfalso
                apply hfin
                constructor
                · omega
                · omega
              · rw [holdProb_eq_zero_of_lt_three v.1 v.2 h1 (by omega : v.2 < 3)]
                simp
            · have h10 : v.1 = 0 := by omega
              rw [h10, holdProb_zero]
              simp
          · rw [if_neg hih]
            simp
        · rw [if_neg hv]
      rw [tsum_congr hzero, tsum_zero]

/-! ### μB MGF, mean and second moment. -/

noncomputable def nuB_mgf (θ : ℝ) : ℝ := (Real.exp (4 * θ) + Real.exp (5 * θ)) / 2

noncomputable def muB_mgf (θ : ℝ) : ℝ := (1 / 3) * nuB_mgf θ + (2 / 3) * tauB_mgf θ

lemma summable_nuB_r (r : ℝ) : Summable (fun b : ℕ => nuB b * r ^ b) := by
  have heq : (fun b : ℕ => nuB b * r ^ b)
      = (fun b : ℕ => (1 / 2 : ℝ) * (if b = 4 then r ^ 4 else 0)
          + (1 / 2 : ℝ) * (if b = 5 then r ^ 5 else 0)) := by
    funext b
    unfold nuB
    by_cases h4 : b = 4
    · rw [h4]; simp
    · by_cases h5 : b = 5
      · rw [h5]; simp
      · simp [h4, h5]
  rw [heq]
  exact ((summable_of_ne_finset_zero (s := ({4} : Finset ℕ)) (by
    intro b hb; rw [Finset.mem_singleton] at hb; rw [if_neg hb])).mul_left (1 / 2 : ℝ)).add
    ((summable_of_ne_finset_zero (s := ({5} : Finset ℕ)) (by
    intro b hb; rw [Finset.mem_singleton] at hb; rw [if_neg hb])).mul_left (1 / 2 : ℝ))

lemma tsum_nuB_r (r : ℝ) : (∑' b : ℕ, nuB b * r ^ b) = (r ^ 4 + r ^ 5) / 2 := by
  have h4 : (∑' b : ℕ, (if b = 4 then r ^ 4 else (0:ℝ))) = r ^ 4 := by
    rw [tsum_eq_single 4 (by intro b hb; rw [if_neg hb])]; simp
  have h5 : (∑' b : ℕ, (if b = 5 then r ^ 5 else (0:ℝ))) = r ^ 5 := by
    rw [tsum_eq_single 5 (by intro b hb; rw [if_neg hb])]; simp
  have heq : (fun b : ℕ => nuB b * r ^ b)
      = (fun b : ℕ => (1 / 2 : ℝ) * (if b = 4 then r ^ 4 else 0)
          + (1 / 2 : ℝ) * (if b = 5 then r ^ 5 else 0)) := by
    funext b
    unfold nuB
    by_cases h4b : b = 4
    · rw [h4b]; simp
    · by_cases h5b : b = 5
      · rw [h5b]; simp
      · simp [h4b, h5b]
  rw [heq, Summable.tsum_add
    ((summable_of_ne_finset_zero (s := ({4} : Finset ℕ)) (by
      intro b hb; rw [Finset.mem_singleton] at hb; rw [if_neg hb])).mul_left (1 / 2 : ℝ))
    ((summable_of_ne_finset_zero (s := ({5} : Finset ℕ)) (by
      intro b hb; rw [Finset.mem_singleton] at hb; rw [if_neg hb])).mul_left (1 / 2 : ℝ)),
    Summable.tsum_mul_left _ (summable_of_ne_finset_zero (s := ({4} : Finset ℕ)) (by
      intro b hb; rw [Finset.mem_singleton] at hb; rw [if_neg hb])),
    Summable.tsum_mul_left _ (summable_of_ne_finset_zero (s := ({5} : Finset ℕ)) (by
      intro b hb; rw [Finset.mem_singleton] at hb; rw [if_neg hb])), h4, h5]
  ring

lemma summable_b_nuB : Summable (fun b : ℕ => (b : ℝ) * nuB b) := by
  have heq : (fun b : ℕ => (b : ℝ) * nuB b)
      = (fun b : ℕ => (2 : ℝ) * (if b = 4 then (1:ℝ) else 0)
          + (5 / 2 : ℝ) * (if b = 5 then (1:ℝ) else 0)) := by
    funext b
    unfold nuB
    by_cases h4 : b = 4
    · rw [h4]; norm_num
    · by_cases h5 : b = 5
      · rw [h5]; norm_num
      · rw [if_neg h4, if_neg h5]; simp
  rw [heq]
  exact ((summable_ite_single 4).mul_left 2).add ((summable_ite_single 5).mul_left (5 / 2))

lemma tsum_b_nuB : (∑' b : ℕ, (b : ℝ) * nuB b) = 9 / 2 := by
  have h4 : (∑' b : ℕ, (if b = 4 then (1:ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 4 (by intro b hb; rw [ite_eq_right]; exact fun h => hb (by omega))]; simp
  have h5 : (∑' b : ℕ, (if b = 5 then (1:ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 5 (by intro b hb; rw [ite_eq_right]; exact fun h => hb (by omega))]; simp
  have heq : (fun b : ℕ => (b : ℝ) * nuB b)
      = (fun b : ℕ => (2 : ℝ) * (if b = 4 then (1:ℝ) else 0)
          + (5 / 2 : ℝ) * (if b = 5 then (1:ℝ) else 0)) := by
    funext b
    unfold nuB
    by_cases h4b : b = 4
    · rw [h4b]; norm_num
    · by_cases h5b : b = 5
      · rw [h5b]; norm_num
      · simp [h4b, h5b]
  rw [heq, Summable.tsum_add ((summable_ite_single 4).mul_left 2)
    ((summable_ite_single 5).mul_left (5 / 2)),
    (summable_ite_single 4).tsum_mul_left, (summable_ite_single 5).tsum_mul_left, h4, h5]
  norm_num

lemma summable_muB_r (r : ℝ) (hr0 : 0 < r) (hr1 : r < 2) :
    Summable (fun b : ℕ => muB b * r ^ b) := by
  have heq : (fun b : ℕ => muB b * r ^ b)
      = (fun b : ℕ => (1 / 3 : ℝ) * (nuB b * r ^ b) + (2 / 3 : ℝ) * (tauB b * r ^ b)) := by
    funext b
    rw [muB_mixture]
    ring
  rw [heq]
  exact ((summable_nuB_r r).mul_left (1 / 3)).add ((summable_tauB_r r hr0 hr1).mul_left (2 / 3))

lemma muB_mgf_eq (θ : ℝ) (hθ : θ < Real.log 2) :
    (∑' b : ℕ, muB b * (Real.exp θ) ^ b) = muB_mgf θ := by
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hnu : (∑' b : ℕ, nuB b * (Real.exp θ) ^ b) = nuB_mgf θ := by
    rw [tsum_nuB_r]
    unfold nuB_mgf
    have e4 : (Real.exp θ) ^ 4 = Real.exp (4 * θ) := (Real.exp_nat_mul θ 4).symm
    have e5 : (Real.exp θ) ^ 5 = Real.exp (5 * θ) := (Real.exp_nat_mul θ 5).symm
    rw [e4, e5]
  have heq : (fun b : ℕ => muB b * (Real.exp θ) ^ b)
      = (fun b : ℕ => (1 / 3 : ℝ) * (nuB b * (Real.exp θ) ^ b)
          + (2 / 3 : ℝ) * (tauB b * (Real.exp θ) ^ b)) := by
    funext b
    rw [muB_mixture]
    ring
  rw [heq, Summable.tsum_add ((summable_nuB_r _).mul_left (1 / 3))
    ((summable_tauB_r _ (Real.exp_pos θ) hexp2).mul_left (2 / 3)),
    (summable_nuB_r _).tsum_mul_left, (summable_tauB_r _ (Real.exp_pos θ) hexp2).tsum_mul_left,
    hnu, tauB_mgf_eq θ hθ]
  rfl

lemma muB_mgf_pos (θ : ℝ) (hθ : θ < Real.log 2) : 0 < muB_mgf θ := by
  rw [← muB_mgf_eq θ hθ]
  have hsum := summable_muB_r (Real.exp θ) (Real.exp_pos θ) (by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ)
  have h4 : muB 4 * (Real.exp θ) ^ 4 ≤ ∑' b : ℕ, muB b * (Real.exp θ) ^ b := by
    apply hsum.le_tsum 4
    intro j _
    exact mul_nonneg (muB_nonneg j) (by positivity)
  have h4pos : 0 < muB 4 * (Real.exp θ) ^ 4 := by
    rw [muB_four]; positivity
  linarith [h4, h4pos]

lemma summable_b_muB : Summable (fun b : ℕ => (b : ℝ) * muB b) := by
  have heq : (fun b : ℕ => (b : ℝ) * muB b)
      = (fun b : ℕ => (1 / 3 : ℝ) * ((b : ℝ) * nuB b) + (2 / 3 : ℝ) * ((b : ℝ) * tauB b)) := by
    funext b
    rw [muB_mixture]
    ring
  rw [heq]
  exact (summable_b_nuB.mul_left (1 / 3)).add (summable_b_tauB.mul_left (2 / 3))

lemma tsum_b_muB : (∑' b : ℕ, (b : ℝ) * muB b) = 13 / 3 := by
  have heq : (fun b : ℕ => (b : ℝ) * muB b)
      = (fun b : ℕ => (1 / 3 : ℝ) * ((b : ℝ) * nuB b) + (2 / 3 : ℝ) * ((b : ℝ) * tauB b)) := by
    funext b
    rw [muB_mixture]
    ring
  rw [heq, Summable.tsum_add (summable_b_nuB.mul_left (1 / 3))
    (summable_b_tauB.mul_left (2 / 3)), summable_b_nuB.tsum_mul_left,
    summable_b_tauB.tsum_mul_left, tsum_b_nuB, tsum_b_tauB]
  norm_num

/-! ### μB and νB tilts, and the μB tilt identity. -/

noncomputable def muB_tilt (θ : ℝ) (b : ℕ) : ℝ :=
  muB b * Real.exp (θ * (b : ℝ)) / muB_mgf θ

lemma muB_tilt_nonneg (θ : ℝ) (hθ : θ < Real.log 2) (b : ℕ) : 0 ≤ muB_tilt θ b := by
  unfold muB_tilt
  apply div_nonneg _ (le_of_lt (muB_mgf_pos θ hθ))
  exact mul_nonneg (muB_nonneg b) (Real.exp_nonneg _)

lemma muB_tilt_zero (θ : ℝ) (hθ : θ < Real.log 2) : muB_tilt θ 0 = 0 := by
  unfold muB_tilt
  rw [muB_zero]
  simp

lemma summable_muB_tilt (θ : ℝ) (hθ : θ < Real.log 2) : Summable (muB_tilt θ) := by
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum : Summable (fun b : ℕ => muB b * (Real.exp θ) ^ b) :=
    summable_muB_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have heq : muB_tilt θ = fun b : ℕ => (muB b * (Real.exp θ) ^ b) / muB_mgf θ := by
    funext b
    unfold muB_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  rw [heq]
  exact hsum.div_const _

lemma tsum_muB_tilt (θ : ℝ) (hθ : θ < Real.log 2) : (∑' b : ℕ, muB_tilt θ b) = 1 := by
  have hM : muB_mgf θ ≠ 0 := ne_of_gt (muB_mgf_pos θ hθ)
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum : Summable (fun b : ℕ => muB b * (Real.exp θ) ^ b) :=
    summable_muB_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have heq : muB_tilt θ = fun b : ℕ => (muB b * (Real.exp θ) ^ b) / muB_mgf θ := by
    funext b
    unfold muB_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  have heq2 : (fun b : ℕ => muB b * (Real.exp θ) ^ b / muB_mgf θ)
      = fun b : ℕ => (muB_mgf θ)⁻¹ * (muB b * (Real.exp θ) ^ b) := by
    funext b; rw [div_eq_inv_mul]
  rw [heq, heq2, hsum.tsum_mul_left, muB_mgf_eq θ hθ, inv_mul_cancel₀ hM]

noncomputable def nuB_tilt (θ : ℝ) (b : ℕ) : ℝ :=
  nuB b * Real.exp (θ * (b : ℝ)) / nuB_mgf θ

lemma nuB_mgf_pos (θ : ℝ) : 0 < nuB_mgf θ := by
  unfold nuB_mgf
  positivity

lemma nuB_tilt_nonneg (θ : ℝ) (b : ℕ) : 0 ≤ nuB_tilt θ b := by
  unfold nuB_tilt
  apply div_nonneg _ (le_of_lt (nuB_mgf_pos θ))
  exact mul_nonneg (nuB_nonneg b) (Real.exp_nonneg _)

lemma nuB_zero : nuB 0 = 0 := by simp [nuB]

lemma nuB_tilt_zero (θ : ℝ) : nuB_tilt θ 0 = 0 := by
  unfold nuB_tilt
  rw [nuB_zero]
  simp

lemma summable_nuB_tilt (θ : ℝ) : Summable (nuB_tilt θ) := by
  have hsum : Summable (fun b : ℕ => nuB b * (Real.exp θ) ^ b) := summable_nuB_r _
  have heq : nuB_tilt θ = fun b : ℕ => (nuB b * (Real.exp θ) ^ b) / nuB_mgf θ := by
    funext b
    unfold nuB_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  rw [heq]
  exact hsum.div_const _

lemma tsum_nuB_tilt (θ : ℝ) : (∑' b : ℕ, nuB_tilt θ b) = 1 := by
  have hM : nuB_mgf θ ≠ 0 := ne_of_gt (nuB_mgf_pos θ)
  have hsum : Summable (fun b : ℕ => nuB b * (Real.exp θ) ^ b) := summable_nuB_r _
  have heq : nuB_tilt θ = fun b : ℕ => (nuB b * (Real.exp θ) ^ b) / nuB_mgf θ := by
    funext b
    unfold nuB_tilt
    rw [mul_comm θ (b:ℝ), Real.exp_nat_mul]
  have heq2 : (fun b : ℕ => nuB b * (Real.exp θ) ^ b / nuB_mgf θ)
      = fun b : ℕ => (nuB_mgf θ)⁻¹ * (nuB b * (Real.exp θ) ^ b) := by
    funext b; rw [div_eq_inv_mul]
  have hnu : (∑' b : ℕ, nuB b * (Real.exp θ) ^ b) = nuB_mgf θ := by
    rw [tsum_nuB_r]
    unfold nuB_mgf
    have e4 : (Real.exp θ) ^ 4 = Real.exp (4 * θ) := (Real.exp_nat_mul θ 4).symm
    have e5 : (Real.exp θ) ^ 5 = Real.exp (5 * θ) := (Real.exp_nat_mul θ 5).symm
    rw [e4, e5]
  rw [heq, heq2, hsum.tsum_mul_left, hnu, inv_mul_cancel₀ hM]

/-- The tilted μB is the mixture of the tilted νB and tilted τB. -/
lemma muB_tilt_mixture (θ : ℝ) (hθ : θ < Real.log 2) (b : ℕ) :
    muB_tilt θ b = ((1 / 3) * nuB_mgf θ / muB_mgf θ) * nuB_tilt θ b
      + (1 - (1 / 3) * nuB_mgf θ / muB_mgf θ) * tauB_tilt θ b := by
  have hM : muB_mgf θ ≠ 0 := ne_of_gt (muB_mgf_pos θ hθ)
  have hN : nuB_mgf θ ≠ 0 := ne_of_gt (nuB_mgf_pos θ)
  have hT : tauB_mgf θ ≠ 0 := ne_of_gt (tauB_mgf_pos θ hθ)
  unfold muB_tilt nuB_tilt tauB_tilt
  rw [muB_mixture]
  field_simp
  unfold muB_mgf
  ring

lemma muB_tilt_identity (θ : ℝ) (hθ : θ < Real.log 2) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT muB n u = Real.exp (-θ * (u:ℝ)) * (muB_mgf θ) ^ n * fiberT (muB_tilt θ) n u := by
  have hM : muB_mgf θ ≠ 0 := ne_of_gt (muB_mgf_pos θ hθ)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro u
    rw [fiberT_one, fiberT_one]
    show muB u = Real.exp (-θ * (u:ℝ)) * (muB_mgf θ) ^ 1 * muB_tilt θ u
    have hexp : Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (u:ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [pow_one]
    calc muB u = Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (u:ℝ)) * muB u := by
            rw [hexp]; simp
      _ = Real.exp (-θ * (u:ℝ)) * (muB_mgf θ) * muB_tilt θ u := by
            unfold muB_tilt
            rw [mul_assoc (Real.exp (-θ * (u:ℝ))) (muB_mgf θ)
              (muB u * Real.exp (θ * (u:ℝ)) / muB_mgf θ), mul_div_cancel₀ _ hM]
            ring
  | succ n hn ih =>
    intro u
    rw [fiberT_cons_sub muB summable_muB muB_nonneg muB_zero hn u,
      fiberT_cons_sub (muB_tilt θ) (summable_muB_tilt θ hθ) (muB_tilt_nonneg θ hθ)
        (muB_tilt_zero θ hθ) hn u]
    have hsum1 : Summable (fun b : ℕ => muB b * fiberT muB n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := muB)
      · intro b
        exact mul_nonneg (muB_nonneg b) (fiberT_nonneg muB muB_nonneg n (u - b))
      · intro b
        calc muB b * fiberT muB n (u - b) ≤ muB b * 1 :=
              mul_le_mul_of_nonneg_left
                (fiberT_le_one muB muB_nonneg summable_muB tsum_muB n (u - b)) (muB_nonneg b)
          _ = muB b := mul_one _
      · exact summable_muB
    have hsum2 : Summable (fun b : ℕ => muB_tilt θ b * fiberT (muB_tilt θ) n (u - b)) := by
      apply Summable.of_nonneg_of_le (f := muB_tilt θ)
      · intro b
        exact mul_nonneg (muB_tilt_nonneg θ hθ b)
          (fiberT_nonneg (muB_tilt θ) (muB_tilt_nonneg θ hθ) n (u - b))
      · intro b
        calc muB_tilt θ b * fiberT (muB_tilt θ) n (u - b) ≤ muB_tilt θ b * 1 :=
              mul_le_mul_of_nonneg_left
                (fiberT_le_one (muB_tilt θ) (muB_tilt_nonneg θ hθ)
                  (summable_muB_tilt θ hθ) (tsum_muB_tilt θ hθ) n (u - b))
                (muB_tilt_nonneg θ hθ b)
          _ = muB_tilt θ b := mul_one _
      · exact summable_muB_tilt θ hθ
    have hpt : ∀ b : ℕ, muB b * fiberT muB n (u - b)
        = Real.exp (-θ * (u:ℝ)) * (muB_mgf θ) ^ (n + 1)
          * (muB_tilt θ b * fiberT (muB_tilt θ) n (u - b)) := by
      intro b
      by_cases hle : b ≤ u
      · have hcast : ((u - b : ℕ) : ℝ) = (u:ℝ) - (b:ℝ) := Nat.cast_sub hle
        have hih := ih (u - b)
        rw [hcast] at hih
        have hexp1 : Real.exp (-θ * ((u:ℝ) - (b:ℝ)))
            = Real.exp (-θ * (u:ℝ)) * Real.exp (θ * (b:ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have htilt : muB b * Real.exp (θ * (b:ℝ)) = muB_mgf θ * muB_tilt θ b := by
          unfold muB_tilt
          rw [mul_div_cancel₀ _ hM]
        calc muB b * fiberT muB n (u - b)
            = muB b * (Real.exp (-θ * ((u:ℝ) - (b:ℝ))) * (muB_mgf θ) ^ n
                * fiberT (muB_tilt θ) n (u - b)) := by rw [hih]
          _ = Real.exp (-θ * (u:ℝ)) * (muB b * Real.exp (θ * (b:ℝ))) * (muB_mgf θ) ^ n
                * fiberT (muB_tilt θ) n (u - b) := by
              rw [hexp1]; ring
          _ = Real.exp (-θ * (u:ℝ)) * (muB_mgf θ * muB_tilt θ b) * (muB_mgf θ) ^ n
                * fiberT (muB_tilt θ) n (u - b) := by rw [htilt]
          _ = Real.exp (-θ * (u:ℝ)) * (muB_mgf θ) ^ (n + 1)
                * (muB_tilt θ b * fiberT (muB_tilt θ) n (u - b)) := by
              rw [pow_succ]; ring
      · have hub : u - b = 0 := by omega
        rw [hub, fiberT_zero_sum muB muB_zero hn,
          fiberT_zero_sum (muB_tilt θ) (muB_tilt_zero θ hθ) hn]
        simp
    rw [tsum_congr hpt]
    exact hsum2.tsum_mul_left _


/-! ### The μB tilted peak. -/

/-- Convolution bound by the second component. -/
lemma convFiber_symm (B R : ℕ → ℝ)
    (hB : ∀ b, 0 ≤ B b) (hR : ∀ b, 0 ≤ R b)
    (hBs : Summable B) (hBsum : ∑' b, B b = 1)
    (hRs : Summable R) (hRsum : ∑' b, R b = 1)
    (C : ℝ) (hC : 0 ≤ C) (k m u : ℕ)
    (hRm : ∀ s, fiberT R m s ≤ C) :
    convFiber B R k m u ≤ C := by
  have hfin : convFiber B R k m u
      = ∑ s ∈ Finset.range (u + 1), fiberT B k s * fiberT R m (u - s) := by
    unfold convFiber
    rw [tsum_eq_sum (s := Finset.range (u + 1))]
    · apply Finset.sum_congr rfl
      intro s hs
      have hsle : s ≤ u := by
        have hmem := Finset.mem_range.mp hs
        omega
      rw [if_pos hsle]
    · intro s hs
      rw [if_neg (fun h => hs (Finset.mem_range.mpr (by omega)))]
  rw [hfin]
  have hsum_le : (∑ s ∈ Finset.range (u + 1), fiberT B k s) ≤ 1 := by
    calc (∑ s ∈ Finset.range (u + 1), fiberT B k s)
        ≤ ∑' s, fiberT B k s :=
          (summable_fiberT B hB hBs hBsum k).sum_le_tsum _ (fun s _ => fiberT_nonneg B hB k s)
      _ = 1 := fiberT_total B hB hBs hBsum k
  calc (∑ s ∈ Finset.range (u + 1), fiberT B k s * fiberT R m (u - s))
      ≤ ∑ s ∈ Finset.range (u + 1), fiberT B k s * C := by
        apply Finset.sum_le_sum
        intro s hs
        exact mul_le_mul_of_nonneg_left (hRm (u - s)) (fiberT_nonneg B hB k s)
    _ = (∑ s ∈ Finset.range (u + 1), fiberT B k s) * C := by
        rw [Finset.sum_mul]
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right hsum_le hC
    _ = C := one_mul _

lemma tauB_mgf_ge (θ : ℝ) (hθ : θ < Real.log 2) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (3/10 : ℝ) ≤ tauB_mgf θ := by
  rw [← tauB_mgf_eq θ hθ]
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθ
  have hsum := summable_tauB_r (Real.exp θ) (Real.exp_pos θ) hexp2
  have h2 : tauB 2 * (Real.exp θ) ^ 2 ≤ ∑' b : ℕ, tauB b * (Real.exp θ) ^ b := by
    apply hsum.le_tsum 2
    intro j _
    exact mul_nonneg (tauB_nonneg j) (by positivity)
  have hge : (3/10 : ℝ) ≤ tauB 2 * (Real.exp θ) ^ 2 := by
    have hneg : (3/5 : ℝ) ≤ Real.exp (-(1/2) : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      have h := one_div_le_one_div_of_le (Real.exp_pos (1/2 : ℝ)) exp_half_le_five_thirds
      have h53 : (1:ℝ) / (5/3) = 3/5 := by norm_num
      rwa [h53] at h
    have h1 : (3/5 : ℝ) ≤ Real.exp (2 * θ) :=
      le_trans hneg (Real.exp_le_exp.mpr (by linarith))
    have h2e : (Real.exp θ) ^ 2 = Real.exp (2 * θ) := (Real.exp_nat_mul θ 2).symm
    rw [tauB_two, h2e]
    have h3 : (1/2 : ℝ) * (3/5) ≤ (1/2) * Real.exp (2 * θ) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith [h3]
  linarith [h2, hge]

lemma nuB_mgf_le (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    nuB_mgf θ ≤ 7 / 2 := by
  unfold nuB_mgf
  have he1 : Real.exp (1:ℝ) ≤ 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have h4 : Real.exp (4 * θ) ≤ Real.exp (1:ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have h5 : Real.exp (5 * θ) ≤ Real.exp (1:ℝ) * Real.exp (1/4 : ℝ) := by
    have h51 : Real.exp (5 * θ) ≤ Real.exp (5/4 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have h52 : Real.exp (5/4 : ℝ) = Real.exp (1:ℝ) * Real.exp (1/4 : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h52] at h51
    exact h51
  have hq : Real.exp (1/4 : ℝ) ≤ 13/10 := exp_quarter_le
  have h5' : Real.exp (5 * θ) ≤ 39/10 := by
    calc Real.exp (5 * θ) ≤ Real.exp (1:ℝ) * Real.exp (1/4 : ℝ) := h5
      _ ≤ 3 * (13/10) := mul_le_mul he1 hq (Real.exp_nonneg _) (by norm_num)
      _ = 39/10 := by norm_num
  linarith [h4, h5', he1]

lemma muB_mgf_le (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    muB_mgf θ ≤ 13 / 2 := by
  unfold muB_mgf
  have hnu := nuB_mgf_le θ hθ1 hθ2
  have htau := tauB_mgf_le θ hθ1 hθ2
  linarith

lemma one_sub_q_ge (θ : ℝ) (hθ : θ < Real.log 2) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    (2/65 : ℝ) ≤ 1 - (1/3) * nuB_mgf θ / muB_mgf θ := by
  have hM : 0 < muB_mgf θ := muB_mgf_pos θ hθ
  have htau : (3/10 : ℝ) ≤ tauB_mgf θ := tauB_mgf_ge θ hθ hθ1 hθ2
  have hmu := muB_mgf_le θ hθ1 hθ2
  have hq : 1 - (1/3) * nuB_mgf θ / muB_mgf θ = ((2/3) * tauB_mgf θ) / muB_mgf θ := by
    field_simp
    unfold muB_mgf
    ring
  rw [hq, le_div_iff₀ hM]
  have h1 : (2/65 : ℝ) * muB_mgf θ ≤ (2/65) * (13/2) :=
    mul_le_mul_of_nonneg_left hmu (by norm_num)
  have h2 : (2/3 : ℝ) * tauB_mgf θ ≥ (2/3) * (3/10) :=
    mul_le_mul_of_nonneg_left htau (by norm_num)
  linarith [h1, h2]

/-- The tilted μB peak: `fiberT (muB_tilt θ) n u ≤ 15000 / √(n+1)`. -/
lemma muB_tilted_peak (θ : ℝ) (hθ : θ < Real.log 2) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    ∀ n : ℕ, 1 ≤ n → ∀ u : ℕ,
      fiberT (muB_tilt θ) n u ≤ 15000 / Real.sqrt ((n:ℝ) + 1) := by
  set q : ℝ := (1/3) * nuB_mgf θ / muB_mgf θ with hqdef
  have hM : 0 < muB_mgf θ := muB_mgf_pos θ hθ
  have hN : 0 < nuB_mgf θ := nuB_mgf_pos θ
  have hT : 0 < tauB_mgf θ := tauB_mgf_pos θ hθ
  have hq0 : 0 < q := by
    rw [hqdef]
    exact div_pos (mul_pos (by norm_num) hN) hM
  have hq1 : q ≤ 1 := by
    rw [hqdef, div_le_one hM]
    unfold muB_mgf
    have htnn : (0:ℝ) ≤ (2/3) * tauB_mgf θ := by positivity
    linarith
  have h1q0 : 0 < 1 - q := by
    have h := one_sub_q_ge θ hθ hθ1 hθ2
    rw [← hqdef] at h
    linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  have h1qge : (2/65 : ℝ) ≤ 1 - q := by
    have h := one_sub_q_ge θ hθ hθ1 hθ2
    rw [← hqdef] at h
    exact h
  intro n hn u
  have hfun : muB_tilt θ = fun b => q * nuB_tilt θ b + (1 - q) * tauB_tilt θ b := by
    funext b
    exact muB_tilt_mixture θ hθ b
  rw [hfun]
  rw [fiberT_mixture (nuB_tilt θ) (tauB_tilt θ) (summable_nuB_tilt θ)
    (nuB_tilt_nonneg θ) (nuB_tilt_zero θ) (tsum_nuB_tilt θ)
    (summable_tauB_tilt θ hθ) (tauB_tilt_nonneg θ hθ) (tauB_tilt_zero θ hθ)
    (tsum_tauB_tilt θ hθ) q (le_of_lt hq0) hq1 n hn u]
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by
    have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith
  have hsp : (0:ℝ) < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr hn1
  have hkey : ∀ k : ℕ, k ≤ n →
      convFiber (nuB_tilt θ) (tauB_tilt θ) k (n - k) u
        ≤ 2500 / Real.sqrt (((n - k : ℕ) : ℝ) + 1) := by
    intro k hk
    apply convFiber_symm (nuB_tilt θ) (tauB_tilt θ) (nuB_tilt_nonneg θ)
      (tauB_tilt_nonneg θ hθ) (summable_nuB_tilt θ) (tsum_nuB_tilt θ)
      (summable_tauB_tilt θ hθ) (tsum_tauB_tilt θ hθ)
      (2500 / Real.sqrt (((n - k : ℕ) : ℝ) + 1)) (by positivity) k (n - k) u
    intro s
    by_cases hkm : 1 ≤ n - k
    · exact tilted_peak θ hθ hθ1 hθ2 (n - k) hkm s
    · have hnk : n - k = 0 := by omega
      rw [hnk]
      have h0 : fiberT (tauB_tilt θ) 0 s = if s = 0 then 1 else 0 := fiberT_zero _ s
      rw [h0]
      by_cases hs : s = 0
      · rw [if_pos hs]
        have h1 : Real.sqrt (((0 : ℕ) : ℝ) + 1) = 1 := by simp
        rw [h1]
        norm_num
      · rw [if_neg hs]
        positivity
  calc (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k)
        * convFiber (nuB_tilt θ) (tauB_tilt θ) k (n - k) u)
      ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k)
        * (2500 / Real.sqrt (((n - k : ℕ) : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ _
        · exact hkey k (by have hmem := Finset.mem_range.mp hk; omega)
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hq0) _))
            (pow_nonneg (by linarith) _)
    _ = 2500 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k)
        / Real.sqrt (((n - k : ℕ) : ℝ) + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ = 2500 * ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (1 - q) ^ k * q ^ (n - k)
        / Real.sqrt ((k : ℝ) + 1) := by
        congr 1
        rw [← Finset.sum_range_reflect (fun j => (Nat.choose n j : ℝ) * (1 - q) ^ j * q ^ (n - j)
          / Real.sqrt ((j : ℝ) + 1)) (n + 1)]
        apply Finset.sum_congr rfl
        intro k hk
        have hk_le : k ≤ n := by have hmem := Finset.mem_range.mp hk; omega
        have e : n + 1 - 1 - k = n - k := by omega
        rw [e, Nat.sub_sub_self hk_le, Nat.choose_symm hk_le]
        ring
    _ ≤ 2500 * (1 / Real.sqrt (((n : ℝ) + 1) * (1 - q))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hrec := recip_sqrt_binom_sum (1 - q) h1q0 h1q1 n
        have heq : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (1 - q) ^ k * q ^ (n - k)
            / Real.sqrt ((k : ℝ) + 1))
            = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (1 - q) ^ k
              * (1 - (1 - q)) ^ (n - k) / Real.sqrt ((k : ℝ) + 1) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [show (1:ℝ) - (1 - q) = q by ring]
        rw [heq]
        exact hrec
    _ ≤ 15000 / Real.sqrt ((n : ℝ) + 1) := by
        have h1qpos : (0:ℝ) < 1 - q := h1q0
        have hsqrt2 : Real.sqrt (2/65 : ℝ) ≤ Real.sqrt (1 - q) := Real.sqrt_le_sqrt h1qge
        have hsq6 : (6 * Real.sqrt (2/65 : ℝ)) ^ 2 = 72/65 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/65)]
          norm_num
        have h6 : (1:ℝ) ≤ 6 * Real.sqrt (2/65 : ℝ) := by
          have hnn : (0:ℝ) ≤ 6 * Real.sqrt (2/65 : ℝ) := by positivity
          have hle : (1:ℝ) ^ 2 ≤ (6 * Real.sqrt (2/65 : ℝ)) ^ 2 := by
            rw [one_pow, hsq6]; norm_num
          exact (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hnn).mp hle
        have h6q : (1:ℝ) / 6 ≤ Real.sqrt (1 - q) := by
          have h6' : (1:ℝ) ≤ 6 * Real.sqrt (1 - q) :=
            le_trans h6 (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num))
          linarith
        have hT : Real.sqrt (((n : ℝ) + 1) * (1 - q))
            = Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 - q) :=
          Real.sqrt_mul (by positivity) _
        rw [hT, mul_one_div]
        rw [div_le_div_iff₀ (mul_pos hsp (Real.sqrt_pos.mpr h1qpos)) hsp]
        have h1 : (2500:ℝ) ≤ 15000 * Real.sqrt (1 - q) := by linarith [h6q]
        calc (2500:ℝ) * Real.sqrt ((n : ℝ) + 1)
            ≤ (15000 * Real.sqrt (1 - q)) * Real.sqrt ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = 15000 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (1 - q)) := by ring

/-! ### The μB tilted second moment, MGF envelope, and local bound. -/

lemma tsum_b2_nuB_rho :
    (∑' b : ℕ, (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b)
      = (16 * (Real.exp (1/4 : ℝ)) ^ 4 + 25 * (Real.exp (1/4 : ℝ)) ^ 5) / 2 := by
  have heq : (fun b : ℕ => (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b)
      = (fun b : ℕ => (8 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 4 * (if b = 4 then (1:ℝ) else 0)
          + (25 / 2 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 5 * (if b = 5 then (1:ℝ) else 0)) := by
    funext b
    unfold nuB
    by_cases h4 : b = 4
    · rw [h4]; norm_num
    · by_cases h5 : b = 5
      · rw [h5]; norm_num
      · rw [if_neg h4, if_neg h5]; simp
  have h4 : (∑' b : ℕ, (if b = 4 then (1:ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 4 (by intro b hb; rw [ite_eq_right]; exact fun h => hb (by omega))]; simp
  have h5 : (∑' b : ℕ, (if b = 5 then (1:ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 5 (by intro b hb; rw [ite_eq_right]; exact fun h => hb (by omega))]; simp
  rw [heq, Summable.tsum_add ((summable_ite_single 4).mul_left _)
    ((summable_ite_single 5).mul_left _),
    (summable_ite_single 4).tsum_mul_left, (summable_ite_single 5).tsum_mul_left, h4, h5]
  ring

lemma tsum_b2_nuB_rho_le :
    (∑' b : ℕ, (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b) ≤ 70 := by
  rw [tsum_b2_nuB_rho]
  have hq : Real.exp (1/4 : ℝ) ≤ 13/10 := exp_quarter_le
  have hq0 : (0:ℝ) ≤ Real.exp (1/4 : ℝ) := Real.exp_nonneg _
  have h4 : (Real.exp (1/4 : ℝ)) ^ 4 ≤ (13/10 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hq0 hq 4
  have h5 : (Real.exp (1/4 : ℝ)) ^ 5 ≤ (13/10 : ℝ) ^ 5 :=
    pow_le_pow_left₀ hq0 hq 5
  have hle : (16 * (Real.exp (1/4 : ℝ)) ^ 4 + 25 * (Real.exp (1/4 : ℝ)) ^ 5) / 2
      ≤ (16 * (13/10 : ℝ) ^ 4 + 25 * (13/10 : ℝ) ^ 5) / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    · exact add_le_add (mul_le_mul_of_nonneg_left h4 (by norm_num))
        (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have hnum : (16 * (13/10 : ℝ) ^ 4 + 25 * (13/10 : ℝ) ^ 5) / 2 ≤ 70 := by norm_num
  exact le_trans hle hnum

lemma summable_b2_muB_rho :
    Summable (fun b : ℕ => (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b) := by
  have heq : (fun b : ℕ => (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b)
      = (fun b : ℕ => (1 / 3 : ℝ) * ((b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b)
          + (2 / 3 : ℝ) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)) := by
    funext b
    rw [muB_mixture]
    ring
  have hsnu : Summable (fun b : ℕ => (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b) := by
    have heq2 : (fun b : ℕ => (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b)
        = (fun b : ℕ => (8 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 4 * (if b = 4 then (1:ℝ) else 0)
            + (25 / 2 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 5 * (if b = 5 then (1:ℝ) else 0)) := by
      funext b
      unfold nuB
      by_cases h4 : b = 4
      · rw [h4]; norm_num
      · by_cases h5 : b = 5
        · rw [h5]; norm_num
        · rw [if_neg h4, if_neg h5]; simp
    rw [heq2]
    exact ((summable_ite_single 4).mul_left _).add ((summable_ite_single 5).mul_left _)
  rw [heq]
  exact (hsnu.mul_left (1 / 3)).add (summable_b2_tauB_rho.mul_left (2 / 3))

lemma tsum_b2_muB_rho_le :
    (∑' b : ℕ, (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b) ≤ 250 := by
  have heq : (fun b : ℕ => (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b)
      = (fun b : ℕ => (1 / 3 : ℝ) * ((b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b)
          + (2 / 3 : ℝ) * ((b : ℝ) ^ 2 * tauB b * (Real.exp (1/4 : ℝ)) ^ b)) := by
    funext b
    rw [muB_mixture]
    ring
  have hsnu : Summable (fun b : ℕ => (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b) := by
    have heq2 : (fun b : ℕ => (b : ℝ) ^ 2 * nuB b * (Real.exp (1/4 : ℝ)) ^ b)
        = (fun b : ℕ => (8 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 4 * (if b = 4 then (1:ℝ) else 0)
            + (25 / 2 : ℝ) * (Real.exp (1/4 : ℝ)) ^ 5 * (if b = 5 then (1:ℝ) else 0)) := by
      funext b
      unfold nuB
      by_cases h4 : b = 4
      · rw [h4]; norm_num
      · by_cases h5 : b = 5
        · rw [h5]; norm_num
        · rw [if_neg h4, if_neg h5]; simp
    rw [heq2]
    exact ((summable_ite_single 4).mul_left _).add ((summable_ite_single 5).mul_left _)
  rw [heq, Summable.tsum_add (hsnu.mul_left (1 / 3))
    (summable_b2_tauB_rho.mul_left (2 / 3)), hsnu.tsum_mul_left,
    summable_b2_tauB_rho.tsum_mul_left]
  have hnu := tsum_b2_nuB_rho_le
  have htau := tsum_b2_tauB_rho_le
  linarith [hnu, htau]

lemma muB_mgf_log_le (θ : ℝ) (hθ1 : -(1/4 : ℝ) ≤ θ) (hθ2 : θ ≤ 1/4) :
    Real.log (muB_mgf θ) ≤ (13/3) * θ + 125 * θ ^ 2 := by
  have hθlog : θ < Real.log 2 := by linarith [log_two_ge_half]
  have hM : 0 < muB_mgf θ := muB_mgf_pos θ hθlog
  have hexp2 : Real.exp θ < 2 := by
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
    exact Real.exp_lt_exp.mpr hθlog
  have hθabs : |θ| ≤ 1/4 := abs_le.mpr ⟨hθ1, hθ2⟩
  have hterm : ∀ b : ℕ, muB b * (Real.exp θ) ^ b
      ≤ muB b + θ * ((b : ℝ) * muB b)
        + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b) := by
    intro b
    have hb0 : (0:ℝ) ≤ muB b := muB_nonneg b
    have hexp : (Real.exp θ) ^ b = Real.exp (θ * (b : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]
    have hexp_le : Real.exp |θ * (b : ℝ)| ≤ (Real.exp (1/4 : ℝ)) ^ b := by
      have h1 : Real.exp |θ * (b : ℝ)| ≤ Real.exp ((b : ℝ) * (1/4 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hbn : |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
        rw [abs_mul, hbn]
        calc |θ| * (b : ℝ) ≤ (1/4) * (b : ℝ) :=
              mul_le_mul_of_nonneg_right hθabs (Nat.cast_nonneg b)
          _ = (b : ℝ) * (1/4) := by ring
      have h2 : Real.exp ((b : ℝ) * (1/4 : ℝ)) = (Real.exp (1/4 : ℝ)) ^ b := by
        rw [← Real.exp_nat_mul]
      rw [h2] at h1
      exact h1
    rw [hexp]
    calc muB b * Real.exp (θ * (b : ℝ))
        ≤ muB b * (1 + θ * (b : ℝ)
            + ((θ * (b : ℝ)) ^ 2 / 2) * (Real.exp (1/4 : ℝ)) ^ b) := by
          apply mul_le_mul_of_nonneg_left _ hb0
          calc Real.exp (θ * (b : ℝ))
              ≤ 1 + θ * (b : ℝ) + ((θ * (b : ℝ)) ^ 2 / 2) * Real.exp |θ * (b : ℝ)| :=
                exp_le_one_add_sq _
            _ ≤ 1 + θ * (b : ℝ) + ((θ * (b : ℝ)) ^ 2 / 2) * (Real.exp (1/4 : ℝ)) ^ b := by
                apply add_le_add_right
                exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = muB b + θ * ((b : ℝ) * muB b)
          + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b) := by ring
  have hsum_le : (∑' b : ℕ, muB b * (Real.exp θ) ^ b)
      ≤ (∑' b : ℕ, (muB b + θ * ((b : ℝ) * muB b)
          + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b))) := by
    apply Summable.tsum_le_tsum hterm
    · exact summable_muB_r (Real.exp θ) (Real.exp_pos θ) hexp2
    · exact (summable_muB.add (summable_b_muB.mul_left θ)).add
        (summable_b2_muB_rho.mul_left (θ ^ 2 / 2))
  have htsum_rhs : (∑' b : ℕ, (muB b + θ * ((b : ℝ) * muB b)
      + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b)))
      = 1 + θ * (13/3)
        + (θ ^ 2 / 2) * (∑' b : ℕ, (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b) := by
    rw [Summable.tsum_add (summable_muB.add (summable_b_muB.mul_left θ))
        (summable_b2_muB_rho.mul_left (θ ^ 2 / 2)),
      Summable.tsum_add summable_muB (summable_b_muB.mul_left θ),
      (summable_b_muB).tsum_mul_left θ,
      (summable_b2_muB_rho).tsum_mul_left (θ ^ 2 / 2),
      tsum_muB, tsum_b_muB]
  have hMle : muB_mgf θ ≤ 1 + (13/3) * θ + 125 * θ ^ 2 := by
    rw [← muB_mgf_eq θ hθlog]
    calc (∑' b : ℕ, muB b * (Real.exp θ) ^ b)
        ≤ (∑' b : ℕ, (muB b + θ * ((b : ℝ) * muB b)
            + (θ ^ 2 / 2) * ((b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b))) := hsum_le
      _ = 1 + θ * (13/3)
          + (θ ^ 2 / 2) * (∑' b : ℕ, (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b) :=
            htsum_rhs
      _ ≤ 1 + (13/3) * θ + 125 * θ ^ 2 := by
          have hθ2nn : (0:ℝ) ≤ θ ^ 2 / 2 := by positivity
          have hle : (θ ^ 2 / 2)
              * (∑' b : ℕ, (b : ℝ) ^ 2 * muB b * (Real.exp (1/4 : ℝ)) ^ b)
              ≤ (θ ^ 2 / 2) * 250 := mul_le_mul_of_nonneg_left tsum_b2_muB_rho_le hθ2nn
          linarith [hle]
  have h1y : (1:ℝ) + (13/3) * θ + 125 * θ ^ 2
      ≤ Real.exp ((13/3) * θ + 125 * θ ^ 2) := by
    have h := Real.add_one_le_exp ((13/3) * θ + 125 * θ ^ 2)
    linarith [h]
  have hlog : Real.log (muB_mgf θ) ≤ (13/3) * θ + 125 * θ ^ 2 := by
    have h := Real.log_le_log hM (le_trans hMle h1y)
    rwa [Real.log_exp] at h
  exact hlog

/-- The μB local bound, by tilting: `fiberT μB n u ≤ 15000 · chernoffEnv(n, (u − (13/3)n)/32) / √(n+1)`. -/
lemma muB_local (n : ℕ) (hn : 1 ≤ n) (u : ℕ) :
    fiberT muB n u ≤ 15000 * chernoffEnv (n : ℝ) ((1/32 : ℝ) * ((u : ℝ) - (13/3) * (n : ℝ)))
      / Real.sqrt ((n : ℝ) + 1) := by
  set y : ℝ := (u : ℝ) - (13/3) * (n : ℝ) with hy
  have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0:ℝ) < (n : ℝ) + 1 := by
    have h0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsp : (0:ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1
  have hkey : ∀ θ : ℝ, |θ| ≤ 1/4 → θ < Real.log 2 →
      fiberT muB n u ≤ 15000 * Real.exp (-θ * y + 125 * (n : ℝ) * θ ^ 2)
        / Real.sqrt ((n : ℝ) + 1) := by
    intro θ hθabs hθlog
    have hθ1 : -(1/4 : ℝ) ≤ θ := (abs_le.mp hθabs).1
    have hθ2 : θ ≤ 1/4 := (abs_le.mp hθabs).2
    have hpeak := muB_tilted_peak θ hθlog hθ1 hθ2 n hn u
    have henv := muB_mgf_log_le θ hθ1 hθ2
    have hident := muB_tilt_identity θ hθlog n hn u
    have hMle : muB_mgf θ ≤ Real.exp ((13/3) * θ + 125 * θ ^ 2) := by
      rw [← Real.exp_log (muB_mgf_pos θ hθlog)]
      exact Real.exp_le_exp.mpr henv
    have hMn : (muB_mgf θ) ^ n ≤ Real.exp ((n : ℝ) * ((13/3) * θ + 125 * θ ^ 2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (muB_mgf_pos θ hθlog)) hMle n
    rw [hident]
    calc Real.exp (-θ * (u : ℝ)) * (muB_mgf θ) ^ n * fiberT (muB_tilt θ) n u
        ≤ Real.exp (-θ * (u : ℝ)) * Real.exp ((n : ℝ) * ((13/3) * θ + 125 * θ ^ 2))
            * (15000 / Real.sqrt ((n : ℝ) + 1)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hMn (Real.exp_nonneg _)) hpeak
            (fiberT_nonneg (muB_tilt θ) (muB_tilt_nonneg θ hθlog) n u) (by positivity)
      _ = 15000 * Real.exp (-θ * y + 125 * (n : ℝ) * θ ^ 2) / Real.sqrt ((n : ℝ) + 1) := by
          have hexp : Real.exp (-θ * (u : ℝ))
              * Real.exp ((n : ℝ) * ((13/3) * θ + 125 * θ ^ 2))
              = Real.exp (-θ * y + 125 * (n : ℝ) * θ ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            have hu : (u : ℝ) = y + (13/3) * (n : ℝ) := by rw [hy]; ring
            rw [hu]
            ring
          rw [hexp]
          ring
  have hfin : ∀ θ : ℝ, |θ| ≤ 1/4 → θ < Real.log 2 →
      (-θ * y + 125 * (n : ℝ) * θ ^ 2)
        ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| →
      fiberT muB n u ≤ 15000 * chernoffEnv (n : ℝ) ((1/32 : ℝ) * y)
        / Real.sqrt ((n : ℝ) + 1) := by
    intro θ hθabs hθlog hexp
    have hb := hkey θ hθabs hθlog
    have henv : Real.exp (-θ * y + 125 * (n : ℝ) * θ ^ 2)
        ≤ chernoffEnv (n : ℝ) ((1/32 : ℝ) * y) := by
      unfold chernoffEnv
      exact Real.exp_le_exp.mpr hexp
    calc fiberT muB n u
        ≤ 15000 * Real.exp (-θ * y + 125 * (n : ℝ) * θ ^ 2) / Real.sqrt ((n : ℝ) + 1) := hb
      _ ≤ 15000 * chernoffEnv (n : ℝ) ((1/32 : ℝ) * y) / Real.sqrt ((n : ℝ) + 1) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left henv (by norm_num)) (inv_nonneg.mpr (le_of_lt hsp))
  by_cases hsmall : |y| ≤ (125/2) * (n : ℝ)
  · -- small deviation: θ = y / (250n), Gaussian regime
    have hθabs : |y / (250 * (n : ℝ))| ≤ 1/4 := by
      rw [abs_div,
        abs_of_pos (show (0:ℝ) < 250 * (n : ℝ) from mul_pos (by norm_num) hnR),
        div_le_iff₀ (show (0:ℝ) < 250 * (n : ℝ) from mul_pos (by norm_num) hnR)]
      have e : (1/4 : ℝ) * (250 * (n : ℝ)) = (125/2) * (n : ℝ) := by ring
      rw [e]
      exact hsmall
    have hθlog : y / (250 * (n : ℝ)) < Real.log 2 := by
      have hθle : y / (250 * (n : ℝ)) ≤ 1/4 := le_trans (le_abs_self _) hθabs
      linarith [log_two_ge_half]
    have hexp_eq : -(y / (250 * (n : ℝ))) * y + 125 * (n : ℝ) * (y / (250 * (n : ℝ))) ^ 2
        = -(y ^ 2 / (500 * (n : ℝ))) := by
      field_simp
      ring
    have hA : ((1/32 : ℝ) * y) ^ 2 / (n : ℝ) = y ^ 2 / (1024 * (n : ℝ)) := by
      have hsq : ((1/32 : ℝ) * y) ^ 2 = y ^ 2 / 1024 := by ring
      rw [hsq, div_div]
    have hexp_le2 : -(y ^ 2 / (500 * (n : ℝ)))
        ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
      have hle : y ^ 2 / (1024 * (n : ℝ)) ≤ y ^ 2 / (500 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) _ _
        · exact mul_pos (by norm_num) hnR
        · exact mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hnR)
      have h1 : -(y ^ 2 / (500 * (n : ℝ))) ≤ -(((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) := by
        rw [hA]
        linarith [hle]
      exact le_trans h1 (by linarith [min_le_left (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y|])
    have hexp_le : -(y / (250 * (n : ℝ))) * y + 125 * (n : ℝ) * (y / (250 * (n : ℝ))) ^ 2
        ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
      rw [hexp_eq]
      exact hexp_le2
    exact hfin _ hθabs hθlog hexp_le
  · -- large deviation: θ = ±1/4, linear regime
    by_cases hy0 : 0 ≤ y
    · have hθabs : |(1/4 : ℝ)| ≤ 1/4 := by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      have hθlog : (1/4 : ℝ) < Real.log 2 := by linarith [log_two_ge_half]
      have hy75 : (125/2 : ℝ) * (n : ℝ) ≤ y := by
        rw [abs_of_nonneg hy0] at hsmall
        linarith [hsmall]
      have hexp1 : -(1/4 : ℝ) * y + 125 * (n : ℝ) * (1/4 : ℝ) ^ 2 ≤ -y / 8 := by
        have e : -(1/4 : ℝ) * y + 125 * (n : ℝ) * (1/4 : ℝ) ^ 2 = -y / 4 + (125/2) * (n : ℝ) / 8 := by
          ring
        rw [e]
        linarith [hy75]
      have hexp2 : -y / 8 ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
        have hB : |(1/32 : ℝ) * y| = y / 32 := by
          rw [abs_mul, abs_of_nonneg hy0, abs_of_nonneg (show (0:ℝ) ≤ 1/32 by norm_num)]
          ring
        have hmin : min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| ≤ y / 8 := by
          calc min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y|
              ≤ |(1/32 : ℝ) * y| := min_le_right _ _
            _ = y / 32 := hB
            _ ≤ y / 8 := by linarith [hy0]
        linarith [hmin]
      exact hfin _ hθabs hθlog (le_trans hexp1 hexp2)
    · have hθabs : |(-1/4 : ℝ)| ≤ 1/4 := by
        rw [abs_of_neg (by norm_num : (-1/4:ℝ) < 0)]
        norm_num
      have hθlog : (-1/4 : ℝ) < Real.log 2 := by linarith [log_two_ge_half]
      have hylt : y < 0 := lt_of_not_ge hy0
      have hy75 : (125/2 : ℝ) * (n : ℝ) ≤ -y := by
        rw [abs_of_neg hylt] at hsmall
        linarith [hsmall]
      have hexp1 : -(-1/4 : ℝ) * y + 125 * (n : ℝ) * (-1/4 : ℝ) ^ 2 ≤ -|y| / 8 := by
        rw [abs_of_neg hylt]
        have e : -(-1/4 : ℝ) * y + 125 * (n : ℝ) * (-1/4 : ℝ) ^ 2 = y / 4 + (125/2) * (n : ℝ) / 8 := by
          ring
        rw [e]
        linarith [hy75]
      have hexp2 : -|y| / 8 ≤ -min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| := by
        have hB : |(1/32 : ℝ) * y| = |y| / 32 := by
          rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/32 by norm_num)]
          ring
        have hmin : min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y| ≤ |y| / 8 := by
          calc min (((1/32 : ℝ) * y) ^ 2 / (n : ℝ)) |(1/32 : ℝ) * y|
              ≤ |(1/32 : ℝ) * y| := min_le_right _ _
            _ = |y| / 32 := hB
            _ ≤ |y| / 8 := by
                have hnn : (0:ℝ) ≤ |y| := abs_nonneg y
                linarith [hnn]
        linarith [hmin]
      exact hfin _ hθabs hθlog (le_trans hexp1 hexp2)

/-- `min(x²/A, x/B) ≥ x²/(A+Bx)` for `x ≥ 0`. -/
lemma min_sq_div_le (x A B : ℝ) (hx : 0 ≤ x) (hA : 0 < A) (hB : 0 < B) :
    x ^ 2 / (A + B * x) ≤ min (x ^ 2 / A) (x / B) := by
  have hABx : (0:ℝ) < A + B * x := by
    have hBx : 0 ≤ B * x := mul_nonneg (le_of_lt hB) hx
    linarith
  apply le_min
  · rw [div_le_div_iff₀ hABx hA]
    nlinarith [sq_nonneg x, mul_nonneg hx (le_of_lt hB)]
  · rw [div_le_div_iff₀ hABx hB]
    nlinarith [sq_nonneg x, hx, hA]

/-- Engel (Titu) form of Cauchy–Schwarz for two terms. -/
lemma titu (x y A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (x + y) ^ 2 / (A + B) ≤ x ^ 2 / A + y ^ 2 / B := by
  have hAB : (0:ℝ) < A + B := by linarith
  have h2 : (x ^ 2 / A + y ^ 2 / B) * (A + B) = (x ^ 2 * B + y ^ 2 * A) * (A + B) / (A * B) := by
    field_simp
  rw [div_le_iff₀ hAB, h2, le_div_iff₀ (mul_pos hA hB)]
  nlinarith [sq_nonneg (B * x - A * y)]

/-- `|d1| + |e| ≥ (3/16) R`, where `e = d2 - (13/3)d1` and `R = √(d1²+d2²)`. -/
lemma abs_sum_ge (d1 d2 : ℝ) :
    (3 / 16) * Real.sqrt (d1 ^ 2 + d2 ^ 2) ≤ |d1| + |d2 - (13 / 3) * d1| := by
  have hR : Real.sqrt (d1 ^ 2 + d2 ^ 2) ≤ |d1| + |d2| := by
    have h1 : d1 ^ 2 + d2 ^ 2 ≤ (|d1| + |d2|) ^ 2 := by
      have ha : d1 ^ 2 = |d1| ^ 2 := by rw [sq_abs]
      have hb : d2 ^ 2 = |d2| ^ 2 := by rw [sq_abs]
      nlinarith [mul_nonneg (abs_nonneg d1) (abs_nonneg d2)]
    calc Real.sqrt (d1 ^ 2 + d2 ^ 2) ≤ Real.sqrt ((|d1| + |d2|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = |d1| + |d2| := Real.sqrt_sq (by positivity)
  have h2 : |d2| ≤ |d2 - (13 / 3) * d1| + (13 / 3) * |d1| := by
    have he : d2 = (d2 - (13 / 3) * d1) + (13 / 3) * d1 := by ring
    calc |d2| = |(d2 - (13 / 3) * d1) + (13 / 3) * d1| := congrArg abs he
      _ ≤ |d2 - (13 / 3) * d1| + |(13 / 3) * d1| := abs_add_le _ _
      _ = |d2 - (13 / 3) * d1| + (13 / 3) * |d1| := by
          rw [abs_mul, abs_of_pos (show (0:ℝ) < 13 / 3 by norm_num)]
  linarith [hR, h2, abs_nonneg d1, abs_nonneg (d2 - (13 / 3) * d1)]

/-- `√(k+1) ≤ 1000·exp(k/2000000)`, from `exp(x) ≥ 1+x`. -/
lemma sqrt_comp (k : ℕ) :
    Real.sqrt ((k : ℝ) + 1) ≤ 1000 * Real.exp ((k : ℝ) / 2000000) := by
  have h1 : (k : ℝ) + 1 ≤ 10 ^ 6 * Real.exp ((k : ℝ) / 10 ^ 6) := by
    have h := Real.add_one_le_exp ((k : ℝ) / 10 ^ 6)
    have h2 : (10 ^ 6 : ℝ) * ((k : ℝ) / 10 ^ 6 + 1) = (k : ℝ) + 10 ^ 6 := by
      field_simp
    have h3 : (10 ^ 6 : ℝ) * ((k : ℝ) / 10 ^ 6 + 1) ≤ 10 ^ 6 * Real.exp ((k : ℝ) / 10 ^ 6) := by
      apply mul_le_mul_of_nonneg_left h (by norm_num)
    linarith [h2, h3]
  calc Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (10 ^ 6 * Real.exp ((k : ℝ) / 10 ^ 6)) :=
        Real.sqrt_le_sqrt h1
    _ = Real.sqrt (10 ^ 6 : ℝ) * Real.sqrt (Real.exp ((k : ℝ) / 10 ^ 6)) :=
        Real.sqrt_mul (by norm_num) _
    _ = 1000 * Real.exp ((k : ℝ) / 2000000) := by
        have hs1 : Real.sqrt (10 ^ 6 : ℝ) = 1000 := by
          rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hs2 : Real.sqrt (Real.exp ((k : ℝ) / 10 ^ 6)) = Real.exp ((k : ℝ) / 2000000) := by
          have hsq : (Real.exp ((k : ℝ) / 2000000)) ^ 2 = Real.exp ((k : ℝ) / 10 ^ 6) := by
            rw [sq, ← Real.exp_add]
            congr 1
            ring
          rw [← hsq, Real.sqrt_sq (Real.exp_nonneg _)]
        rw [hs1, hs2]

/-- The Titu combination: `Bg + Bm ≥ (9/256)(d1²+d2²)/D`. -/
lemma titu_comb (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) (d1 d2 : ℝ) :
    (9/256) * (d1^2 + d2^2)
      / ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|d2 - (13/3)*d1|))
      ≤ min (d1^2/(160000*(k:ℝ))) (|d1|/400)
        + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32) := by
  set R := Real.sqrt (d1^2 + d2^2) with hRdef
  set e := d2 - (13/3)*d1 with hedef
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hA1 : (0:ℝ) < 160000*(k:ℝ) + 400*|d1| := by nlinarith [hkR, abs_nonneg d1]
  have hB1 : (0:ℝ) < 1024*(m:ℝ) + 32*|e| := by nlinarith [hmR, abs_nonneg e]
  have hD : (0:ℝ) < (160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|) := by
    linarith [hA1, hB1]
  have hBg := min_sq_div_le |d1| (160000*(k:ℝ)) 400 (abs_nonneg d1) (by nlinarith [hkR]) (by norm_num)
  rw [sq_abs] at hBg
  have hBm := min_sq_div_le |e| (1024*(m:ℝ)) 32 (abs_nonneg e) (by nlinarith [hmR]) (by norm_num)
  rw [sq_abs] at hBm
  have hTitu := titu |d1| |e| (160000*(k:ℝ) + 400*|d1|) (1024*(m:ℝ) + 32*|e|) hA1 hB1
  rw [sq_abs, sq_abs] at hTitu
  have habs := abs_sum_ge d1 d2
  rw [← hedef] at habs
  have hR2 : R^2 = d1^2 + d2^2 := by rw [hRdef]; exact Real.sq_sqrt (by positivity)
  have hnum : (9/256)*(d1^2+d2^2) ≤ (|d1|+|e|)^2 := by
    have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (3/16)*R) habs 2
    have h3 : ((3/16)*R)^2 = (9/256)*(d1^2+d2^2) := by rw [← hR2]; ring
    rwa [h3] at h2
  calc (9/256)*(d1^2+d2^2)/((160000*(k:ℝ)+400*|d1|)+(1024*(m:ℝ)+32*|e|))
      ≤ (|d1|+|e|)^2/((160000*(k:ℝ)+400*|d1|)+(1024*(m:ℝ)+32*|e|)) := by
        gcongr
    _ ≤ min (d1^2/(160000*(k:ℝ))) (|d1|/400)
          + min (e^2/(1024*(m:ℝ))) (|e|/32) :=
        le_trans hTitu (add_le_add hBg hBm)

/-- Exponent combination for `m ≥ k`: `Bg + Bm ≥ min(c²R²/k, cR)` with `c = 1/10⁷`. -/
lemma exp_bound (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) (hmk : k ≤ m)
    (d1 d2 : ℝ) (hmR : (m:ℝ) ≤ Real.sqrt (d1^2 + d2^2) + 3*(k:ℝ)) :
    min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * Real.sqrt (d1^2 + d2^2))
      ≤ min (d1^2 / (160000 * (k:ℝ))) (|d1| / 400)
        + min ((d2 - (13/3)*d1)^2 / (1024 * (m:ℝ))) (|d2 - (13/3)*d1| / 32) := by
  set R := Real.sqrt (d1^2 + d2^2) with hRdef
  set e := d2 - (13/3)*d1 with hedef
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hmR' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hRnn : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : |d1| ≤ R := by
    have h : d1^2 ≤ d1^2 + d2^2 := by nlinarith [sq_nonneg d2]
    calc |d1| = Real.sqrt (d1^2) := (Real.sqrt_sq_eq_abs d1).symm
      _ ≤ R := by rw [hRdef]; exact Real.sqrt_le_sqrt h
  have hR2 : |d2| ≤ R := by
    have h : d2^2 ≤ d1^2 + d2^2 := by nlinarith [sq_nonneg d1]
    calc |d2| = Real.sqrt (d2^2) := (Real.sqrt_sq_eq_abs d2).symm
      _ ≤ R := by rw [hRdef]; exact Real.sqrt_le_sqrt h
  have heR : |e| ≤ (16/3) * R := by
    have h1 : |e| ≤ |d2| + (13/3) * |d1| := by
      have h := abs_add_le d2 (-((13/3)*d1))
      rw [abs_neg, abs_mul, abs_of_pos (show (0:ℝ) < 13/3 by norm_num)] at h
      have heq : e = d2 + (-((13/3)*d1)) := by rw [hedef]; ring
      rw [heq]
      exact h
    linarith [h1, hR1, hR2, hRnn]
  have hcomb := titu_comb k hk m hm d1 d2
  have hDpos : (0:ℝ) < (160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|) := by
    have h1 : (0:ℝ) < 160000*(k:ℝ) + 400*|d1| := by nlinarith [hkR, abs_nonneg d1]
    have h2 : (0:ℝ) < 1024*(m:ℝ) + 32*|e| := by nlinarith [hmR', abs_nonneg e]
    linarith
  have hR2sq : R^2 = d1^2 + d2^2 := by rw [hRdef]; exact Real.sq_sqrt (by positivity)
  by_cases hcase : R ≤ 10^7 * (k:ℝ)
  · -- Gaussian regime: `D ≤ 2·10¹⁰·k`, `min = c²R²/k`.
    have hDle : (160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|) ≤ 2*10^10*(k:ℝ) := by
      linarith [hR1, heR, hmR, hcase, hRdef]
    have hmin : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * R)
        = ((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ) := by
      apply min_eq_left
      rw [div_le_iff₀ hkR, ← hR2sq]
      nlinarith [hcase, hRnn, hkR,
        mul_nonneg hRnn (show (0:ℝ) ≤ 10^7*(k:ℝ) - R by linarith [hcase])]
    rw [hmin]
    have hstep : ((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)
        ≤ (9/256) * (d1^2 + d2^2)
          / ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|)) := by
      rw [div_le_div_iff₀ hkR hDpos]
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ d1^2+d2^2)
          (show (0:ℝ) ≤ 2*10^10*(k:ℝ) - ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|))
            by linarith [hDle]),
        mul_nonneg (by positivity : (0:ℝ) ≤ d1^2+d2^2) hkR.le]
    exact le_trans hstep hcomb
  · -- Linear regime: `10⁷·k ≤ R`, `D ≤ 1600·R`, `min = cR`.
    push_neg at hcase
    have hRpos : (0:ℝ) < R := by linarith [hcase, hkR]
    have hkRle : (k:ℝ) ≤ R / 10^7 := by linarith [hcase]
    have hDle : (160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|) ≤ 1600*R := by
      linarith [hR1, heR, hmR, hkRle, hRnn, hRdef]
    have hmin : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * R)
        = (1/10^7) * R := by
      apply min_eq_right
      rw [le_div_iff₀ hkR, ← hR2sq]
      nlinarith [hkRle, hRnn,
        mul_nonneg (by positivity : (0:ℝ) ≤ (1/10^7)*R)
          (show (0:ℝ) ≤ R/10^7 - (k:ℝ) by linarith [hkRle])]
    rw [hmin]
    have hstep : (1/10^7) * R
        ≤ (9/256) * (d1^2 + d2^2)
          / ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|)) := by
      have h1 : (9/256) * (d1^2 + d2^2) / (1600*R)
          ≤ (9/256) * (d1^2 + d2^2)
            / ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|)) := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 1600*R) hDpos]
        nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (9/256)*(d1^2+d2^2))
          (show (0:ℝ) ≤ 1600*R - ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|))
            by linarith [hDle])]
      have h2 : (9/256) * (d1^2 + d2^2) / (1600*R) = (9/409600) * R := by
        rw [← hR2sq, div_eq_iff (mul_pos (show (0:ℝ) < 1600 by norm_num) hRpos).ne']
        ring
      rw [h2] at h1
      nlinarith [hRnn, hRpos, h1]
    exact le_trans hstep hcomb

/-- Exponent combination for `m < k`: `Bg + Bm ≥ min(c²R²/k, cR) + k/2000000`. -/
lemma exp_bound_small_m (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (d1 d2 : ℝ) (hmR : (m:ℝ) ≤ Real.sqrt (d1^2 + d2^2) + 3*(k:ℝ))
    (hd1le : |d1| ≤ 3*(k:ℝ))
    (hBg : (k:ℝ)/40000 ≤ min (d1^2 / (160000 * (k:ℝ))) (|d1| / 400)) :
    min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * Real.sqrt (d1^2 + d2^2))
      + (k:ℝ)/2000000
      ≤ min (d1^2 / (160000 * (k:ℝ))) (|d1| / 400)
        + min ((d2 - (13/3)*d1)^2 / (1024 * (m:ℝ))) (|d2 - (13/3)*d1| / 32) := by
  set R := Real.sqrt (d1^2 + d2^2) with hRdef
  set e := d2 - (13/3)*d1 with hedef
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hmR' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hmkR : (m:ℝ) < (k:ℝ) := by exact_mod_cast hmk
  have hRnn : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : |d1| ≤ R := by
    have h : d1^2 ≤ d1^2 + d2^2 := by nlinarith [sq_nonneg d2]
    calc |d1| = Real.sqrt (d1^2) := (Real.sqrt_sq_eq_abs d1).symm
      _ ≤ R := by rw [hRdef]; exact Real.sqrt_le_sqrt h
  have hR2 : |d2| ≤ R := by
    have h : d2^2 ≤ d1^2 + d2^2 := by nlinarith [sq_nonneg d1]
    calc |d2| = Real.sqrt (d2^2) := (Real.sqrt_sq_eq_abs d2).symm
      _ ≤ R := by rw [hRdef]; exact Real.sqrt_le_sqrt h
  have heR : |e| ≤ (16/3) * R := by
    have h1 : |e| ≤ |d2| + (13/3) * |d1| := by
      have h := abs_add_le d2 (-((13/3)*d1))
      rw [abs_neg, abs_mul, abs_of_pos (show (0:ℝ) < 13/3 by norm_num)] at h
      have heq : e = d2 + (-((13/3)*d1)) := by rw [hedef]; ring
      rw [heq]
      exact h
    linarith [h1, hR1, hR2, hRnn]
  have hcomb := titu_comb k hk m hm d1 d2
  have hDpos : (0:ℝ) < (160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|) := by
    have h1 : (0:ℝ) < 160000*(k:ℝ) + 400*|d1| := by nlinarith [hkR, abs_nonneg d1]
    have h2 : (0:ℝ) < 1024*(m:ℝ) + 32*|e| := by nlinarith [hmR', abs_nonneg e]
    linarith
  have hR2sq : R^2 = d1^2 + d2^2 := by rw [hRdef]; exact Real.sq_sqrt (by positivity)
  have hBmnn : 0 ≤ min (e^2/(1024*(m:ℝ))) (|e|/32) :=
    le_min (by positivity) (by positivity)
  by_cases hcase : R ≤ 30*(k:ℝ)
  · -- Small `R`: `min ≤ 9·10⁻¹²·k` and `Bg ≥ k/40000` dominates.
    have hminle : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * R)
        ≤ (9/10^12)*(k:ℝ) := by
      apply le_trans (min_le_left _ _)
      rw [div_le_iff₀ hkR, ← hR2sq]
      nlinarith [hcase, hRnn, hkR,
        mul_nonneg hRnn (show (0:ℝ) ≤ 30*(k:ℝ) - R by linarith [hcase]),
        mul_nonneg hkR.le (show (0:ℝ) ≤ 30*(k:ℝ) - R by linarith [hcase])]
    linarith [hBg, hBmnn, hminle, hkR]
  · -- Large `R`: the Titu bound gives `Bg + Bm ≥ 9R/1536000`, dominating `cR + k/2000000`.
    push_neg at hcase
    have hRpos : (0:ℝ) < R := by linarith [hcase, hkR]
    have hDle : (160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|) ≤ 6000*R := by
      linarith [hd1le, heR, hmkR, hcase, hRnn, hRdef, hkR]
    have hstep : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * R)
        + (k:ℝ)/2000000
        ≤ (9/256) * (d1^2 + d2^2)
          / ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|)) := by
      have h1 : (9/256) * (d1^2 + d2^2) / (6000*R)
          ≤ (9/256) * (d1^2 + d2^2)
            / ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|)) := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 6000*R) hDpos]
        nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (9/256)*(d1^2+d2^2))
          (show (0:ℝ) ≤ 6000*R - ((160000*(k:ℝ) + 400*|d1|) + (1024*(m:ℝ) + 32*|e|))
            by linarith [hDle])]
      have h2 : (9/256) * (d1^2 + d2^2) / (6000*R) = (9/1536000) * R := by
        rw [← hR2sq, div_eq_iff (mul_pos (show (0:ℝ) < 6000 by norm_num) hRpos).ne']
        ring
      rw [h2] at h1
      have hminle : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ)) ((1/10^7) * R)
          ≤ (1/10^7)*R := min_le_right _ _
      linarith [hminle, h1, hcase, hkR]
    exact le_trans hstep hcomb

/-- Sqrt compensation: the `√(k+1)` from the local bounds is absorbed by
`exp(k/2000000)` at the cost of a factor `1000`. -/
lemma div_sqrt_comp (k m : ℕ) (hk : 1 ≤ k) (A B : ℝ) (hA : 0 ≤ A)
    (hAB : A * (1000 * Real.exp ((k:ℝ)/2000000)) ≤ B) :
    A / (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1)) ≤ B / ((k:ℝ)+1) := by
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hk1 : (0:ℝ) < (k:ℝ)+1 := by linarith [hkR]
  have hspk : (0:ℝ) < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr hk1
  have hspm : (0:ℝ) < Real.sqrt ((m:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have h1 : (1:ℝ) ≤ Real.sqrt ((m:ℝ)+1) := by
    have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    calc (1:ℝ) = Real.sqrt 1 := (Real.sqrt_one).symm
      _ ≤ Real.sqrt ((m:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have hBnn : 0 ≤ B :=
    le_trans (mul_nonneg hA (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000) (Real.exp_nonneg _))) hAB
  have hA1 : A / (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1))
      ≤ (A * (1000 * Real.exp ((k:ℝ)/2000000))) / ((k:ℝ)+1) := by
    rw [div_le_div_iff₀ (mul_pos hspk hspm) hk1]
    have h2 : A * Real.sqrt ((k:ℝ)+1) ≤ A * (1000 * Real.exp ((k:ℝ)/2000000)) :=
      mul_le_mul_of_nonneg_left (sqrt_comp k) hA
    calc A * ((k:ℝ)+1) = A * (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := by
          congr 1
          exact (Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (k:ℝ)+1)).symm
      _ = (A * Real.sqrt ((k:ℝ)+1)) * Real.sqrt ((k:ℝ)+1) := by ring
      _ ≤ (A * (1000 * Real.exp ((k:ℝ)/2000000))) * Real.sqrt ((k:ℝ)+1) :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ ≤ (A * (1000 * Real.exp ((k:ℝ)/2000000)))
            * (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (by positivity))
          calc Real.sqrt ((k:ℝ)+1) = Real.sqrt ((k:ℝ)+1) * 1 := (mul_one _).symm
            _ ≤ Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  exact le_trans hA1
    (mul_le_mul_of_nonneg_right hAB (le_of_lt (inv_pos.mpr hk1)))

set_option maxHeartbeats 400000 in
/-- Lemma 2.2(i) for `Hold` (used by Lemma 7.7): the local limit bound for
the sum of `k` iid copies of `Hold`, whose mean is `(4, 16)`. -/
theorem holdChernoff :
    ∃ C : ℝ, ∃ c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ j l : ℕ,
      (∑' vs : List (ℕ × ℕ),
        if vs.length = k ∧ vs.sum = (j, l)
        then ((vs.map (fun v => holdProb v.1 v.2)).prod)
        else 0)
        ≤ C * chernoffEnv2 k (c * ((j : ℝ) - 4 * k)) (c * ((l : ℝ) - 16 * k))
          / (k + 1) := by
  refine ⟨10^11, 1/10^7, by norm_num, by norm_num, ?_⟩
  intro k hk j l
  set d1 : ℝ := (j : ℝ) - 4 * (k : ℝ) with hd1
  set d2 : ℝ := (l : ℝ) - 16 * (k : ℝ) with hd2
  set m : ℕ := j - k with hmdef
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hEnv : chernoffEnv2 (k:ℝ) ((1/10^7 : ℝ) * d1) ((1/10^7 : ℝ) * d2)
      = Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
          ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
    have h1 : ((1/10^7 : ℝ) * d1)^2 + ((1/10^7 : ℝ) * d2)^2
        = (1/10^7)^2 * (d1^2 + d2^2) := by ring
    have h2 : Real.sqrt (((1/10^7 : ℝ) * d1)^2 + ((1/10^7 : ℝ) * d2)^2)
        = (1/10^7) * Real.sqrt (d1^2 + d2^2) := by
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10^7)]
    unfold chernoffEnv2
    rw [h1, Real.sqrt_mul (sq_nonneg (1/10^7 : ℝ)),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10^7)]
  rw [hEnv]
  rw [holdChernoff_factor]
  by_cases hvalid : k ≤ j ∧ 3 * k ≤ l
  · rw [if_pos hvalid, ← hmdef]
    have hmR : (m:ℝ) = (j:ℝ) - (k:ℝ) := by rw [hmdef]; exact Nat.cast_sub hvalid.1
    have hlR : ((l - 3*k : ℕ) : ℝ) = (l:ℝ) - 3*(k:ℝ) := by
      exact_mod_cast Nat.cast_sub hvalid.2
    have heq2 : (l:ℝ) - 3*(k:ℝ) - (13/3)*((j:ℝ) - (k:ℝ)) = d2 - (13/3)*d1 := by
      rw [hd1, hd2]; ring
    have hBgE : chernoffEnv (k:ℝ) ((1/400 : ℝ) * d1)
        = Real.exp (-min (d1^2 / (160000 * (k:ℝ))) (|d1| / 400)) := by
      have h1 : ((1/400 : ℝ) * d1)^2 / (k:ℝ) = d1^2 / (160000 * (k:ℝ)) := by ring
      have h2 : |(1/400 : ℝ) * d1| = |d1| / 400 := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/400 by norm_num)]; ring
      unfold chernoffEnv
      rw [h1, h2]
    have hBmE : chernoffEnv (m:ℝ) ((1/32 : ℝ) * (d2 - (13/3)*d1))
        = Real.exp (-min ((d2 - (13/3)*d1)^2 / (1024 * (m:ℝ)))
            (|d2 - (13/3)*d1| / 32)) := by
      have h1 : ((1/32 : ℝ) * (d2 - (13/3)*d1))^2 / (m:ℝ)
          = (d2 - (13/3)*d1)^2 / (1024 * (m:ℝ)) := by ring
      have h2 : |(1/32 : ℝ) * (d2 - (13/3)*d1)| = |d2 - (13/3)*d1| / 32 := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/32 by norm_num)]; ring
      unfold chernoffEnv
      rw [h1, h2]
    have hG := negBinom_local k hk j
    rw [← hd1] at hG
    rw [hBgE] at hG
    by_cases hm0 : m = 0
    · have hjk : j = k := by rw [hmdef] at hm0; omega
      by_cases hl3 : l = 3 * k
      · -- `m = 0`, `l = 3k`: the geomQ bound plus sqrt compensation.
        have hjkR : (j:ℝ) = (k:ℝ) := by exact_mod_cast hjk
        have hl3R : (l:ℝ) = 3*(k:ℝ) := by exact_mod_cast hl3
        have hd1v : d1 = -3*(k:ℝ) := by rw [hd1, hjkR]; ring
        have hd2v : d2 = -13*(k:ℝ) := by rw [hd2, hl3R]; ring
        have hMle : fiberT muB m (l - 3*k) ≤ 1 := by
          rw [hm0]
          exact fiberT_le_one muB muB_nonneg summable_muB tsum_muB 0 (l - 3*k)
        have hBg0 : (9:ℝ)*(k:ℝ)/160000
            ≤ min (d1^2/(160000*(k:ℝ))) (|d1|/400) := by
          apply le_min
          · rw [hd1v, div_le_div_iff₀ (by norm_num : (0:ℝ) < 160000)
              (by positivity : (0:ℝ) < 160000 * (k:ℝ))]
            have h1 : ((-3:ℝ)*(k:ℝ))^2 = 9*(k:ℝ)^2 := by ring
            rw [h1]
            nlinarith [sq_nonneg (k:ℝ)]
          · rw [hd1v]
            have habs : |(-3:ℝ)*(k:ℝ)| = 3*(k:ℝ) := by
              rw [abs_mul, show |(-3:ℝ)| = 3 by norm_num, abs_of_nonneg hkR.le]
            rw [habs, div_le_div_iff₀ (by norm_num : (0:ℝ) < 160000) (by norm_num : (0:ℝ) < 400)]
            nlinarith [hkR.le]
        have hS0 : fiberT geomQ k j * fiberT muB m (l - 3*k)
            ≤ 2500 * Real.exp (-(9 * (k:ℝ) / 160000)) / Real.sqrt ((k:ℝ)+1) := by
          have hexp : Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
              ≤ Real.exp (-(9 * (k:ℝ) / 160000)) :=
            Real.exp_le_exp.mpr (neg_le_neg hBg0)
          calc fiberT geomQ k j * fiberT muB m (l - 3*k)
              ≤ (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
                  / Real.sqrt ((k:ℝ)+1)) * 1 :=
                mul_le_mul hG hMle (fiberT_nonneg muB muB_nonneg m (l - 3*k)) (by positivity)
            _ = 2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
                / Real.sqrt ((k:ℝ)+1) := mul_one _
            _ ≤ 2500 * Real.exp (-(9 * (k:ℝ) / 160000)) / Real.sqrt ((k:ℝ)+1) := by
                have hsp : (0:ℝ) < Real.sqrt ((k:ℝ)+1) :=
                  Real.sqrt_pos.mpr (by linarith [hkR])
                rw [div_le_div_iff₀ hsp hsp]
                nlinarith [mul_nonneg
                  (sub_nonneg.mpr
                    (mul_le_mul_of_nonneg_left hexp (by norm_num : (0:ℝ) ≤ 2500)))
                  (Real.sqrt_nonneg ((k:ℝ)+1))]
        have hmin0 : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
            ((1/10^7) * Real.sqrt (d1^2 + d2^2)) ≤ (178/10^14)*(k:ℝ) := by
          apply le_trans (min_le_left _ _)
          have hR2 : d1^2 + d2^2 = 178*(k:ℝ)^2 := by rw [hd1v, hd2v]; ring
          rw [hR2, div_le_iff₀ hkR]
          exact le_of_eq (by ring)
        have hAB0 : (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
            * (1000 * Real.exp ((k:ℝ)/2000000))
            ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
          have hexp3 : Real.exp (-(9 * (k:ℝ) / 160000) + (k:ℝ)/2000000)
              ≤ Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
            Real.exp_le_exp.mpr (by linarith [hmin0, hkR])
          have heq : (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
              * (1000 * Real.exp ((k:ℝ)/2000000))
              = 2500 * 1000 * Real.exp (-(9 * (k:ℝ) / 160000) + (k:ℝ)/2000000) := by
            have h1 : (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
                * (1000 * Real.exp ((k:ℝ)/2000000))
                = (2500*1000) * (Real.exp (-(9 * (k:ℝ) / 160000))
                    * Real.exp ((k:ℝ)/2000000)) := by ring
            rw [h1, ← Real.exp_add]
          rw [heq]
          calc 2500 * 1000 * Real.exp (-(9 * (k:ℝ) / 160000) + (k:ℝ)/2000000)
              ≤ 2500 * 1000 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_left hexp3 (by norm_num)
            _ ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
        have hfin := div_sqrt_comp k m hk (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
          (10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
            ((1/10^7) * Real.sqrt (d1^2 + d2^2)))) (by positivity) hAB0
        rw [hm0] at hfin
        simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one] at hfin
        exact le_trans hS0 hfin
      · -- `m = 0`, `l ≠ 3k`: the μB fiber vanishes.
        have hM0 : fiberT muB m (l - 3*k) = 0 := by
          rw [hm0, fiberT_zero]
          simp [show l - 3*k ≠ 0 by omega]
        rw [hM0, mul_zero]
        positivity
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hM := muB_local m hm1 (l - 3*k)
      have harg : (1/32 : ℝ) * (↑(l - 3*k) - (13/3) * (m:ℝ))
          = (1/32) * (d2 - (13/3)*d1) := by
        rw [hlR, hmR, heq2]
      rw [harg, hBmE] at hM
      have hprod : fiberT geomQ k j * fiberT muB m (l - 3*k)
          ≤ (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
              / Real.sqrt ((k:ℝ)+1))
            * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                (|d2-(13/3)*d1|/32)) / Real.sqrt ((m:ℝ)+1)) :=
        mul_le_mul hG hM (fiberT_nonneg muB muB_nonneg m (l - 3*k)) (by positivity)
      have hcomb2 : (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
            / Real.sqrt ((k:ℝ)+1))
          * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
              (|d2-(13/3)*d1|/32)) / Real.sqrt ((m:ℝ)+1))
          = 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
            / (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1)) := by
        have hexp : Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
            * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
            = Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400)))
            * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                (|d2-(13/3)*d1|/32)))
            = 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))) := by
          rw [show (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400)))
              * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                  (|d2-(13/3)*d1|/32)))
              = (2500*15000) * (Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
                  * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                      (|d2-(13/3)*d1|/32))) by ring, hexp]
          norm_num
        rw [div_mul_div_comm, h1]
      rw [hcomb2] at hprod
      have hmR' : (m:ℝ) ≤ Real.sqrt (d1^2 + d2^2) + 3*(k:ℝ) := by
        rw [hmR]
        have h1 : (j:ℝ) - (k:ℝ) ≤ |d1| + 3*(k:ℝ) := by
          have hd : (j:ℝ) - (k:ℝ) = d1 + 3*(k:ℝ) := by rw [hd1]; ring
          rw [hd]; linarith [le_abs_self d1]
        have h2 : |d1| ≤ Real.sqrt (d1^2 + d2^2) := by
          have h : d1^2 ≤ d1^2 + d2^2 := by nlinarith [sq_nonneg d2]
          calc |d1| = Real.sqrt (d1^2) := (Real.sqrt_sq_eq_abs d1).symm
            _ ≤ Real.sqrt (d1^2 + d2^2) := Real.sqrt_le_sqrt h
        linarith [h1, h2]
      by_cases hmk : k ≤ m
      · -- `m ≥ k`: prefactor `≤ 1/(k+1)` directly, `exp_bound` for the exponent.
        have hexp := exp_bound k hk m hm1 hmk d1 d2 hmR'
        have hexp2 : Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
            + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
            ≤ Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp)
        have hsqrt : (k:ℝ) + 1 ≤ Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1) := by
          have h1 : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt ((m:ℝ)+1) := by
            apply Real.sqrt_le_sqrt
            have hkm : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmk
            linarith
          calc (k:ℝ) + 1 = Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) :=
                (Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (k:ℝ)+1)).symm
            _ ≤ Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        have hab : 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
            + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
            ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
          calc 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
              ≤ 37500000 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_left hexp2 (by norm_num)
            _ ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
        exact le_trans hprod (by gcongr)
      · -- `m < k`: `exp_bound_small_m` plus sqrt compensation.
        have hmk' : m < k := Nat.lt_of_not_ge hmk
        have hj2 : (j:ℝ) < 2*(k:ℝ) := by
          have hj2n : j < 2*k := by rw [hmdef] at hmk'; omega
          exact_mod_cast hj2n
        have hd1neg : d1 < 0 := by
          rw [hd1]
          have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
          linarith [hj2, hk0]
        have hd1le : |d1| ≤ 3*(k:ℝ) := by
          rw [abs_of_neg hd1neg]
          have hjkR : (k:ℝ) ≤ (j:ℝ) := by exact_mod_cast hvalid.1
          rw [hd1]; linarith [hjkR]
        have hd1gt : (2:ℝ)*(k:ℝ) < |d1| := by
          rw [abs_of_neg hd1neg, hd1]
          linarith [hj2]
        have hBg' : (k:ℝ)/40000
            ≤ min (d1^2/(160000*(k:ℝ))) (|d1|/400) := by
          apply le_min
          · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 40000)
              (by positivity : (0:ℝ) < 160000 * (k:ℝ))]
            have h1 : (4:ℝ)*(k:ℝ)^2 ≤ d1^2 := by
              have h2 : (2*(k:ℝ))^2 ≤ |d1|^2 :=
                pow_le_pow_left₀ (by linarith [hkR]) hd1gt.le 2
              rw [sq_abs] at h2
              have h3 : (2*(k:ℝ))^2 = 4*(k:ℝ)^2 := by ring
              rw [h3] at h2
              exact h2
            have h4 : (k:ℝ)*(160000*(k:ℝ)) = ((4:ℝ)*(k:ℝ)^2)*40000 := by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 40000)
          · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 40000)
              (by norm_num : (0:ℝ) < 400)]
            have h6 : (k:ℝ)/100 ≤ |d1| := by linarith [hd1gt, hkR.le]
            have h7 : (k:ℝ)*400 = ((k:ℝ)/100)*40000 := by ring
            rw [h7]
            exact mul_le_mul_of_nonneg_right h6 (by norm_num : (0:ℝ) ≤ 40000)
        have hexp := exp_bound_small_m k hk m hm1 hmk' d1 d2 hmR' hd1le hBg'
        have hAB : (37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
            + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))))
            * (1000 * Real.exp ((k:ℝ)/2000000))
            ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
          have hexp3 : Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
              + (k:ℝ)/2000000)
              ≤ Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
            Real.exp_le_exp.mpr (by linarith [hexp])
          have heq : (37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))))
              * (1000 * Real.exp ((k:ℝ)/2000000))
              = 37500000 * 1000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                  + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
                  + (k:ℝ)/2000000) := by
            have h1 : (37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))))
                * (1000 * Real.exp ((k:ℝ)/2000000))
                = (37500000*1000) * (Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                    + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
                    * Real.exp ((k:ℝ)/2000000)) := by ring
            rw [h1, ← Real.exp_add]
          rw [heq]
          calc 37500000 * 1000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
              + (k:ℝ)/2000000)
              ≤ 37500000 * 1000 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_left hexp3 (by norm_num)
            _ ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
        exact le_trans hprod (div_sqrt_comp k m hk _ _ (by positivity) hAB)
  · rw [if_neg hvalid]
    positivity

/-! ### Helpers for `lemma_7_7` (transplanted 2026-12-06)

The transitive dependency closure of the `lemma_7_7` proof from
`~/workspace/scratch_holdchernoff.lean` (60 declarations), proved on the
standard axioms. `firstPassProb` above was redefined to the
paths-ending-at-first-passage form (the scratch `firstPassProbFixed`);
references renamed accordingly. -/

lemma holdProb_zero_left (l : ℕ) : holdProb 0 l = 0 := by
  unfold holdProb
  rw [if_neg (by omega : ¬ (1 : ℕ) ≤ 0)]

lemma length_le_sum_fst {w : List (ℕ × ℕ)} (h : ∀ v ∈ w, 1 ≤ v.1) :
    w.length ≤ w.sum.1 := by
  induction w with
  | nil => simp
  | cons v ws ih =>
    simp only [List.length_cons, List.sum_cons]
    have h1 : 1 ≤ v.1 := h v (List.mem_cons.mpr (Or.inl rfl))
    have h2 : ws.length ≤ ws.sum.1 := ih (fun u hu => h u (List.mem_cons.mpr (Or.inr hu)))
    have h3 : (v + ws.sum).1 = v.1 + ws.sum.1 := rfl
    omega

lemma majorant_nonneg (j : ℕ) (w : List (ℕ × ℕ)) :
    0 ≤ (if w.length ≤ j then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
  by_cases hw : w.length ≤ j
  · rw [if_pos hw]
    apply List.prod_nonneg
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨v, -, rfl⟩ := ha
    exact holdProb_nonneg v.1 v.2
  · rw [if_neg hw]

lemma firstPassProbFixed_term_nonneg (s : ℕ) (j l : ℕ) (w : List (ℕ × ℕ)) :
    0 ≤ (if firstPassIdx s w = some w.length ∧ w.sum = (j, l)
      then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
  by_cases hc : firstPassIdx s w = some w.length ∧ w.sum = (j, l)
  · rw [if_pos hc]
    apply List.prod_nonneg
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨v, -, rfl⟩ := ha
    exact holdProb_nonneg v.1 v.2
  · rw [if_neg hc]

lemma summable_firstPassProbFixed (s j l : ℕ) :
    Summable (fun w : List (ℕ × ℕ) =>
      if firstPassIdx s w = some w.length ∧ w.sum = (j, l)
      then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
  have hGsum : Summable (fun w : List (ℕ × ℕ) =>
      if w.length ≤ j then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
    have hGeq : (fun w : List (ℕ × ℕ) =>
        if w.length ≤ j then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0)
        = fun w => ∑ m ∈ Finset.range (j + 1),
          (if w.length = m then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
      funext w
      rw [Finset.sum_ite_eq _ w.length _]
      by_cases hw : w.length ≤ j
      · rw [if_pos hw, if_pos (Finset.mem_range.mpr (by omega : w.length < j + 1))]
      · rw [if_neg hw, if_neg (Finset.mem_range.not.mpr (by omega : ¬ w.length < j + 1))]
    rw [hGeq]
    exact summable_sum (fun m _ => (pair_list_tsum_prod m).1)
  apply Summable.of_nonneg_of_le _ _ hGsum
  · intro w
    exact firstPassProbFixed_term_nonneg s j l w
  · intro w
    by_cases hc : firstPassIdx s w = some w.length ∧ w.sum = (j, l)
    · rw [if_pos hc]
      by_cases hprod : ((w.map (fun v => holdProb v.1 v.2)).prod) = 0
      · rw [hprod]
        by_cases hw : w.length ≤ j
        · rw [if_pos hw]
        · rw [if_neg hw]
      · have hge : ∀ v ∈ w, 1 ≤ v.1 := by
          intro v hv
          by_contra hlt
          push_neg at hlt
          have hv0 : v.1 = 0 := by omega
          have hz : holdProb v.1 v.2 = 0 := by rw [hv0]; exact holdProb_zero_left v.2
          have hmem : (0 : ℝ) ∈ w.map (fun v => holdProb v.1 v.2) := by
            rw [← hz]; exact List.mem_map_of_mem hv
          exact hprod (List.prod_eq_zero_iff.mpr hmem)
        have hlen : w.length ≤ j := by
          have h1 := length_le_sum_fst hge
          have h2 : w.sum.1 = j := by rw [hc.2]
          omega
        rw [if_pos hlen]
    · rw [if_neg hc]
      exact majorant_nonneg j w

/-- Non-degeneracy witness: the fixed definition is not vacuous — the
single Hold step `[(1, 3)]` has first passage at level `2` with mass `1/4`. -/

lemma firstPassIdx_eq_length_iff {s : ℕ} {vs : List (ℕ × ℕ)} :
    firstPassIdx s vs = some vs.length ↔
      (∀ i, i < vs.length → (vs.take i).sum.2 ≤ s) ∧ s < vs.sum.2 := by
  have hfind : firstPassIdx s vs =
      (List.range (vs.length + 1)).find? (fun k => s < (vs.take k).sum.2) := by
    simp [firstPassIdx]
  rw [hfind, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, i, hi, hget, hneg⟩
    have hi_eq : i = vs.length := by
      rw [List.getElem_range hi] at hget
      exact hget
    subst hi_eq
    constructor
    · intro j hj
      have h3 := hneg j hj
      rw [List.getElem_range (show j < (List.range (vs.length + 1)).length by
        rw [List.length_range]; omega)] at h3
      have h4 : ¬ s < (vs.take j).sum.2 := by simpa using h3
      omega
    · simp only [List.take_length] at hp
      exact of_decide_eq_true hp
  · rintro ⟨hpre, hlast⟩
    refine ⟨?_, vs.length, ?_, ?_, ?_⟩
    · show decide (s < (vs.take vs.length).sum.2) = true
      rw [List.take_length]
      exact decide_eq_true hlast
    · rw [List.length_range]; omega
    · rw [List.getElem_range (show vs.length < (List.range (vs.length + 1)).length by
        rw [List.length_range]; omega)]
    · intro j hj
      rw [List.getElem_range (show j < (List.range (vs.length + 1)).length by
        rw [List.length_range]; omega)]
      have hle := hpre j (by omega)
      simpa using hle

/-- The `k`-th first-passage term: paths of length `k` whose first passage
happens at step `k` (all earlier partial `l`-sums are `≤ s`, the total is
`(j, l)`). -/

noncomputable def fpTerm (s k j l : ℕ) : ℝ :=
  ∑' vs : List (ℕ × ℕ),
    if vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
    then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0

set_option maxHeartbeats 400000 in
lemma firstPassProbFixed_eq_tsum_fpTerm (s j l : ℕ) :
    firstPassProb s j l = ∑' k, fpTerm s k j l := by
  have hA : (∑' w : List (ℕ × ℕ),
        if firstPassIdx s w = some w.length ∧ w.sum = (j, l)
        then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0)
      = ∑' x : Σ k : ℕ, {vs : List (ℕ × ℕ) // vs.length = k},
        (if firstPassIdx s x.2.1 = some x.2.1.length ∧ x.2.1.sum = (j, l)
        then ((x.2.1.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
    exact ((Equiv.sigmaFiberEquiv List.length).tsum_eq _).symm
  have hfiber : ∀ k : ℕ, Summable (fun vs : {vs : List (ℕ × ℕ) // vs.length = k} =>
      (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0)) := by
    intro k
    apply Summable.of_nonneg_of_le
      (f := fun vs : {vs : List (ℕ × ℕ) // vs.length = k} =>
        ((vs.1.map (fun v => holdProb v.1 v.2)).prod))
    · intro vs
      by_cases hc : firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      · rw [if_pos hc]
        apply List.prod_nonneg
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨v, -, rfl⟩ := ha
        exact holdProb_nonneg v.1 v.2
      · rw [if_neg hc]
    · intro vs
      by_cases hc : firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      · rw [if_pos hc]
      · rw [if_neg hc]
        apply List.prod_nonneg
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨v, -, rfl⟩ := ha
        exact holdProb_nonneg v.1 v.2
    · have h2 : Summable (fun vs : {vs : List (ℕ × ℕ) // vs.length = k} =>
          ((vs.1.map (fun v => holdProb v.1 v.2)).prod)) := by
        have h := (pair_list_tsum_prod k).1
        have h2' := h.comp_injective
          (Subtype.val_injective (p := fun vs : List (ℕ × ℕ) => vs.length = k))
        have h3 : (fun vs : List (ℕ × ℕ) =>
              if vs.length = k then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
              ∘ Subtype.val
            = fun vs : {vs : List (ℕ × ℕ) // vs.length = k} =>
              ((vs.1.map (fun v => holdProb v.1 v.2)).prod) := by
          funext vs
          exact if_pos vs.2
        rw [h3] at h2'
        exact h2'
      exact h2
  have hgsum : Summable (fun k : ℕ => ∑' vs : {vs : List (ℕ × ℕ) // vs.length = k},
      (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0)) := by
    apply summable_of_ne_finset_zero (s := Finset.range (j + 1))
    intro k hk
    rw [Finset.mem_range] at hk
    push_neg at hk
    have hzero : ∀ vs : {vs : List (ℕ × ℕ) // vs.length = k},
        (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
        then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0) = 0 := by
      intro vs
      by_cases hc : firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      · rw [if_pos hc]
        by_contra hne
        have hge : ∀ v ∈ vs.1, 1 ≤ v.1 := by
          intro v hv
          by_contra hlt
          push_neg at hlt
          have hv0 : v.1 = 0 := by omega
          have hz : holdProb v.1 v.2 = 0 := by rw [hv0]; exact holdProb_zero_left v.2
          have hmem : (0 : ℝ) ∈ vs.1.map (fun v => holdProb v.1 v.2) := by
            rw [← hz]; exact List.mem_map_of_mem hv
          exact hne (List.prod_eq_zero_iff.mpr hmem)
        have h1 := length_le_sum_fst hge
        have h2 : vs.1.sum.1 = j := by rw [hc.2]
        have h3 : vs.1.length = k := vs.2
        omega
      · rw [if_neg hc]
    rw [tsum_congr hzero, tsum_zero]
  have hHasSumSig : HasSum (fun x : Σ k : ℕ, {vs : List (ℕ × ℕ) // vs.length = k} =>
      (if firstPassIdx s x.2.1 = some x.2.1.length ∧ x.2.1.sum = (j, l)
      then ((x.2.1.map (fun v => holdProb v.1 v.2)).prod) else 0))
      (firstPassProb s j l) := by
    have hsumSig : Summable (fun x : Σ k : ℕ, {vs : List (ℕ × ℕ) // vs.length = k} =>
        (if firstPassIdx s x.2.1 = some x.2.1.length ∧ x.2.1.sum = (j, l)
        then ((x.2.1.map (fun v => holdProb v.1 v.2)).prod) else 0)) := by
      have h2 : Summable ((fun w : List (ℕ × ℕ) =>
          if firstPassIdx s w = some w.length ∧ w.sum = (j, l)
          then ((w.map (fun v => holdProb v.1 v.2)).prod) else 0) ∘
          (Equiv.sigmaFiberEquiv List.length)) :=
        (Equiv.summable_iff (Equiv.sigmaFiberEquiv List.length)).mpr
          (summable_firstPassProbFixed s j l)
      exact h2
    have h3 := hsumSig.hasSum
    unfold firstPassProb
    rw [hA]
    exact h3
  have hsplit : (∑' k : ℕ, ∑' vs : {vs : List (ℕ × ℕ) // vs.length = k},
      (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0))
      = firstPassProb s j l := by
    have h1 := HasSum.sigma hHasSumSig (fun k => (hfiber k).hasSum)
    exact h1.tsum_eq
  have hconv : ∀ k : ℕ, (∑' vs : {vs : List (ℕ × ℕ) // vs.length = k},
      (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
      then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0))
      = fpTerm s k j l := by
    intro k
    have hsub : (∑' vs : {vs : List (ℕ × ℕ) // vs.length = k},
        (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
        then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0))
        = ∑' vs : List (ℕ × ℕ),
          (if vs.length = k then
            (if firstPassIdx s vs = some vs.length ∧ vs.sum = (j, l)
            then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) else 0) := by
      show (∑' vs : ↑{vs : List (ℕ × ℕ) | vs.length = k},
          (if firstPassIdx s vs.1 = some vs.1.length ∧ vs.1.sum = (j, l)
          then ((vs.1.map (fun v => holdProb v.1 v.2)).prod) else 0))
          = ∑' vs : List (ℕ × ℕ),
            (if vs.length = k then
              (if firstPassIdx s vs = some vs.length ∧ vs.sum = (j, l)
              then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) else 0)
      have h := tsum_subtype {vs : List (ℕ × ℕ) | vs.length = k}
        (fun vs => if firstPassIdx s vs = some vs.length ∧ vs.sum = (j, l)
          then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
      rw [h]
      apply tsum_congr
      intro vs
      rw [Set.indicator_apply]
      simp only [Set.mem_setOf_eq]
    rw [hsub]
    unfold fpTerm
    apply tsum_congr
    intro vs
    by_cases hlen : vs.length = k
    · rw [if_pos hlen]
      by_cases hL : firstPassIdx s vs = some vs.length ∧ vs.sum = (j, l)
      · rw [if_pos hL]
        have hchar := (firstPassIdx_eq_length_iff (s := s) (vs := vs)).mp hL.1
        have hsum2 : vs.sum.2 = l := congrArg Prod.snd hL.2
        rw [if_pos ⟨hlen, fun i hi => hchar.1 i (by omega), by omega, hL.2⟩]
      · rw [if_neg hL]
        rw [if_neg (fun h => hL ⟨(firstPassIdx_eq_length_iff (s := s) (vs := vs)).mpr
          ⟨fun i hi => h.2.1 i (by omega), by
            have hsum2 : vs.sum.2 = l := congrArg Prod.snd h.2.2.2
            omega⟩, h.2.2.2⟩)]
    · rw [if_neg hlen, if_neg (fun h => hlen h.1)]
  rw [← hsplit]
  exact tsum_congr hconv

lemma log_four_thirds_ge : (1/4 : ℝ) ≤ Real.log (4/3) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num)
  have h2 : Real.log (3/4 : ℝ) ≤ -1/4 := by linarith
  have h3 : Real.log (4/3 : ℝ) = -Real.log (3/4 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  linarith

lemma fiberT_muB_le (n u : ℕ) : fiberT muB n u ≤ 15000 := by
  by_cases hn : n = 0
  · subst hn
    rw [fiberT_zero]
    split_ifs <;> norm_num
  · have hn1 : 1 ≤ n := by omega
    have h := muB_local n hn1 u
    have hce : chernoffEnv (n:ℝ) ((1/32:ℝ) * ((u:ℝ) - (13/3)*(n:ℝ))) ≤ 1 := by
      unfold chernoffEnv
      apply Real.exp_le_one_iff.mpr
      apply neg_nonpos.mpr
      apply le_min
      · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
      · exact abs_nonneg _
    have hsqrt : (1:ℝ) ≤ Real.sqrt ((n:ℝ) + 1) := by
      rw [Real.one_le_sqrt]
      have h0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    calc fiberT muB n u
        ≤ 15000 * chernoffEnv (n:ℝ) ((1/32:ℝ) * ((u:ℝ) - (13/3)*(n:ℝ)))
            / Real.sqrt ((n:ℝ) + 1) := h
      _ ≤ 15000 / Real.sqrt ((n:ℝ) + 1) := by
          have h1 : 15000 * chernoffEnv (n:ℝ) ((1/32:ℝ) * ((u:ℝ) - (13/3)*(n:ℝ))) ≤ 15000 := by
            calc 15000 * chernoffEnv (n:ℝ) ((1/32:ℝ) * ((u:ℝ) - (13/3)*(n:ℝ)))
                ≤ 15000 * 1 := mul_le_mul_of_nonneg_left hce (by norm_num)
              _ = 15000 := mul_one _
          gcongr
      _ ≤ 15000 / 1 := by
          gcongr
      _ = 15000 := by norm_num

lemma holdProb_le_geom (a b : ℕ) : holdProb a b ≤ 3750 * (3/4:ℝ)^(a-1) := by
  by_cases ha : a = 0
  · subst ha
    rw [holdProb_zero_left]
    positivity
  · by_cases hb : b < 3
    · rw [holdProb_eq_zero_of_lt_three a b (by omega) hb]
      positivity
    · rw [holdProb_eq_geomQ_fiberT a b (by omega) (by omega), geomQ_apply a (by omega)]
      have hf := fiberT_muB_le (a-1) (b-3)
      calc (1/4) * (3/4:ℝ)^(a-1) * fiberT muB (a-1) (b-3)
          ≤ (1/4) * (3/4:ℝ)^(a-1) * 15000 := by
            apply mul_le_mul_of_nonneg_left hf (by positivity)
        _ = 3750 * (3/4:ℝ)^(a-1) := by ring

lemma holdProb_le_exp (a b : ℕ) :
    holdProb a b ≤ 3750 * Real.exp (-((b:ℝ) - 3)/500) := by
  by_cases ha : a = 0
  · subst ha
    rw [holdProb_zero_left]
    positivity
  · by_cases hb : b < 3
    · rw [holdProb_eq_zero_of_lt_three a b (by omega) hb]
      positivity
    · have ha1 : 1 ≤ a := by omega
      have hb3 : 3 ≤ b := by omega
      have hb3R : (3:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb3
      rw [holdProb_eq_geomQ_fiberT a b ha1 hb3, geomQ_apply a ha1]
      by_cases ha2 : a = 1
      · subst ha2
        have h10 : (1:ℕ) - 1 = 0 := rfl
        rw [h10, fiberT_zero]
        by_cases hbb : b - 3 = 0
        · rw [if_pos hbb]
          have hbv : (b:ℝ) = 3 := by exact_mod_cast (by omega : b = 3)
          rw [hbv]
          simp only [show (3:ℝ) - 3 = 0 by norm_num, neg_zero, zero_div, Real.exp_zero,
            pow_zero, mul_one]
          norm_num
        · rw [if_neg hbb]
          simp only [pow_zero, mul_one, mul_zero]
          positivity
      · have ha2' : 1 ≤ a - 1 := by omega
        have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
        have hfib := muB_local (a-1) ha2' (b-3)
        have hcast1 : (((a-1 : ℕ) : ℝ)) = (a:ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ a)]; norm_num
        have hcast2 : (((b-3 : ℕ) : ℝ)) = (b:ℝ) - 3 := by
          rw [Nat.cast_sub hb3]; norm_num
        rw [hcast1, hcast2] at hfib
        have hgeom : (1/4 : ℝ) * (3/4:ℝ)^(a-1) ≤ 1/4 := by
          apply mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/4)
          exact pow_le_one₀ (by norm_num) (by norm_num)
        have hsqrt1 : (1:ℝ) ≤ Real.sqrt (((a:ℝ) - 1) + 1) := by
          rw [Real.one_le_sqrt]
          linarith
        -- The `chernoffEnv` factor decays in `b` in both regimes.
        by_cases hcase : (13/3 : ℝ) * ((a:ℝ) - 1) ≤ ((b:ℝ) - 3) / 2
        · -- Case (i): `b` is large relative to `a`; Gaussian regime.
          set y : ℝ := (1/32 : ℝ) * (((b:ℝ) - 3) - (13/3) * ((a:ℝ) - 1)) with hy
          have hy1 : ((b:ℝ) - 3)/64 ≤ y := by
            rw [hy]
            linarith
          have hy0 : 0 ≤ y := by linarith
          have ha1R : ((a:ℝ) - 1) ≤ (3/26 : ℝ) * ((b:ℝ) - 3) := by linarith
          have hmin : ((b:ℝ) - 3)/500 ≤ min (y^2 / ((a:ℝ) - 1)) y := by
            apply le_min
            · rw [le_div_iff₀ (by linarith : (0:ℝ) < (a:ℝ) - 1)]
              have h1 : ((b:ℝ) - 3)/500 * ((a:ℝ) - 1) ≤ (((b:ℝ) - 3)/64)^2 := by
                have h1a : ((b:ℝ) - 3)/500 * ((a:ℝ) - 1)
                    ≤ ((b:ℝ) - 3)/500 * ((3/26:ℝ) * ((b:ℝ) - 3)) :=
                  mul_le_mul_of_nonneg_left ha1R (by linarith)
                have h1b : ((b:ℝ) - 3)/500 * ((3/26:ℝ) * ((b:ℝ) - 3))
                    ≤ (((b:ℝ) - 3)/64)^2 := by
                  nlinarith [sq_nonneg ((b:ℝ) - 3)]
                exact le_trans h1a h1b
              calc ((b:ℝ) - 3)/500 * ((a:ℝ) - 1)
                  ≤ (((b:ℝ) - 3)/64)^2 := h1
                _ ≤ y^2 := pow_le_pow_left₀ (by linarith) hy1 2
            · linarith
          have hce : chernoffEnv ((a:ℝ) - 1) y ≤ Real.exp (-((b:ℝ) - 3)/500) := by
            unfold chernoffEnv
            apply Real.exp_le_exp.mpr
            have habs : |y| = y := abs_of_nonneg hy0
            rw [habs]
            linarith [hmin]
          calc (1/4) * (3/4:ℝ)^(a-1) * fiberT muB (a-1) (b-3)
              ≤ (1/4) * (3/4:ℝ)^(a-1) * (15000 * Real.exp (-((b:ℝ) - 3)/500)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc fiberT muB (a-1) (b-3)
                    ≤ 15000 * chernoffEnv ((a:ℝ) - 1) y / Real.sqrt (((a:ℝ) - 1) + 1) := hfib
                  _ ≤ 15000 * Real.exp (-((b:ℝ) - 3)/500) := by
                      calc 15000 * chernoffEnv ((a:ℝ) - 1) y / Real.sqrt (((a:ℝ) - 1) + 1)
                          ≤ 15000 * Real.exp (-((b:ℝ) - 3)/500) / Real.sqrt (((a:ℝ) - 1) + 1) := by
                            gcongr
                        _ ≤ 15000 * Real.exp (-((b:ℝ) - 3)/500) / 1 := by
                            gcongr
                        _ = 15000 * Real.exp (-((b:ℝ) - 3)/500) := by norm_num
            _ ≤ (1/4) * 1 * (15000 * Real.exp (-((b:ℝ) - 3)/500)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                rw [mul_one]
                exact hgeom
            _ = 3750 * Real.exp (-((b:ℝ) - 3)/500) := by ring
        · -- Case (ii): `a` is large relative to `b`; geometric tail in `a`.
          push_neg at hcase
          have ha1R : (3/26 : ℝ) * ((b:ℝ) - 3) < (a:ℝ) - 1 := by linarith
          have hpow : (3/4:ℝ)^(a-1) ≤ Real.exp (-((b:ℝ) - 3)/500) := by
            have hcast : (((a-1 : ℕ) : ℝ)) = (a:ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ a)]; norm_num
            have h1 : (3/4:ℝ)^(a-1) = Real.exp (-(((a:ℝ) - 1) * Real.log (4/3))) := by
              conv_lhs => rw [← Real.exp_log (show (0:ℝ) < 3/4 by norm_num)]
              rw [← Real.exp_nat_mul, hcast]
              congr 1
              rw [show Real.log (3/4 : ℝ) = -Real.log (4/3 : ℝ) by
                rw [← Real.log_inv]; congr 1; norm_num]
              ring
            have h2 : ((3/26 : ℝ) * ((b:ℝ) - 3)) * (1/4)
                ≤ ((a:ℝ) - 1) * Real.log (4/3) :=
              mul_le_mul ha1R.le log_four_thirds_ge (by linarith) (by linarith)
            have h3 : ((b:ℝ) - 3)/500 ≤ ((3/26 : ℝ) * ((b:ℝ) - 3)) * (1/4) := by
              have hpos : (0:ℝ) ≤ (b:ℝ) - 3 := by linarith
              have e1 : ((b:ℝ) - 3)/500 = ((b:ℝ) - 3) * (1/500) := by ring
              have e2 : ((3/26 : ℝ) * ((b:ℝ) - 3)) * (1/4) = ((b:ℝ) - 3) * (3/104) := by ring
              rw [e1, e2]
              exact mul_le_mul_of_nonneg_left (by norm_num : (1/500:ℝ) ≤ 3/104) hpos
            rw [h1]
            apply Real.exp_le_exp.mpr
            linarith [h2, h3]
          calc (1/4) * (3/4:ℝ)^(a-1) * fiberT muB (a-1) (b-3)
              ≤ (1/4) * Real.exp (-((b:ℝ) - 3)/500) * 15000 := by
                apply mul_le_mul _ (fiberT_muB_le (a-1) (b-3))
                  (fiberT_nonneg muB muB_nonneg (a-1) (b-3)) (by positivity)
                exact mul_le_mul_of_nonneg_left hpow (by norm_num)
            _ = 3750 * Real.exp (-((b:ℝ) - 3)/500) := by ring

lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

lemma sqrt_exp_aux (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [← Real.sqrt_sq (Real.exp_nonneg (x / 2))]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Geometric-mean tail bound: decays in both `a` and `b`. -/

lemma holdProb_tail (a b : ℕ) :
    holdProb a b ≤ 3750 * Real.exp (-((b:ℝ) - 3)/1000) * (Real.sqrt (3/4:ℝ))^(a-1) := by
  have h1 := holdProb_le_exp a b
  have h2 := holdProb_le_geom a b
  have h0 := holdProb_nonneg a b
  have hsq : holdProb a b ^ 2
      ≤ (3750 * Real.exp (-((b:ℝ)-3)/500)) * (3750 * (3/4:ℝ)^(a-1)) := by
    rw [pow_two]
    exact mul_le_mul h1 h2 h0 (by positivity)
  have hle : holdProb a b
      ≤ Real.sqrt ((3750 * Real.exp (-((b:ℝ)-3)/500)) * (3750 * (3/4:ℝ)^(a-1))) := by
    rw [Real.le_sqrt h0 (by positivity)]
    exact hsq
  have hsqrt : Real.sqrt ((3750 * Real.exp (-((b:ℝ)-3)/500)) * (3750 * (3/4:ℝ)^(a-1)))
      = 3750 * Real.exp (-((b:ℝ)-3)/1000) * (Real.sqrt (3/4:ℝ))^(a-1) := by
    have e1 : (3750 * Real.exp (-((b:ℝ)-3)/500)) * (3750 * (3/4:ℝ)^(a-1))
        = (3750:ℝ)^2 * (Real.exp (-((b:ℝ)-3)/500) * (3/4:ℝ)^(a-1)) := by ring
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3750),
      Real.sqrt_mul (by positivity), sqrt_exp_aux,
      sqrt_pow_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4), mul_assoc]
    congr 1
    congr 1
    ring
  rw [hsqrt] at hle
  exact hle

lemma one_sub_exp_neg_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    have h2 : Real.log (1/2 : ℝ) ≤ -1/2 := by linarith
    have h3 : Real.log (2 : ℝ) = -Real.log (1/2 : ℝ) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    linarith
  have hexp : (1/2 : ℝ) ≤ Real.exp (-x) := by
    have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-x) := by
      apply Real.exp_le_exp.mpr
      linarith [hlog2, hx]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h1
    have h2 : (2:ℝ)⁻¹ = 1/2 := by norm_num
    rwa [h2] at h1
  have h2 : (x:ℝ) ≤ Real.exp x - 1 := by
    have h := Real.add_one_le_exp x
    linarith
  have h3 : 1 - Real.exp (-x) = Real.exp (-x) * (Real.exp x - 1) := by
    rw [mul_sub, ← Real.exp_add]
    simp
  rw [h3]
  calc x / 2 = (1/2) * x := by ring
    _ ≤ Real.exp (-x) * (Real.exp x - 1) :=
        mul_le_mul hexp h2 (by linarith) (Real.exp_nonneg _)

lemma tsum_geom_tail {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then r ^ n else 0) = r ^ N / (1 - r) := by
  have hge : (∑' n : ℕ, r ^ n) = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0.le hr1
  have hmul : (∑' n : ℕ, r ^ (n + N)) = r ^ N * (∑' n : ℕ, r ^ n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_add, mul_comm]
  have h2 : (∑' n : ℕ, if N ≤ n then r ^ n else 0) = ∑' n : ℕ, r ^ (n + N) := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun x : ↑(Function.support (fun n : ℕ => r ^ (n + N))) => (x : ℕ) + N)
    · intro ⟨a, ha⟩ ⟨b, hb⟩ h
      dsimp only at h
      exact Subtype.ext (Nat.add_right_cancel h)
    · intro n hn
      rw [Function.mem_support] at hn
      by_cases hN : N ≤ n
      · refine ⟨⟨n - N, ?_⟩, ?_⟩
        · rw [Function.mem_support, Nat.sub_add_cancel hN]
          exact pow_ne_zero _ hr0.ne'
        · show (n - N) + N = n
          omega
      · rw [if_neg hN] at hn
        exact absurd hn (by simp)
    · intro ⟨n, hn⟩
      show (if N ≤ n + N then r ^ (n + N) else 0) = r ^ (n + N)
      rw [if_pos (by omega : N ≤ n + N)]
  rw [h2, hmul, hge, div_eq_mul_inv]

lemma sqrt_three_fourths : Real.sqrt (3/4:ℝ) = Real.exp (-(Real.log (4/3)/2)) := by
  have h1 : (3/4:ℝ) = Real.exp (-Real.log (4/3)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 4/3)]
    norm_num
  rw [h1, sqrt_exp_aux]
  congr 1
  ring

lemma one_sub_sqrt_three_fourths_ge : (1/16:ℝ) ≤ 1 - Real.sqrt (3/4:ℝ) := by
  rw [sqrt_three_fourths]
  have hx0 : (0:ℝ) ≤ Real.log (4/3)/2 := by
    have h := log_four_thirds_ge
    linarith
  have hx : Real.log (4/3)/2 ≤ 1/2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)
    linarith
  have h := one_sub_exp_neg_ge hx0 hx
  have hge : (1/8:ℝ) ≤ Real.log (4/3)/2 := by linarith [log_four_thirds_ge]
  linarith

lemma geom_a_sum_le : (∑' a : ℕ, (Real.sqrt (3/4:ℝ))^(a-1)) ≤ 32 := by
  have hr0 : (0:ℝ) < Real.sqrt (3/4:ℝ) := by positivity
  have hr1 : Real.sqrt (3/4:ℝ) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle : ∀ a : ℕ, (Real.sqrt (3/4:ℝ))^(a-1) ≤ 2 * (Real.sqrt (3/4:ℝ))^a := by
    intro a
    by_cases ha : a = 0
    · subst ha
      norm_num
    · have hr2 : (1/2:ℝ) ≤ Real.sqrt (3/4:ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have h3 : (Real.sqrt (3/4:ℝ))^(a-1) * Real.sqrt (3/4:ℝ) = (Real.sqrt (3/4:ℝ))^a := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
      have h4 : (Real.sqrt (3/4:ℝ))^(a-1) * Real.sqrt (3/4:ℝ)
          ≤ (2 * (Real.sqrt (3/4:ℝ))^a) * Real.sqrt (3/4:ℝ) := by
        rw [h3]
        calc (Real.sqrt (3/4:ℝ))^a = (Real.sqrt (3/4:ℝ))^a * 1 := by rw [mul_one]
          _ ≤ (Real.sqrt (3/4:ℝ))^a * (2 * Real.sqrt (3/4:ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith [hr2]
          _ = (2 * (Real.sqrt (3/4:ℝ))^a) * Real.sqrt (3/4:ℝ) := by ring
      exact le_of_mul_le_mul_right h4 (by positivity : (0:ℝ) < Real.sqrt (3/4:ℝ))
  have hsum1 : Summable (fun a : ℕ => 2 * (Real.sqrt (3/4:ℝ))^a) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left 2
  have hsum0 : Summable (fun a : ℕ => (Real.sqrt (3/4:ℝ))^(a-1)) :=
    Summable.of_nonneg_of_le (fun a => by positivity) hle hsum1
  have hinv : (1 - Real.sqrt (3/4:ℝ))⁻¹ ≤ 16 := by
    have h := one_div_le_one_div_of_le (show (0:ℝ) < 1/16 by norm_num)
      one_sub_sqrt_three_fourths_ge
    rw [one_div, one_div] at h
    have h16 : ((1/16 : ℝ))⁻¹ = 16 := by norm_num
    rwa [h16] at h
  calc (∑' a : ℕ, (Real.sqrt (3/4:ℝ))^(a-1))
      ≤ ∑' a : ℕ, 2 * (Real.sqrt (3/4:ℝ))^a :=
        Summable.tsum_le_tsum hle hsum0 hsum1
    _ = 2 * (1 - Real.sqrt (3/4:ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
    _ ≤ 2 * 16 := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 32 := by norm_num

/-- The total `holdProb` mass with second coordinate `≥ t` decays like
`exp(-t/1000)`. -/

lemma holdProb_tail_tsum (t : ℕ) :
    (∑' p : ℕ × ℕ, if t ≤ p.2 then holdProb p.1 p.2 else 0)
      ≤ 10^9 * Real.exp (-((t:ℝ) - 3)/1000) := by
  set r : ℝ := Real.sqrt (3/4:ℝ) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hle : ∀ p : ℕ × ℕ, (if t ≤ p.2 then holdProb p.1 p.2 else 0)
      ≤ (if t ≤ p.2 then 3750 * Real.exp (-((p.2:ℝ) - 3)/1000) * r^(p.1-1) else 0) := by
    intro p
    by_cases h : t ≤ p.2
    · rw [if_pos h, if_pos h]
      exact holdProb_tail p.1 p.2
    · rw [if_neg h, if_neg h]
  have hR : Summable (fun a : ℕ => r^(a-1)) := by
    have h1 : ∀ a : ℕ, r^(a-1) ≤ 2 * r^a := by
      intro a
      by_cases ha : a = 0
      · subst ha
        norm_num
      · have hr2 : (1/2:ℝ) ≤ r := by
          rw [hr, Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have h3 : r^(a-1) * r = r^a := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
        have h4 : r^(a-1) * r ≤ (2 * r^a) * r := by
          rw [h3]
          calc r^a = r^a * 1 := by rw [mul_one]
            _ ≤ r^a * (2 * r) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith [hr2]
            _ = (2 * r^a) * r := by ring
        exact le_of_mul_le_mul_right h4 hr0
    exact Summable.of_nonneg_of_le (fun a => by positivity) h1
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2)
  have hE : ∀ b : ℕ, Real.exp (-((b:ℝ) - 3)/1000)
      = Real.exp (3/1000) * (Real.exp (-(1:ℝ)/1000))^b := by
    intro b
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hexp0 : (0:ℝ) < Real.exp (-(1:ℝ)/1000) := by positivity
  have hexp1 : Real.exp (-(1:ℝ)/1000) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hG : Summable (fun b : ℕ => if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0) := by
    have h1 : Summable (fun b : ℕ => (Real.exp (-(1:ℝ)/1000))^b) :=
      summable_geometric_of_lt_one hexp0.le hexp1
    apply Summable.of_nonneg_of_le _ _ ((h1.mul_left (3750 * Real.exp (3/1000))))
    · intro b
      by_cases h : t ≤ b
      · rw [if_pos h]
        positivity
      · rw [if_neg h]
    · intro b
      by_cases h : t ≤ b
      · rw [if_pos h, hE b]
        rw [mul_assoc]
      · rw [if_neg h]
        positivity
  have hGval : (∑' b : ℕ, if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0)
      = 3750 * Real.exp (3/1000) * (Real.exp (-(t:ℝ)/1000) / (1 - Real.exp (-(1:ℝ)/1000))) := by
    have h1 : ∀ b : ℕ, (if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0)
        = 3750 * Real.exp (3/1000) * (if t ≤ b then (Real.exp (-(1:ℝ)/1000))^b else 0) := by
      intro b
      by_cases h : t ≤ b
      · rw [if_pos h, if_pos h, hE b]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [tsum_congr h1, tsum_mul_left, tsum_geom_tail hexp0 hexp1]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hGbound : (∑' b : ℕ, if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0)
      ≤ 3750 * (6000 * Real.exp (-((t:ℝ) - 3)/1000)) := by
    rw [hGval]
    have hexp3 : Real.exp (3/1000 : ℝ) ≤ 3 := by
      have h1 : Real.exp (3/1000 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      linarith
    have h1m : (0:ℝ) ≤ 1 - Real.exp (-(1:ℝ)/1000) := by
      have h := one_sub_exp_neg_ge (show (0:ℝ) ≤ 1/1000 by norm_num)
        (show (1/1000:ℝ) ≤ 1/2 by norm_num)
      linarith
    have hinv : (1 - Real.exp (-(1:ℝ)/1000))⁻¹ ≤ 2000 := by
      have h := one_sub_exp_neg_ge (show (0:ℝ) ≤ 1/1000 by norm_num)
        (show (1/1000:ℝ) ≤ 1/2 by norm_num)
      have h2 := one_div_le_one_div_of_le (show (0:ℝ) < 1/2000 by norm_num)
        (show (1/2000:ℝ) ≤ 1 - Real.exp (-(1:ℝ)/1000) by linarith [h])
      rw [one_div, one_div] at h2
      have h2000 : ((1/2000 : ℝ))⁻¹ = 2000 := by norm_num
      rwa [h2000] at h2
    have hexp_t : Real.exp (-(t:ℝ)/1000) ≤ Real.exp (-((t:ℝ) - 3)/1000) := by
      apply Real.exp_le_exp.mpr
      have hle2 : ((t:ℝ) - 3) ≤ (t:ℝ) := by linarith
      linarith
    calc 3750 * Real.exp (3/1000) * (Real.exp (-(t:ℝ)/1000) / (1 - Real.exp (-(1:ℝ)/1000)))
        = 3750 * Real.exp (3/1000) * (Real.exp (-(t:ℝ)/1000) * (1 - Real.exp (-(1:ℝ)/1000))⁻¹) := by
          rw [div_eq_mul_inv (Real.exp (-(t:ℝ)/1000)) (1 - Real.exp (-(1:ℝ)/1000))]
      _ ≤ 3750 * 3 * (Real.exp (-((t:ℝ) - 3)/1000) * 2000) := by
          gcongr
      _ = 3750 * (6000 * Real.exp (-((t:ℝ) - 3)/1000)) := by ring
  have hFnonneg : ∀ p : ℕ × ℕ,
      0 ≤ (if t ≤ p.2 then 3750 * Real.exp (-((p.2:ℝ) - 3)/1000) * r^(p.1-1) else 0) := by
    intro p
    by_cases h : t ≤ p.2
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
  have hfib : ∀ a : ℕ, Summable (fun b : ℕ =>
      (if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) * r^(a-1) else 0)) := by
    intro a
    have heq : (fun b : ℕ => (if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) * r^(a-1) else 0))
        = fun b => r^(a-1) * (if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0) := by
      funext b
      by_cases h : t ≤ b <;> simp [h, mul_comm]
    rw [heq]
    exact hG.mul_left _
  have hFsum : Summable (fun p : ℕ × ℕ =>
      (if t ≤ p.2 then 3750 * Real.exp (-((p.2:ℝ) - 3)/1000) * r^(p.1-1) else 0)) := by
    apply (summable_prod_of_nonneg hFnonneg).mpr
    constructor
    · exact hfib
    · have heq : (fun a : ℕ => ∑' b : ℕ,
          (if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) * r^(a-1) else 0))
          = fun a => r^(a-1) * (∑' b : ℕ, if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0) := by
        funext a
        rw [← tsum_mul_left]
        apply tsum_congr
        intro b
        by_cases h : t ≤ b <;> simp [h, mul_comm]
      rw [heq]
      exact hR.mul_right _
  have hHsum : Summable (fun p : ℕ × ℕ => if t ≤ p.2 then holdProb p.1 p.2 else 0) :=
    Summable.of_nonneg_of_le (fun p => by
      by_cases h : t ≤ p.2
      · rw [if_pos h]
        exact holdProb_nonneg _ _
      · rw [if_neg h]) hle hFsum
  have hFval : (∑' p : ℕ × ℕ, (if t ≤ p.2 then 3750 * Real.exp (-((p.2:ℝ) - 3)/1000) * r^(p.1-1) else 0))
      = (∑' a : ℕ, r^(a-1)) * (∑' b : ℕ, if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0) := by
    rw [hFsum.tsum_prod' hfib]
    have hinner : ∀ a : ℕ, (∑' b : ℕ, (if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) * r^(a-1) else 0))
        = r^(a-1) * (∑' b : ℕ, if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0) := by
      intro a
      rw [← tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases h : t ≤ b <;> simp [h, mul_comm]
    simp_rw [hinner, tsum_mul_right]
  have ha_sum : (∑' a : ℕ, r^(a-1)) ≤ 32 := by
    have h := geom_a_sum_le
    rwa [← hr] at h
  calc (∑' p : ℕ × ℕ, if t ≤ p.2 then holdProb p.1 p.2 else 0)
      ≤ ∑' p : ℕ × ℕ, (if t ≤ p.2 then 3750 * Real.exp (-((p.2:ℝ) - 3)/1000) * r^(p.1-1) else 0) :=
        Summable.tsum_le_tsum hle hHsum hFsum
    _ = (∑' a : ℕ, r^(a-1)) * (∑' b : ℕ, if t ≤ b then 3750 * Real.exp (-((b:ℝ) - 3)/1000) else 0) := hFval
    _ ≤ 32 * (3750 * (6000 * Real.exp (-((t:ℝ) - 3)/1000))) := by
        apply mul_le_mul ha_sum hGbound (by
          apply tsum_nonneg
          intro b
          by_cases h : t ≤ b
          · rw [if_pos h]
            positivity
          · rw [if_neg h]) (by norm_num)
    _ ≤ 10^9 * Real.exp (-((t:ℝ) - 3)/1000) := by
        have hE : (0:ℝ) ≤ Real.exp (-((t:ℝ) - 3)/1000) := Real.exp_nonneg _
        calc 32 * (3750 * (6000 * Real.exp (-((t:ℝ) - 3)/1000)))
            = (32 * (3750 * 6000)) * Real.exp (-((t:ℝ) - 3)/1000) := by ring
          _ ≤ (10^9 : ℝ) * Real.exp (-((t:ℝ) - 3)/1000) :=
              mul_le_mul_of_nonneg_right (by norm_num) hE

/-- Snoc analogue of `tsum_list_cons_pair`: split a length-`m+1` path tsum at the
LAST element. -/

lemma tsum_list_snoc_pair (Φ : List (ℕ × ℕ) → ℝ) (m : ℕ) (s : ℕ × ℕ)
    (hsum : Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0))
    (hsum_fib : ∀ b : ℕ × ℕ, Summable (fun bs : List (ℕ × ℕ) =>
      if bs.length = m ∧ bs.sum + b = s then Φ (bs ++ [b]) else 0)) :
    (∑' vs : List (ℕ × ℕ), if vs.length = m + 1 ∧ vs.sum = s then Φ vs else 0)
      = ∑' b : ℕ × ℕ, ∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum + b = s then Φ (bs ++ [b]) else 0 := by
  have hi : Function.Injective
      (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) =>
        p.1.2 ++ [p.1.1]) := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ h
    dsimp only at h
    have hplen : p.2.length = m := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.1)]
    have hqlen : q.2.length = m := by
      by_contra hcon
      apply hq
      show (if q.2.length = m ∧ q.2.sum + q.1 = s then Φ (q.2 ++ [q.1]) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.1)]
    have happ := List.append_inj h (by rw [hplen, hqlen])
    exact Subtype.ext (Prod.ext (List.cons.inj happ.2).1 happ.1)
  have hf : Function.support (fun a : List (ℕ × ℕ) => if a.length = m + 1 ∧ a.sum = s then Φ a else 0) ⊆
      Set.range (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
        if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) =>
        p.1.2 ++ [p.1.1]) := by
    intro a ha
    have hne : (if a.length = m + 1 ∧ a.sum = s then Φ a else 0) ≠ 0 := ha
    by_cases hPc : a.length = m + 1 ∧ a.sum = s
    · have hane : a ≠ [] := by
        intro hnil
        simp [hnil] at hPc
      obtain ⟨b, x, rfl⟩ : ∃ b x, a = b ++ [x] := by
        exact ⟨a.dropLast, a.getLast hane, (List.dropLast_append_getLast hane).symm⟩
      have hb : b.length = m := by
        have h2 : (b ++ [x]).length = m + 1 := hPc.1
        simpa using h2
      have hsum : b.sum + x = s := by
        have h2 : (b ++ [x]).sum = s := hPc.2
        simpa using h2
      have hΦ : Φ (b ++ [x]) ≠ 0 := by
        have hPc' : (b ++ [x]).length = m + 1 ∧ (b ++ [x]).sum = s := ⟨by simp [hb], by simp [hsum]⟩
        rw [ite_eq_left hPc'] at hne
        exact hne
      have hGne : (if b.length = m ∧ b.sum + x = s then Φ (b ++ [x]) else 0) ≠ 0 := by
        rw [ite_eq_left ⟨hb, hsum⟩]
        exact hΦ
      exact ⟨⟨(x, b), hGne⟩, rfl⟩
    · exact absurd (ite_eq_right hPc) hne
  have hfg : ∀ x : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0),
      (if (x.1.2 ++ [x.1.1]).length = m + 1 ∧ (x.1.2 ++ [x.1.1]).sum = s then Φ (x.1.2 ++ [x.1.1]) else 0)
      = (if x.1.2.length = m ∧ x.1.2.sum + x.1.1 = s then Φ (x.1.2 ++ [x.1.1]) else 0) := by
    intro ⟨p, hp⟩
    have hplen : p.2.length = m := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.1)]
    have hpsum : p.2.sum + p.1 = s := by
      by_contra hcon
      apply hp
      show (if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) = 0
      rw [ite_eq_right (fun h => hcon h.2)]
    have hcond : (p.2 ++ [p.1]).length = m + 1 ∧ (p.2 ++ [p.1]).sum = s := by
      refine ⟨by simp [hplen], by simp [hpsum]⟩
    rw [ite_eq_left hcond, ite_eq_left ⟨hplen, hpsum⟩]
  have hval : (∑' vs : List (ℕ × ℕ), if vs.length = m + 1 ∧ vs.sum = s then Φ vs else 0)
      = ∑' p : (ℕ × ℕ) × List (ℕ × ℕ), (if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) :=
    tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.2.sum + p.1 = s then Φ (p.2 ++ [p.1]) else 0) => p.1.2 ++ [p.1.1]) hi hf hfg
  rw [hval, hsum.tsum_prod' hsum_fib]

lemma summable_fpTerm (s k j l : ℕ) :
    Summable (fun vs : List (ℕ × ℕ) =>
      if vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
      then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
  apply Summable.of_nonneg_of_le _ _ (summable_holdSum k j l)
  · intro vs
    by_cases h : vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
    · rw [if_pos h]
      exact List.prod_nonneg (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact holdProb_nonneg y.1 y.2)
    · rw [if_neg h]
  · intro vs
    by_cases h : vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
    · rw [if_pos h, if_pos ⟨h.1, h.2.2.2⟩]
    · rw [if_neg h]
      by_cases h2 : vs.length = k ∧ vs.sum = (j, l)
      · rw [if_pos h2]
        exact List.prod_nonneg (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact holdProb_nonneg y.1 y.2)
      · rw [if_neg h2]

/-- Bound A: dropping the prefix constraint, `fpTerm` is at most the
unconstrained `k`-fold Hold term. -/

lemma fpTerm_le_unconstrained (s k j l : ℕ) :
    fpTerm s k j l ≤ ∑' vs : List (ℕ × ℕ),
      if vs.length = k ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0 := by
  unfold fpTerm
  apply Summable.tsum_le_tsum _ (summable_fpTerm s k j l) (summable_holdSum k j l)
  intro vs
  by_cases h : vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
  · rw [if_pos h, if_pos ⟨h.1, h.2.2.2⟩]
  · rw [if_neg h]
    by_cases h2 : vs.length = k ∧ vs.sum = (j, l)
    · rw [if_pos h2]
      exact List.prod_nonneg (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact holdProb_nonneg y.1 y.2)
    · rw [if_neg h2]

lemma chernoffEnv2_le_one {n x y : ℝ} (hn : 0 ≤ n) : chernoffEnv2 n x y ≤ 1 := by
  unfold chernoffEnv2
  rw [Real.exp_le_one_iff]
  apply neg_nonpos.mpr
  apply le_min
  · exact div_nonneg (by positivity) hn
  · exact Real.sqrt_nonneg _

lemma sqrt_chernoffEnv2_le {n c x y : ℝ} (hn : 0 < n) (hc : 0 ≤ c) :
    Real.sqrt (chernoffEnv2 n (c * x) (c * y)) ≤ chernoffEnv2 n ((c/2) * x) ((c/2) * y) := by
  have hD2 : ((c/2) * x)^2 + ((c/2) * y)^2 = ((c * x)^2 + (c * y)^2) / 4 := by ring
  have hD : Real.sqrt (((c/2) * x)^2 + ((c/2) * y)^2)
      = Real.sqrt ((c * x)^2 + (c * y)^2) / 2 := by
    rw [hD2, Real.sqrt_div (by positivity : (0:ℝ) ≤ (c*x)^2 + (c*y)^2)]
    congr 1
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA : ((c * x)^2 + (c * y)^2) / 4 / n ≤ ((c * x)^2 + (c * y)^2) / n / 2 := by
    rw [div_div, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith [hn]) (by linarith [hn.le])
  have hmin : min (((c * x)^2 + (c * y)^2) / 4 / n) (Real.sqrt ((c * x)^2 + (c * y)^2) / 2)
      ≤ min (((c * x)^2 + (c * y)^2) / n) (Real.sqrt ((c * x)^2 + (c * y)^2)) / 2 := by
    have h1 : min (((c * x)^2 + (c * y)^2) / 4 / n) (Real.sqrt ((c * x)^2 + (c * y)^2) / 2)
        ≤ min (((c * x)^2 + (c * y)^2) / n / 2) (Real.sqrt ((c * x)^2 + (c * y)^2) / 2) :=
      min_le_min hA le_rfl
    have h2 : min (((c * x)^2 + (c * y)^2) / n / 2) (Real.sqrt ((c * x)^2 + (c * y)^2) / 2)
        = min (((c * x)^2 + (c * y)^2) / n) (Real.sqrt ((c * x)^2 + (c * y)^2)) / 2 := by
      rcases le_total (((c * x)^2 + (c * y)^2) / n) (Real.sqrt ((c * x)^2 + (c * y)^2)) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith : ((c * x)^2 + (c * y)^2) / n / 2 ≤ Real.sqrt ((c * x)^2 + (c * y)^2) / 2)]
      · rw [min_eq_right h, min_eq_right (by linarith : Real.sqrt ((c * x)^2 + (c * y)^2) / 2 ≤ ((c * x)^2 + (c * y)^2) / n / 2)]
    exact h1.trans_eq h2
  unfold chernoffEnv2
  rw [sqrt_exp_aux]
  apply Real.exp_le_exp.mpr
  rw [hD, hD2, neg_div]
  apply neg_le_neg
  exact hmin

/-- The prefix-conditioned product used in the last-step split of `fpTerm`. -/

noncomputable def fpPhi (s m l : ℕ) (vs : List (ℕ × ℕ)) : ℝ :=
  if (∀ i, i < m + 1 → (vs.take i).sum.2 ≤ s) ∧ s < l
  then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0

set_option maxHeartbeats 400000 in
/-- Last-step decomposition of `fpTerm`: split off the final Hold step. -/

lemma fpTerm_snoc (s m j l : ℕ) :
    fpTerm s (m + 1) j l = ∑' b : ℕ × ℕ, ∑' bs : List (ℕ × ℕ),
      if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
      then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0 := by
  have hsum : Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      if p.2.length = m ∧ p.2.sum + p.1 = (j, l) then
        (if (∀ i, i < m + 1 → ((p.2 ++ [p.1]).take i).sum.2 ≤ s) ∧ s < l
        then (((p.2 ++ [p.1]).map (fun v => holdProb v.1 v.2)).prod) else 0) else 0) := by
    apply Summable.of_nonneg_of_le (f := fun p : (ℕ × ℕ) × List (ℕ × ℕ) =>
      holdProb p.1.1 p.1.2 * (if p.2.length = m then ((p.2.map (fun v => holdProb v.1 v.2)).prod) else 0))
    · intro p
      by_cases h : p.2.length = m ∧ p.2.sum + p.1 = (j, l)
      · rw [if_pos h]
        by_cases h2 : (∀ i, i < m + 1 → ((p.2 ++ [p.1]).take i).sum.2 ≤ s) ∧ s < l
        · rw [if_pos h2]
          exact List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2)
        · rw [if_neg h2]
      · rw [if_neg h]
    · intro p
      by_cases h : p.2.length = m ∧ p.2.sum + p.1 = (j, l)
      · rw [if_pos h, if_pos h.1]
        by_cases h2 : (∀ i, i < m + 1 → ((p.2 ++ [p.1]).take i).sum.2 ≤ s) ∧ s < l
        · rw [if_pos h2]
          simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          rw [mul_comm]
        · rw [if_neg h2]
          exact mul_nonneg (holdProb_nonneg p.1.1 p.1.2) (List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2))
      · rw [if_neg h]
        by_cases h2 : p.2.length = m
        · rw [if_pos h2]
          exact mul_nonneg (holdProb_nonneg p.1.1 p.1.2) (List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2))
        · rw [if_neg h2]
          simp
    · apply summable_mul_of_summable_norm (f := fun v : ℕ × ℕ => holdProb v.1 v.2)
        (g := fun bs : List (ℕ × ℕ) => if bs.length = m then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0)
      · have heq : (fun v : ℕ × ℕ => ‖holdProb v.1 v.2‖) = (fun v : ℕ × ℕ => holdProb v.1 v.2) := by
          funext v
          rw [Real.norm_eq_abs, abs_of_nonneg (holdProb_nonneg v.1 v.2)]
        rw [heq]
        exact summable_holdProb_pair
      · have heq : (fun bs : List (ℕ × ℕ) => ‖if bs.length = m then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0‖)
            = (fun bs : List (ℕ × ℕ) => if bs.length = m then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
          funext bs
          rw [Real.norm_eq_abs, abs_of_nonneg]
          by_cases h2 : bs.length = m
          · rw [if_pos h2]
            exact List.prod_nonneg (fun x hx => by
              simp only [List.mem_map] at hx
              obtain ⟨y, _, rfl⟩ := hx
              exact holdProb_nonneg y.1 y.2)
          · rw [if_neg h2]
        rw [heq]
        exact (pair_list_tsum_prod m).1
  have hsum_fib : ∀ b : ℕ × ℕ, Summable (fun bs : List (ℕ × ℕ) =>
      if bs.length = m ∧ bs.sum + b = (j, l) then
        (if (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then (((bs ++ [b]).map (fun v => holdProb v.1 v.2)).prod) else 0) else 0) := by
    intro b
    apply Summable.of_nonneg_of_le (f := fun bs : List (ℕ × ℕ) =>
      holdProb b.1 b.2 * (if bs.length = m then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0))
    · intro bs
      by_cases h : bs.length = m ∧ bs.sum + b = (j, l)
      · rw [if_pos h]
        by_cases h2 : (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        · rw [if_pos h2]
          exact List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2)
        · rw [if_neg h2]
      · rw [if_neg h]
    · intro bs
      by_cases h : bs.length = m ∧ bs.sum + b = (j, l)
      · rw [if_pos h, if_pos h.1]
        by_cases h2 : (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        · rw [if_pos h2]
          simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          rw [mul_comm]
        · rw [if_neg h2]
          exact mul_nonneg (holdProb_nonneg b.1 b.2) (List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2))
      · rw [if_neg h]
        by_cases h2 : bs.length = m
        · rw [if_pos h2]
          exact mul_nonneg (holdProb_nonneg b.1 b.2) (List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2))
        · rw [if_neg h2]
          simp
    · exact (pair_list_tsum_prod m).1.mul_left (holdProb b.1 b.2)
  have hsnoc := tsum_list_snoc_pair (fpPhi s m l) m (j, l) hsum hsum_fib
  have hfp : fpTerm s (m + 1) j l = ∑' vs : List (ℕ × ℕ),
      if vs.length = m + 1 ∧ vs.sum = (j, l) then
        (if (∀ i, i < m + 1 → (vs.take i).sum.2 ≤ s) ∧ s < l
        then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) else 0 := by
    unfold fpTerm
    apply tsum_congr
    intro vs
    by_cases h1 : vs.length = m + 1 ∧ vs.sum = (j, l)
    · by_cases h2 : (∀ i, i < m + 1 → (vs.take i).sum.2 ≤ s) ∧ s < l
      · rw [if_pos ⟨h1.1, h2.1, h2.2, h1.2⟩, if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 ⟨h.2.1, h.2.2.1⟩), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.2.2⟩), if_neg h1]
  rw [hfp]
  refine hsnoc.trans ?_
  apply tsum_congr
  intro b
  apply tsum_congr
  intro bs
  show (if bs.length = m ∧ bs.sum + b = (j, l) then
      (if (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
      then (((bs ++ [b]).map (fun v => holdProb v.1 v.2)).prod) else 0) else 0)
    = (if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
      then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0)
  by_cases h1 : bs.length = m ∧ bs.sum + b = (j, l)
  · by_cases h2 : (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩]
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]

/-- Bound B: the last Hold step carries the `exp(-(l-s)/1000)` tail, while the
remaining `m`-fold term is bounded by `holdChernoff` (with `env2 ≤ 1`). -/

lemma fpTerm_tail_bound {C₀ c₀ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hb : ∀ k : ℕ, 1 ≤ k → ∀ j l : ℕ,
      (∑' vs : List (ℕ × ℕ), if vs.length = k ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
        ≤ C₀ * chernoffEnv2 k (c₀ * ((j:ℝ) - 4*k)) (c₀ * ((l:ℝ) - 16*k)) / (k + 1))
    (s m j l : ℕ) (hm : 1 ≤ m) (hsl : s < l) :
    fpTerm s (m + 1) j l ≤ (C₀ / ((m:ℝ) + 1)) * (10^9 * Real.exp (-(((l:ℝ) - s) - 3)/1000)) := by
  have hinner_sum : ∀ b : ℕ × ℕ, Summable (fun bs : List (ℕ × ℕ) =>
      if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
      then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0) := by
    intro b
    apply Summable.of_nonneg_of_le (f := fun bs : List (ℕ × ℕ) =>
      holdProb b.1 b.2 * (if bs.length = m then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0))
    · intro bs
      by_cases h : bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
      · rw [if_pos h]
        exact mul_nonneg (List.prod_nonneg (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact holdProb_nonneg y.1 y.2)) (holdProb_nonneg _ _)
      · rw [if_neg h]
    · intro bs
      by_cases h : bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
      · rw [if_pos h, if_pos h.1, mul_comm]
      · rw [if_neg h]
        by_cases h2 : bs.length = m
        · rw [if_pos h2]
          exact mul_nonneg (holdProb_nonneg _ _) (List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2))
        · rw [if_neg h2, mul_zero]
    · exact (pair_list_tsum_prod m).1.mul_left (holdProb b.1 b.2)
  have hinner : ∀ b : ℕ × ℕ,
      (∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0)
      ≤ holdProb b.1 b.2 * (∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum = (j - b.1, l - b.2) then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) := by
    intro b
    rw [← (summable_holdSum m (j - b.1) (l - b.2)).tsum_mul_left (holdProb b.1 b.2)]
    apply Summable.tsum_le_tsum _ (hinner_sum b)
      ((summable_holdSum m (j - b.1) (l - b.2)).mul_left (holdProb b.1 b.2))
    intro bs
    by_cases h : bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
    · rw [if_pos h]
      have hbj : b.1 ≤ j := by
        have h1 : bs.sum.1 + b.1 = j := congrArg Prod.fst h.2.1
        omega
      have hbl : b.2 ≤ l := by
        have h2 : bs.sum.2 + b.2 = l := congrArg Prod.snd h.2.1
        omega
      have hsum' : bs.sum = (j - b.1, l - b.2) := by
        apply Prod.ext
        · show bs.sum.1 = j - b.1
          have h1 : bs.sum.1 + b.1 = j := congrArg Prod.fst h.2.1
          omega
        · show bs.sum.2 = l - b.2
          have h2 : bs.sum.2 + b.2 = l := congrArg Prod.snd h.2.1
          omega
      rw [if_pos ⟨h.1, hsum'⟩, mul_comm]
    · rw [if_neg h]
      by_cases h2 : bs.length = m ∧ bs.sum = (j - b.1, l - b.2)
      · rw [if_pos h2]
        exact mul_nonneg (holdProb_nonneg _ _) (List.prod_nonneg (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact holdProb_nonneg y.1 y.2))
      · rw [if_neg h2, mul_zero]
  have hinner_zero : ∀ b : ℕ × ℕ, b.2 < l - s →
      (∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0) = 0 := by
    intro b hb2
    have hfun : (fun bs : List (ℕ × ℕ) =>
        if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0) = fun _ => 0 := by
      funext bs
      rw [if_neg]
      intro h
      have htake : (bs ++ [b]).take m = bs := by
        have hsub : m - bs.length = 0 := by omega
        rw [List.take_append, hsub]
        simp [List.take_of_length_le (show bs.length ≤ m by omega)]
      have hpre := h.2.2.1 m (by omega : m < m + 1)
      rw [htake] at hpre
      have h2 : bs.sum.2 + b.2 = l := congrArg Prod.snd h.2.1
      omega
    rw [hfun, tsum_zero]
  have hinner_le : ∀ b : ℕ × ℕ,
      (∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0)
      ≤ (C₀ / ((m:ℝ) + 1)) * holdProb b.1 b.2 := by
    intro b
    have hU := hb m hm (j - b.1) (l - b.2)
    have hE : chernoffEnv2 (m:ℝ) (c₀ * (((j - b.1 : ℕ):ℝ) - 4*(m:ℝ))) (c₀ * (((l - b.2 : ℕ):ℝ) - 16*(m:ℝ))) ≤ 1 :=
      chernoffEnv2_le_one (by positivity : (0:ℝ) ≤ (m:ℝ))
    calc (∑' bs : List (ℕ × ℕ),
          if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
          then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0)
        ≤ holdProb b.1 b.2 * (∑' bs : List (ℕ × ℕ),
          if bs.length = m ∧ bs.sum = (j - b.1, l - b.2) then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0) :=
          hinner b
      _ ≤ holdProb b.1 b.2 * (C₀ * 1 / ((m:ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (holdProb_nonneg _ _)
          calc (∑' bs : List (ℕ × ℕ),
              if bs.length = m ∧ bs.sum = (j - b.1, l - b.2) then ((bs.map (fun v => holdProb v.1 v.2)).prod) else 0)
              ≤ C₀ * chernoffEnv2 (m:ℝ) (c₀ * (((j - b.1 : ℕ):ℝ) - 4*(m:ℝ))) (c₀ * (((l - b.2 : ℕ):ℝ) - 16*(m:ℝ))) / ((m:ℝ) + 1) := hU
            _ ≤ C₀ * 1 / ((m:ℝ) + 1) := by gcongr
      _ = (C₀ / ((m:ℝ) + 1)) * holdProb b.1 b.2 := by ring
  have houter : (∑' b : ℕ × ℕ, ∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0)
      = ∑' b : ℕ × ℕ, if l - s ≤ b.2 then
        (∑' bs : List (ℕ × ℕ),
          if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
          then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0) else 0 := by
    apply tsum_congr
    intro b
    by_cases h : l - s ≤ b.2
    · rw [if_pos h]
    · rw [if_neg h, hinner_zero b (by omega : b.2 < l - s)]
  have hLHS_sum : Summable (fun b : ℕ × ℕ => if l - s ≤ b.2 then
      (∑' bs : List (ℕ × ℕ),
        if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0) else 0) := by
    apply Summable.of_nonneg_of_le (f := fun b : ℕ × ℕ => (C₀ / ((m:ℝ) + 1)) * holdProb b.1 b.2)
    · intro b
      by_cases h : l - s ≤ b.2
      · rw [if_pos h]
        apply tsum_nonneg
        intro bs
        by_cases h2 : bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
        · rw [if_pos h2]
          exact mul_nonneg (List.prod_nonneg (fun x hx => by
            simp only [List.mem_map] at hx
            obtain ⟨y, _, rfl⟩ := hx
            exact holdProb_nonneg y.1 y.2)) (holdProb_nonneg _ _)
        · rw [if_neg h2]
      · rw [if_neg h]
    · intro b
      by_cases h : l - s ≤ b.2
      · rw [if_pos h]
        exact hinner_le b
      · rw [if_neg h]
        exact mul_nonneg (by positivity) (holdProb_nonneg _ _)
    · exact summable_holdProb_pair.mul_left (C₀ / ((m:ℝ) + 1))
  have hRHS_sum : Summable (fun b : ℕ × ℕ => if l - s ≤ b.2 then (C₀ / ((m:ℝ) + 1)) * holdProb b.1 b.2 else 0) := by
    apply Summable.of_nonneg_of_le (f := fun b : ℕ × ℕ => (C₀ / ((m:ℝ) + 1)) * holdProb b.1 b.2)
    · intro b
      by_cases h : l - s ≤ b.2
      · rw [if_pos h]
        exact mul_nonneg (by positivity) (holdProb_nonneg _ _)
      · rw [if_neg h]
    · intro b
      by_cases h : l - s ≤ b.2
      · rw [if_pos h]
      · rw [if_neg h]
        exact mul_nonneg (by positivity) (holdProb_nonneg _ _)
    · exact summable_holdProb_pair.mul_left (C₀ / ((m:ℝ) + 1))
  rw [fpTerm_snoc, houter]
  calc (∑' b : ℕ × ℕ, if l - s ≤ b.2 then
        (∑' bs : List (ℕ × ℕ),
          if bs.length = m ∧ bs.sum + b = (j, l) ∧ (∀ i, i < m + 1 → ((bs ++ [b]).take i).sum.2 ≤ s) ∧ s < l
          then ((bs.map (fun v => holdProb v.1 v.2)).prod) * holdProb b.1 b.2 else 0) else 0)
      ≤ ∑' b : ℕ × ℕ, if l - s ≤ b.2 then (C₀ / ((m:ℝ) + 1)) * holdProb b.1 b.2 else 0 :=
        Summable.tsum_le_tsum (fun b => by
          by_cases h : l - s ≤ b.2
          · rw [if_pos h, if_pos h]
            exact hinner_le b
          · rw [if_neg h, if_neg h]) hLHS_sum hRHS_sum
    _ = (C₀ / ((m:ℝ) + 1)) * (∑' b : ℕ × ℕ, if l - s ≤ b.2 then holdProb b.1 b.2 else 0) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro b
        by_cases h : l - s ≤ b.2 <;> simp [h]
    _ ≤ (C₀ / ((m:ℝ) + 1)) * (10^9 * Real.exp (-(((l:ℝ) - s) - 3)/1000)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := holdProb_tail_tsum (l - s)
        have hcast : (((l - s : ℕ)):ℝ) = (l:ℝ) - s := by exact_mod_cast Nat.cast_sub hsl.le
        rwa [hcast] at h

/-- Per-term bound: geometric mean of the `holdChernoff` bound (A) and the
last-step tail bound (B). Both carry the `1/(m+1)` factor, so it survives. -/

lemma exp_neg_le_four_div_sq {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 4 / y ^ 2 := by
  have h1 : (1 : ℝ) + y / 2 ≤ Real.exp (y / 2) := by
    have h := Real.add_one_le_exp (y / 2)
    linarith
  have h2 : (y / 2) ^ 2 ≤ Real.exp y := by
    have h3 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h3]
    have h4 : (0 : ℝ) ≤ Real.exp (y / 2) := (Real.exp_pos _).le
    have h5 : (0 : ℝ) ≤ y / 2 := by linarith
    nlinarith [h1, h4, h5, mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0:ℝ) ≤ Real.exp (y / 2) + y / 2)]
  rw [Real.exp_neg]
  have h5 : (Real.exp y)⁻¹ ≤ ((y / 2) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith : (0:ℝ) < y / 2) 2) h2
  have h6 : ((y / 2 : ℝ) ^ 2)⁻¹ = 4 / y ^ 2 := by
    field_simp
    ring
  exact h5.trans_eq h6

/-- Geometric exponential sum: `∑' k, exp (-d * k) ≤ 1 + 1 / d` for `d > 0`. -/

lemma geom_exp_tsum_le {d : ℝ} (hd : 0 < d) :
    ∑' k : ℕ, Real.exp (-d * k) ≤ 1 + 1 / d := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hd1 : (1 : ℝ) + d ≠ 0 := by linarith
  have hr : (0 : ℝ) ≤ Real.exp (-d) := (Real.exp_pos _).le
  have hr1 : Real.exp (-d) < 1 := by
    have h := Real.exp_strictMono (show (-d) < (0 : ℝ) by linarith)
    simpa using h
  have htsum : ∑' k : ℕ, Real.exp (-d * k) = (1 - Real.exp (-d))⁻¹ := by
    have hterm : ∀ k : ℕ, Real.exp (-d * k) = Real.exp (-d) ^ k := by
      intro k
      rw [mul_comm (-d) (k : ℝ), Real.exp_nat_mul]
    rw [tsum_congr hterm]
    exact tsum_geometric_of_lt_one hr hr1
  rw [htsum]
  have h1 : Real.exp (-d) ≤ (1 + d)⁻¹ := by
    rw [Real.exp_neg]
    have h := Real.add_one_le_exp d
    exact inv_anti₀ (by linarith : (0:ℝ) < 1 + d) (by linarith : (1:ℝ) + d ≤ Real.exp d)
  have h2 : (0 : ℝ) < 1 - Real.exp (-d) := by linarith
  have h3 : d / (1 + d) ≤ 1 - Real.exp (-d) := by
    have h4 : (1 : ℝ) - (1 + d)⁻¹ = d / (1 + d) := by
      field_simp
      ring
    linarith [h1, h4]
  have h5 : (1 - Real.exp (-d))⁻¹ ≤ (d / (1 + d))⁻¹ :=
    inv_anti₀ (div_pos hd (by linarith : (0:ℝ) < 1 + d)) h3
  have h6 : (d / (1 + d))⁻¹ = 1 + 1 / d := by
    field_simp
    ring
  exact h5.trans_eq h6

/-- If `t ≤ x` and `0 ≤ t`, then `exp (-c * x ^ 2 / n) ≤ exp (-c * t * x / n)`. -/

lemma exp_neg_sq_le_exp_neg_mul {c n x t : ℝ} (hc : 0 < c) (hn : 0 < n)
    (ht : 0 ≤ t) (hx : t ≤ x) :
    Real.exp (-c * x ^ 2 / n) ≤ Real.exp (-c * t * x / n) := by
  apply Real.exp_le_exp.mpr
  have hx0 : (0 : ℝ) ≤ x := le_trans ht hx
  have h : t * x ≤ x ^ 2 := by
    have hnn : (0 : ℝ) ≤ x * (x - t) :=
      mul_nonneg hx0 (by linarith)
    nlinarith [hnn]
  have h2 : -c * x ^ 2 ≤ -c * t * x := by nlinarith [h, hc]
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn
  rw [div_le_iff₀ hn]
  have hcan : -c * t * x / n * n = -c * t * x := by field_simp
  rw [hcan]
  exact h2

/-- The Gaussian k-sum summand. -/

noncomputable def gaussTerm (n : ℕ) (a c : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-c * (((m : ℝ) - a) ^ 2 / n)) / ((m : ℝ) + 1)

/-- `x / n ≤ y / n` for `x ≤ y` and `0 < n`. -/

lemma div_le_div_of_le {x y n : ℝ} (hn : 0 < n) (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_le_iff₀ hn]
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hcan : y / n * n = y := by field_simp
  rw [hcan]
  exact h

lemma div_lt_div_of_lt {x y n : ℝ} (hn : 0 < n) (h : x < y) : x / n < y / n := by
  rw [div_lt_iff₀ hn]
  have hcan : y / n * n = y := by field_simp
  rw [hcan]
  exact h

lemma fpTerm_zero (s j l : ℕ) (hsl : s < l) : fpTerm s 0 j l = 0 := by
  unfold fpTerm
  have hfun : (fun vs : List (ℕ × ℕ) =>
        if vs.length = 0 ∧ (∀ i : ℕ, i < 0 → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
        then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) = fun _ => 0 := by
    funext vs
    rw [if_neg]
    rintro ⟨hlen, -, -, hsum⟩
    cases vs with
    | nil =>
      have hl : l = 0 := by simpa using (congrArg Prod.snd hsum).symm
      omega
    | cons a t => simp at hlen
  rw [hfun, tsum_zero]

lemma chernoffEnv_ge_exp_neg (n y : ℝ) : Real.exp (-|y|) ≤ chernoffEnv n y := by
  unfold chernoffEnv
  exact Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))

lemma min_pow_abs_ge {c₀ κ : ℝ} (hκpos : 0 < κ) (hκ1 : 2 * κ ≤ c₀) (hκ2 : 2 * κ ≤ c₀ ^ 2)
    (t : ℝ) (ht : 0 ≤ t) : 2 * κ * t - 2 * κ ≤ min (c₀ ^ 2 * t ^ 2) (c₀ * t) := by
  apply le_min
  · rcases le_total 1 t with ht1 | ht1
    · have h1 : 2 * κ * t ≤ c₀ ^ 2 * t := mul_le_mul_of_nonneg_right hκ2 ht
      have h2 : c₀ ^ 2 * t ≤ c₀ ^ 2 * t ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg c₀)
        nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
      linarith
    · have h1 : 2 * κ * t - 2 * κ ≤ 0 := by
        nlinarith [mul_nonneg hκpos.le (sub_nonneg.mpr ht1)]
      have h2 : (0 : ℝ) ≤ c₀ ^ 2 * t ^ 2 := by positivity
      linarith
  · have h1 : 2 * κ * t ≤ c₀ * t := mul_le_mul_of_nonneg_right hκ1 ht
    linarith

lemma min_sq_abs_ge {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκpos : 0 < κ) (hκ1 : 2 * κ ≤ c₀)
    (hκ2 : 2 * κ ≤ c₀ ^ 2) (x : ℝ) :
    2 * κ * |x| - 2 * κ ≤ min ((c₀ * x) ^ 2) |c₀ * x| := by
  have h := min_pow_abs_ge hκpos hκ1 hκ2 |x| (abs_nonneg x)
  rw [sq_abs] at h
  rw [mul_pow, abs_mul, abs_of_pos hc₀]
  exact h

lemma chernoffEnv2_one_le_exp {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκpos : 0 < κ)
    (hκ1 : 2 * κ ≤ c₀) (hκ2 : 2 * κ ≤ c₀ ^ 2) (x y : ℝ) :
    chernoffEnv2 1 (c₀ * x) (c₀ * y)
      ≤ Real.exp (2 * κ) * Real.exp (-κ * |x|) * Real.exp (-κ * |y|) := by
  have ha := min_sq_abs_ge hc₀ hκpos hκ1 hκ2 x
  have hb := min_sq_abs_ge hc₀ hκpos hκ1 hκ2 y
  have hsqrt : ∀ a b : ℝ, min (a ^ 2) |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    intro a b
    refine le_trans (min_le_right _ _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h2 : (0 : ℝ) ≤ b ^ 2 := sq_nonneg b
    linarith
  have hmin : (min ((c₀ * x) ^ 2) |c₀ * x| + min ((c₀ * y) ^ 2) |c₀ * y|) / 2
      ≤ min (((c₀ * x) ^ 2 + (c₀ * y) ^ 2) / 1) (Real.sqrt ((c₀ * x) ^ 2 + (c₀ * y) ^ 2)) := by
    apply le_min
    · have h1 : min ((c₀ * x) ^ 2) |c₀ * x| ≤ (c₀ * x) ^ 2 := min_le_left _ _
      have h2 : min ((c₀ * y) ^ 2) |c₀ * y| ≤ (c₀ * y) ^ 2 := min_le_left _ _
      have h3 : (0 : ℝ) ≤ (c₀ * x) ^ 2 + (c₀ * y) ^ 2 := by positivity
      rw [div_one]
      linarith
    · have h1 := hsqrt (c₀ * x) (c₀ * y)
      have h2 := hsqrt (c₀ * y) (c₀ * x)
      rw [add_comm ((c₀ * y) ^ 2) ((c₀ * x) ^ 2)] at h2
      linarith
  unfold chernoffEnv2
  calc Real.exp (-min (((c₀ * x) ^ 2 + (c₀ * y) ^ 2) / 1)
          (Real.sqrt ((c₀ * x) ^ 2 + (c₀ * y) ^ 2)))
      ≤ Real.exp (-((min ((c₀ * x) ^ 2) |c₀ * x| + min ((c₀ * y) ^ 2) |c₀ * y|) / 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg hmin)
    _ = Real.exp (-(min ((c₀ * x) ^ 2) |c₀ * x|) / 2)
          * Real.exp (-(min ((c₀ * y) ^ 2) |c₀ * y|) / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ (Real.exp κ * Real.exp (-κ * |x|)) * (Real.exp κ * Real.exp (-κ * |y|)) := by
        apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
        · rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [ha]
        · rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [hb]
    _ = Real.exp (2 * κ) * Real.exp (-κ * |x|) * Real.exp (-κ * |y|) := by
        rw [show (2 * κ) = κ + κ by ring, Real.exp_add]
        ring

lemma sqrt_one_add_le {κ s : ℝ} (hκpos : 0 < κ) (hκle : κ ≤ 1 / 2) (hs : 0 ≤ s) :
    Real.sqrt (1 + s) ≤ (8 / (3 * κ)) * Real.exp (3 * κ * s / 8) := by
  have hκne : κ ≠ 0 := ne_of_gt hκpos
  have hsqrt : Real.sqrt (1 + s) ≤ 1 + s := by
    rw [Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ 1 + s)]
    nlinarith [hs, sq_nonneg s]
  have hcoef : (1 : ℝ) ≤ 8 / (3 * κ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * κ)]
    linarith
  have hexp : 1 + 3 * κ * s / 8 ≤ Real.exp (3 * κ * s / 8) := by
    have h := Real.add_one_le_exp (3 * κ * s / 8)
    linarith
  calc Real.sqrt (1 + s) ≤ 1 + s := hsqrt
    _ ≤ (8 / (3 * κ)) * (1 + 3 * κ * s / 8) := by
        have h : (8 / (3 * κ)) * (1 + 3 * κ * s / 8) = 8 / (3 * κ) + s := by
          rw [mul_add, mul_one]
          congr 1
          field_simp
        rw [h]
        linarith
    _ ≤ (8 / (3 * κ)) * Real.exp (3 * κ * s / 8) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

lemma exp_exponent_le {κ : ℝ} (hκpos : 0 < κ) (s j l : ℕ) :
    2 * κ - κ * |(j : ℝ) - 4| - κ * |(l : ℝ) - 16| + 3 * κ * (s : ℝ) / 8
      ≤ 20 * κ - (κ / 2) * ((l : ℝ) - s) - (κ / 2) * |(j : ℝ) - s / 4| := by
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have e1 : κ * |(j : ℝ) - s / 4| ≤ κ * |(j : ℝ) - 4| + κ * ((s : ℝ) / 4 + 4) := by
    have htri : |(j : ℝ) - s / 4| ≤ |(j : ℝ) - 4| + ((s : ℝ) / 4 + 4) := by
      have h1 : |(j : ℝ) - s / 4| ≤ |(j : ℝ) - 4| + |(4 : ℝ) - s / 4| := by
        have heq : (j : ℝ) - s / 4 = ((j : ℝ) - 4) + (4 - s / 4) := by ring
        rw [heq]
        exact abs_add_le _ _
      have h2 : |(4 : ℝ) - s / 4| ≤ (s : ℝ) / 4 + 4 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    calc κ * |(j : ℝ) - s / 4| ≤ κ * (|(j : ℝ) - 4| + ((s : ℝ) / 4 + 4)) :=
          mul_le_mul_of_nonneg_left htri hκpos.le
      _ = κ * |(j : ℝ) - 4| + κ * ((s : ℝ) / 4 + 4) := by ring
  have e2 : κ * ((l : ℝ) - 16) ≤ κ * |(l : ℝ) - 16| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hκpos.le
  have h3 : (0 : ℝ) ≤ κ * |(j : ℝ) - 4| := by positivity
  have h4 : (0 : ℝ) ≤ κ * |(l : ℝ) - 16| := by positivity
  linarith [e1, e2, h3, h4, hκpos]

lemma env2_one_bound {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκpos : 0 < κ) (hκle : κ ≤ 1 / 2)
    (hκ1 : 2 * κ ≤ c₀) (hκ2 : 2 * κ ≤ c₀ ^ 2) (s j l : ℕ) :
    chernoffEnv2 1 (c₀ * ((j : ℝ) - 4)) (c₀ * ((l : ℝ) - 16))
      ≤ ((8 / (3 * κ)) * Real.exp (20 * κ)) * Real.exp (-(κ / 2) * ((l : ℝ) - s))
        / Real.sqrt (1 + s) * chernoffEnv (1 + s) ((κ / 2) * ((j : ℝ) - s / 4)) := by
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsqrt_pos : 0 < Real.sqrt (1 + (s : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
  have hL1 := chernoffEnv2_one_le_exp hc₀ hκpos hκ1 hκ2 ((j : ℝ) - 4) ((l : ℝ) - 16)
  have hL2 := sqrt_one_add_le hκpos hκle hsR
  have hR1 : Real.exp (-(κ / 2) * |(j : ℝ) - s / 4|)
      ≤ chernoffEnv (1 + (s : ℝ)) ((κ / 2) * ((j : ℝ) - s / 4)) := by
    have h := chernoffEnv_ge_exp_neg (1 + (s : ℝ)) ((κ / 2) * ((j : ℝ) - s / 4))
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < κ / 2)] at h
    have heq : -(κ / 2) * |(j : ℝ) - s / 4| = -((κ / 2) * |(j : ℝ) - s / 4|) := by ring
    rw [heq]
    exact h
  calc chernoffEnv2 1 (c₀ * ((j : ℝ) - 4)) (c₀ * ((l : ℝ) - 16)) * Real.sqrt (1 + (s : ℝ))
      ≤ (Real.exp (2 * κ) * Real.exp (-κ * |(j : ℝ) - 4|) * Real.exp (-κ * |(l : ℝ) - 16|))
          * ((8 / (3 * κ)) * Real.exp (3 * κ * (s : ℝ) / 8)) :=
        mul_le_mul hL1 hL2 (Real.sqrt_nonneg _) (by positivity)
    _ = (8 / (3 * κ)) * Real.exp (2 * κ - κ * |(j : ℝ) - 4| - κ * |(l : ℝ) - 16|
          + 3 * κ * (s : ℝ) / 8) := by
        rw [show (2 * κ - κ * |(j : ℝ) - 4| - κ * |(l : ℝ) - 16| + 3 * κ * (s : ℝ) / 8)
            = 2 * κ + (-κ * |(j : ℝ) - 4|) + (-κ * |(l : ℝ) - 16|) + 3 * κ * (s : ℝ) / 8 by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ (8 / (3 * κ)) * Real.exp (20 * κ - (κ / 2) * ((l : ℝ) - s)
          - (κ / 2) * |(j : ℝ) - s / 4|) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (exp_exponent_le hκpos s j l)) (by positivity)
    _ = ((8 / (3 * κ)) * Real.exp (20 * κ)) * Real.exp (-(κ / 2) * ((l : ℝ) - s))
          * Real.exp (-(κ / 2) * |(j : ℝ) - s / 4|) := by
        rw [show (20 * κ - (κ / 2) * ((l : ℝ) - s) - (κ / 2) * |(j : ℝ) - s / 4|)
            = 20 * κ + (-(κ / 2) * ((l : ℝ) - s)) + (-(κ / 2) * |(j : ℝ) - s / 4|) by ring,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ ((8 / (3 * κ)) * Real.exp (20 * κ)) * Real.exp (-(κ / 2) * ((l : ℝ) - s))
          * chernoffEnv (1 + (s : ℝ)) ((κ / 2) * ((j : ℝ) - s / 4)) :=
        mul_le_mul_of_nonneg_left hR1 (by positivity)

lemma fpTerm_one_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s j l : ℕ, s < l →
      fpTerm s 1 j l ≤ C * Real.exp (-c * ((l : ℝ) - s)) / Real.sqrt (1 + s)
        * chernoffEnv (1 + s) (c * ((j : ℝ) - s / 4)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hHC⟩ := holdChernoff
  set κ : ℝ := min (c₀ ^ 2) 1 / 2 with hκdef
  have hκpos : 0 < κ := by
    rw [hκdef]
    have h : 0 < min (c₀ ^ 2) 1 := lt_min (by positivity) one_pos
    linarith
  have h2κ : 2 * κ = min (c₀ ^ 2) 1 := by rw [hκdef]; ring
  have hκ1 : 2 * κ ≤ c₀ := by
    rw [h2κ]
    rcases le_total c₀ 1 with h1 | h1
    · refine le_trans (min_le_left _ _) ?_
      nlinarith [hc₀, h1]
    · exact le_trans (min_le_right _ _) h1
  have hκ2 : 2 * κ ≤ c₀ ^ 2 := by
    rw [h2κ]
    exact min_le_left _ _
  have hκle : κ ≤ 1 / 2 := by
    have h : min (c₀ ^ 2) 1 ≤ 1 := min_le_right _ _
    linarith [h2κ]
  refine ⟨(C₀ / 2) * ((8 / (3 * κ)) * Real.exp (20 * κ)), κ / 2, by positivity,
    by linarith, ?_⟩
  intro s j l hsl
  have hA : fpTerm s 1 j l
      ≤ (C₀ / 2) * chernoffEnv2 1 (c₀ * ((j : ℝ) - 4)) (c₀ * ((l : ℝ) - 16)) := by
    refine le_trans (fpTerm_le_unconstrained s 1 j l) ?_
    have h := hHC 1 le_rfl j l
    simp only [Nat.cast_one] at h
    norm_num at h
    linarith [h]
  have hB := env2_one_bound hc₀ hκpos hκle hκ1 hκ2 s j l
  calc fpTerm s 1 j l
      ≤ (C₀ / 2) * chernoffEnv2 1 (c₀ * ((j : ℝ) - 4)) (c₀ * ((l : ℝ) - 16)) := hA
    _ ≤ (C₀ / 2) * (((8 / (3 * κ)) * Real.exp (20 * κ)) * Real.exp (-(κ / 2) * ((l : ℝ) - s))
          / Real.sqrt (1 + s) * chernoffEnv (1 + s) ((κ / 2) * ((j : ℝ) - s / 4))) :=
        mul_le_mul_of_nonneg_left hB (by linarith)
    _ = ((C₀ / 2) * ((8 / (3 * κ)) * Real.exp (20 * κ))) * Real.exp (-(κ / 2) * ((l : ℝ) - s))
          / Real.sqrt (1 + s) * chernoffEnv (1 + s) ((κ / 2) * ((j : ℝ) - s / 4)) := by ring

lemma env_split (k j l : ℕ) (hk : 1 ≤ k) :
    chernoffEnv2 (k : ℝ) ((1 / (2 * 10^7) : ℝ) * ((j : ℝ) - 4 * k))
        ((1 / (2 * 10^7) : ℝ) * ((l : ℝ) - 16 * k))
      ≤ Real.exp (-(1/2) * min
            (272 * (1 / (2 * 10^7) : ℝ)^2 * ((k : ℝ) - (j + 4 * l) / 68)^2 / k)
            ((1 / (2 * 10^7) : ℝ) * Real.sqrt 272 * |(k : ℝ) - (j + 4 * l) / 68|))
        * Real.exp (-(1/2) * min
            ((1 / (2 * 10^7) : ℝ)^2 * ((l : ℝ) - 4 * j)^2 / (17 * k))
            ((1 / (2 * 10^7) : ℝ) * |(l : ℝ) - 4 * j| / Real.sqrt 17)) := by
  set c : ℝ := 1 / (2 * 10^7) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hkR : (0 : ℝ) < k := by
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set a : ℝ := (j : ℝ) - 4 * k with hadef
  set b : ℝ := (l : ℝ) - 16 * k with hbdef
  set t : ℝ := (k : ℝ) - ((j : ℝ) + 4 * l) / 68 with htdef
  set P : ℝ := 272 * t ^ 2 with hPdef
  set Q : ℝ := ((l : ℝ) - 4 * j) ^ 2 / 17 with hQdef
  set D2 : ℝ := a ^ 2 + b ^ 2 with hD2def
  have hP : 0 ≤ P := by rw [hPdef]; positivity
  have hQ : 0 ≤ Q := by rw [hQdef]; positivity
  have hD2 : 0 ≤ D2 := by rw [hD2def]; positivity
  have hPQ : D2 = P + Q := by
    rw [hD2def, hPdef, hQdef, hadef, hbdef, htdef]; ring
  have hLHS : chernoffEnv2 (k : ℝ) (c * a) (c * b)
      = Real.exp (-min (c ^ 2 * D2 / k) (c * Real.sqrt D2)) := by
    unfold chernoffEnv2
    have h1 : (c * a) ^ 2 + (c * b) ^ 2 = c ^ 2 * D2 := by rw [hD2def]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hM1 : min (272 * c ^ 2 * t ^ 2 / k) (c * Real.sqrt 272 * |t|)
      = min (c ^ 2 * P / k) (c * Real.sqrt P) := by
    have e1 : 272 * c ^ 2 * t ^ 2 / (k : ℝ) = c ^ 2 * P / k := by rw [hPdef]; ring
    have e2 : c * Real.sqrt 272 * |t| = c * Real.sqrt P := by
      rw [hPdef, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 272), Real.sqrt_sq_eq_abs]; ring
    rw [e1, e2]
  have hM2 : min (c ^ 2 * ((l : ℝ) - 4 * j) ^ 2 / (17 * k))
        (c * |(l : ℝ) - 4 * j| / Real.sqrt 17)
      = min (c ^ 2 * Q / k) (c * Real.sqrt Q) := by
    have e1 : c ^ 2 * ((l : ℝ) - 4 * j) ^ 2 / (17 * (k : ℝ)) = c ^ 2 * Q / k := by
      rw [hQdef]; ring
    have e2 : c * |(l : ℝ) - 4 * j| / Real.sqrt 17 = c * Real.sqrt Q := by
      rw [hQdef, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]; ring
    rw [e1, e2]
  have hsqrtPQ : Real.sqrt P + Real.sqrt Q ≤ 2 * Real.sqrt D2 := by
    have hAMGM : Real.sqrt (P * Q) ≤ (P + Q) / 2 := by
      rw [Real.sqrt_le_left (by linarith [hP, hQ] : (0 : ℝ) ≤ (P + Q) / 2)]
      nlinarith [sq_nonneg (P - Q)]
    have hsq : (Real.sqrt P + Real.sqrt Q) ^ 2 ≤ (2 * Real.sqrt D2) ^ 2 := by
      have e : (Real.sqrt P + Real.sqrt Q) ^ 2 = P + Q + 2 * Real.sqrt (P * Q) := by
        have hmul : Real.sqrt P * Real.sqrt Q = Real.sqrt (P * Q) :=
          (Real.sqrt_mul hP Q).symm
        rw [add_sq, Real.sq_sqrt hP, Real.sq_sqrt hQ]
        linarith [hmul]
      rw [e, hPQ]
      have e2 : (2 * Real.sqrt (P + Q)) ^ 2 = 4 * (P + Q) := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg hP hQ)]; norm_num
      rw [e2]; linarith [hAMGM, add_nonneg hP hQ]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt P + Real.sqrt Q),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt D2)] at h
  have key : (1 / 2) * (min (c ^ 2 * P / k) (c * Real.sqrt P)
        + min (c ^ 2 * Q / k) (c * Real.sqrt Q))
      ≤ min (c ^ 2 * D2 / k) (c * Real.sqrt D2) := by
    apply le_min
    · have h1 := min_le_left (c ^ 2 * P / (k : ℝ)) (c * Real.sqrt P)
      have h2 := min_le_left (c ^ 2 * Q / (k : ℝ)) (c * Real.sqrt Q)
      have hnn : (0 : ℝ) ≤ c ^ 2 * D2 / k :=
        div_nonneg (mul_nonneg (sq_nonneg c) hD2) hkR.le
      have heq : c ^ 2 * P / (k : ℝ) + c ^ 2 * Q / k = c ^ 2 * D2 / k := by
        rw [hPQ]; ring
      linarith
    · have h1 := min_le_right (c ^ 2 * P / (k : ℝ)) (c * Real.sqrt P)
      have h2 := min_le_right (c ^ 2 * Q / (k : ℝ)) (c * Real.sqrt Q)
      have h3 : c * Real.sqrt P + c * Real.sqrt Q ≤ 2 * (c * Real.sqrt D2) := by
        calc c * Real.sqrt P + c * Real.sqrt Q = c * (Real.sqrt P + Real.sqrt Q) := by ring
          _ ≤ c * (2 * Real.sqrt D2) := mul_le_mul_of_nonneg_left hsqrtPQ hc.le
          _ = 2 * (c * Real.sqrt D2) := by ring
      linarith
  calc chernoffEnv2 (k : ℝ) (c * a) (c * b)
      = Real.exp (-min (c ^ 2 * D2 / k) (c * Real.sqrt D2)) := hLHS
    _ ≤ Real.exp (-(1 / 2) * (min (c ^ 2 * P / k) (c * Real.sqrt P)
          + min (c ^ 2 * Q / k) (c * Real.sqrt Q))) := by
        apply Real.exp_le_exp.mpr; linarith [key]
    _ = Real.exp (-(1 / 2) * min (272 * c ^ 2 * t ^ 2 / k) (c * Real.sqrt 272 * |t|))
          * Real.exp (-(1 / 2) * min (c ^ 2 * ((l : ℝ) - 4 * j) ^ 2 / (17 * k))
              (c * |(l : ℝ) - 4 * j| / Real.sqrt 17)) := by
        rw [← hM1, ← hM2, ← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 400000 in
theorem holdChernoff_explicit : ∀ k : ℕ, 1 ≤ k → ∀ j l : ℕ,
    (∑' vs : List (ℕ × ℕ),
      if vs.length = k ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0)
      ≤ 10^11 * chernoffEnv2 k ((1/10^7 : ℝ) * ((j : ℝ) - 4 * k)) ((1/10^7 : ℝ) * ((l : ℝ) - 16 * k))
        / (k + 1) := by
  intro k hk j l
  set d1 : ℝ := (j : ℝ) - 4 * (k : ℝ) with hd1
  set d2 : ℝ := (l : ℝ) - 16 * (k : ℝ) with hd2
  set m : ℕ := j - k with hmdef
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hEnv : chernoffEnv2 (k:ℝ) ((1/10^7 : ℝ) * d1) ((1/10^7 : ℝ) * d2)
      = Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
          ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
    have h1 : ((1/10^7 : ℝ) * d1)^2 + ((1/10^7 : ℝ) * d2)^2
        = (1/10^7)^2 * (d1^2 + d2^2) := by ring
    have h2 : Real.sqrt (((1/10^7 : ℝ) * d1)^2 + ((1/10^7 : ℝ) * d2)^2)
        = (1/10^7) * Real.sqrt (d1^2 + d2^2) := by
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10^7)]
    unfold chernoffEnv2
    rw [h1, Real.sqrt_mul (sq_nonneg (1/10^7 : ℝ)),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10^7)]
  rw [hEnv]
  rw [holdChernoff_factor]
  by_cases hvalid : k ≤ j ∧ 3 * k ≤ l
  · rw [if_pos hvalid, ← hmdef]
    have hmR : (m:ℝ) = (j:ℝ) - (k:ℝ) := by rw [hmdef]; exact Nat.cast_sub hvalid.1
    have hlR : ((l - 3*k : ℕ) : ℝ) = (l:ℝ) - 3*(k:ℝ) := by
      exact_mod_cast Nat.cast_sub hvalid.2
    have heq2 : (l:ℝ) - 3*(k:ℝ) - (13/3)*((j:ℝ) - (k:ℝ)) = d2 - (13/3)*d1 := by
      rw [hd1, hd2]; ring
    have hBgE : chernoffEnv (k:ℝ) ((1/400 : ℝ) * d1)
        = Real.exp (-min (d1^2 / (160000 * (k:ℝ))) (|d1| / 400)) := by
      have h1 : ((1/400 : ℝ) * d1)^2 / (k:ℝ) = d1^2 / (160000 * (k:ℝ)) := by ring
      have h2 : |(1/400 : ℝ) * d1| = |d1| / 400 := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/400 by norm_num)]; ring
      unfold chernoffEnv
      rw [h1, h2]
    have hBmE : chernoffEnv (m:ℝ) ((1/32 : ℝ) * (d2 - (13/3)*d1))
        = Real.exp (-min ((d2 - (13/3)*d1)^2 / (1024 * (m:ℝ)))
            (|d2 - (13/3)*d1| / 32)) := by
      have h1 : ((1/32 : ℝ) * (d2 - (13/3)*d1))^2 / (m:ℝ)
          = (d2 - (13/3)*d1)^2 / (1024 * (m:ℝ)) := by ring
      have h2 : |(1/32 : ℝ) * (d2 - (13/3)*d1)| = |d2 - (13/3)*d1| / 32 := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/32 by norm_num)]; ring
      unfold chernoffEnv
      rw [h1, h2]
    have hG := negBinom_local k hk j
    rw [← hd1] at hG
    rw [hBgE] at hG
    by_cases hm0 : m = 0
    · have hjk : j = k := by rw [hmdef] at hm0; omega
      by_cases hl3 : l = 3 * k
      · -- `m = 0`, `l = 3k`: the geomQ bound plus sqrt compensation.
        have hjkR : (j:ℝ) = (k:ℝ) := by exact_mod_cast hjk
        have hl3R : (l:ℝ) = 3*(k:ℝ) := by exact_mod_cast hl3
        have hd1v : d1 = -3*(k:ℝ) := by rw [hd1, hjkR]; ring
        have hd2v : d2 = -13*(k:ℝ) := by rw [hd2, hl3R]; ring
        have hMle : fiberT muB m (l - 3*k) ≤ 1 := by
          rw [hm0]
          exact fiberT_le_one muB muB_nonneg summable_muB tsum_muB 0 (l - 3*k)
        have hBg0 : (9:ℝ)*(k:ℝ)/160000
            ≤ min (d1^2/(160000*(k:ℝ))) (|d1|/400) := by
          apply le_min
          · rw [hd1v, div_le_div_iff₀ (by norm_num : (0:ℝ) < 160000)
              (by positivity : (0:ℝ) < 160000 * (k:ℝ))]
            have h1 : ((-3:ℝ)*(k:ℝ))^2 = 9*(k:ℝ)^2 := by ring
            rw [h1]
            nlinarith [sq_nonneg (k:ℝ)]
          · rw [hd1v]
            have habs : |(-3:ℝ)*(k:ℝ)| = 3*(k:ℝ) := by
              rw [abs_mul, show |(-3:ℝ)| = 3 by norm_num, abs_of_nonneg hkR.le]
            rw [habs, div_le_div_iff₀ (by norm_num : (0:ℝ) < 160000) (by norm_num : (0:ℝ) < 400)]
            nlinarith [hkR.le]
        have hS0 : fiberT geomQ k j * fiberT muB m (l - 3*k)
            ≤ 2500 * Real.exp (-(9 * (k:ℝ) / 160000)) / Real.sqrt ((k:ℝ)+1) := by
          have hexp : Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
              ≤ Real.exp (-(9 * (k:ℝ) / 160000)) :=
            Real.exp_le_exp.mpr (neg_le_neg hBg0)
          calc fiberT geomQ k j * fiberT muB m (l - 3*k)
              ≤ (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
                  / Real.sqrt ((k:ℝ)+1)) * 1 :=
                mul_le_mul hG hMle (fiberT_nonneg muB muB_nonneg m (l - 3*k)) (by positivity)
            _ = 2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
                / Real.sqrt ((k:ℝ)+1) := mul_one _
            _ ≤ 2500 * Real.exp (-(9 * (k:ℝ) / 160000)) / Real.sqrt ((k:ℝ)+1) := by
                have hsp : (0:ℝ) < Real.sqrt ((k:ℝ)+1) :=
                  Real.sqrt_pos.mpr (by linarith [hkR])
                rw [div_le_div_iff₀ hsp hsp]
                nlinarith [mul_nonneg
                  (sub_nonneg.mpr
                    (mul_le_mul_of_nonneg_left hexp (by norm_num : (0:ℝ) ≤ 2500)))
                  (Real.sqrt_nonneg ((k:ℝ)+1))]
        have hmin0 : min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
            ((1/10^7) * Real.sqrt (d1^2 + d2^2)) ≤ (178/10^14)*(k:ℝ) := by
          apply le_trans (min_le_left _ _)
          have hR2 : d1^2 + d2^2 = 178*(k:ℝ)^2 := by rw [hd1v, hd2v]; ring
          rw [hR2, div_le_iff₀ hkR]
          exact le_of_eq (by ring)
        have hAB0 : (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
            * (1000 * Real.exp ((k:ℝ)/2000000))
            ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
          have hexp3 : Real.exp (-(9 * (k:ℝ) / 160000) + (k:ℝ)/2000000)
              ≤ Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
            Real.exp_le_exp.mpr (by linarith [hmin0, hkR])
          have heq : (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
              * (1000 * Real.exp ((k:ℝ)/2000000))
              = 2500 * 1000 * Real.exp (-(9 * (k:ℝ) / 160000) + (k:ℝ)/2000000) := by
            have h1 : (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
                * (1000 * Real.exp ((k:ℝ)/2000000))
                = (2500*1000) * (Real.exp (-(9 * (k:ℝ) / 160000))
                    * Real.exp ((k:ℝ)/2000000)) := by ring
            rw [h1, ← Real.exp_add]
          rw [heq]
          calc 2500 * 1000 * Real.exp (-(9 * (k:ℝ) / 160000) + (k:ℝ)/2000000)
              ≤ 2500 * 1000 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_left hexp3 (by norm_num)
            _ ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
        have hfin := div_sqrt_comp k m hk (2500 * Real.exp (-(9 * (k:ℝ) / 160000)))
          (10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
            ((1/10^7) * Real.sqrt (d1^2 + d2^2)))) (by positivity) hAB0
        rw [hm0] at hfin
        simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one] at hfin
        exact le_trans hS0 hfin
      · -- `m = 0`, `l ≠ 3k`: the μB fiber vanishes.
        have hM0 : fiberT muB m (l - 3*k) = 0 := by
          rw [hm0, fiberT_zero]
          simp [show l - 3*k ≠ 0 by omega]
        rw [hM0, mul_zero]
        positivity
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hM := muB_local m hm1 (l - 3*k)
      have harg : (1/32 : ℝ) * (↑(l - 3*k) - (13/3) * (m:ℝ))
          = (1/32) * (d2 - (13/3)*d1) := by
        rw [hlR, hmR, heq2]
      rw [harg, hBmE] at hM
      have hprod : fiberT geomQ k j * fiberT muB m (l - 3*k)
          ≤ (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
              / Real.sqrt ((k:ℝ)+1))
            * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                (|d2-(13/3)*d1|/32)) / Real.sqrt ((m:ℝ)+1)) :=
        mul_le_mul hG hM (fiberT_nonneg muB muB_nonneg m (l - 3*k)) (by positivity)
      have hcomb2 : (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
            / Real.sqrt ((k:ℝ)+1))
          * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
              (|d2-(13/3)*d1|/32)) / Real.sqrt ((m:ℝ)+1))
          = 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
            / (Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1)) := by
        have hexp : Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
            * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
            = Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400)))
            * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                (|d2-(13/3)*d1|/32)))
            = 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))) := by
          rw [show (2500 * Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400)))
              * (15000 * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                  (|d2-(13/3)*d1|/32)))
              = (2500*15000) * (Real.exp (-min (d1^2/(160000*(k:ℝ))) (|d1|/400))
                  * Real.exp (-min ((d2-(13/3)*d1)^2/(1024*(m:ℝ)))
                      (|d2-(13/3)*d1|/32))) by ring, hexp]
          norm_num
        rw [div_mul_div_comm, h1]
      rw [hcomb2] at hprod
      have hmR' : (m:ℝ) ≤ Real.sqrt (d1^2 + d2^2) + 3*(k:ℝ) := by
        rw [hmR]
        have h1 : (j:ℝ) - (k:ℝ) ≤ |d1| + 3*(k:ℝ) := by
          have hd : (j:ℝ) - (k:ℝ) = d1 + 3*(k:ℝ) := by rw [hd1]; ring
          rw [hd]; linarith [le_abs_self d1]
        have h2 : |d1| ≤ Real.sqrt (d1^2 + d2^2) := by
          have h : d1^2 ≤ d1^2 + d2^2 := by nlinarith [sq_nonneg d2]
          calc |d1| = Real.sqrt (d1^2) := (Real.sqrt_sq_eq_abs d1).symm
            _ ≤ Real.sqrt (d1^2 + d2^2) := Real.sqrt_le_sqrt h
        linarith [h1, h2]
      by_cases hmk : k ≤ m
      · -- `m ≥ k`: prefactor `≤ 1/(k+1)` directly, `exp_bound` for the exponent.
        have hexp := exp_bound k hk m hm1 hmk d1 d2 hmR'
        have hexp2 : Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
            + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
            ≤ Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp)
        have hsqrt : (k:ℝ) + 1 ≤ Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1) := by
          have h1 : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt ((m:ℝ)+1) := by
            apply Real.sqrt_le_sqrt
            have hkm : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmk
            linarith
          calc (k:ℝ) + 1 = Real.sqrt ((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1) :=
                (Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ (k:ℝ)+1)).symm
            _ ≤ Real.sqrt ((k:ℝ)+1) * Real.sqrt ((m:ℝ)+1) :=
                mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        have hab : 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
            + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
            ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
          calc 37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
              ≤ 37500000 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_left hexp2 (by norm_num)
            _ ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
        exact le_trans hprod (by gcongr)
      · -- `m < k`: `exp_bound_small_m` plus sqrt compensation.
        have hmk' : m < k := Nat.lt_of_not_ge hmk
        have hj2 : (j:ℝ) < 2*(k:ℝ) := by
          have hj2n : j < 2*k := by rw [hmdef] at hmk'; omega
          exact_mod_cast hj2n
        have hd1neg : d1 < 0 := by
          rw [hd1]
          have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
          linarith [hj2, hk0]
        have hd1le : |d1| ≤ 3*(k:ℝ) := by
          rw [abs_of_neg hd1neg]
          have hjkR : (k:ℝ) ≤ (j:ℝ) := by exact_mod_cast hvalid.1
          rw [hd1]; linarith [hjkR]
        have hd1gt : (2:ℝ)*(k:ℝ) < |d1| := by
          rw [abs_of_neg hd1neg, hd1]
          linarith [hj2]
        have hBg' : (k:ℝ)/40000
            ≤ min (d1^2/(160000*(k:ℝ))) (|d1|/400) := by
          apply le_min
          · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 40000)
              (by positivity : (0:ℝ) < 160000 * (k:ℝ))]
            have h1 : (4:ℝ)*(k:ℝ)^2 ≤ d1^2 := by
              have h2 : (2*(k:ℝ))^2 ≤ |d1|^2 :=
                pow_le_pow_left₀ (by linarith [hkR]) hd1gt.le 2
              rw [sq_abs] at h2
              have h3 : (2*(k:ℝ))^2 = 4*(k:ℝ)^2 := by ring
              rw [h3] at h2
              exact h2
            have h4 : (k:ℝ)*(160000*(k:ℝ)) = ((4:ℝ)*(k:ℝ)^2)*40000 := by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 40000)
          · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 40000)
              (by norm_num : (0:ℝ) < 400)]
            have h6 : (k:ℝ)/100 ≤ |d1| := by linarith [hd1gt, hkR.le]
            have h7 : (k:ℝ)*400 = ((k:ℝ)/100)*40000 := by ring
            rw [h7]
            exact mul_le_mul_of_nonneg_right h6 (by norm_num : (0:ℝ) ≤ 40000)
        have hexp := exp_bound_small_m k hk m hm1 hmk' d1 d2 hmR' hd1le hBg'
        have hAB : (37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
            + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))))
            * (1000 * Real.exp ((k:ℝ)/2000000))
            ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                ((1/10^7) * Real.sqrt (d1^2 + d2^2))) := by
          have hexp3 : Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
              + (k:ℝ)/2000000)
              ≤ Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
            Real.exp_le_exp.mpr (by linarith [hexp])
          have heq : (37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))))
              * (1000 * Real.exp ((k:ℝ)/2000000))
              = 37500000 * 1000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                  + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
                  + (k:ℝ)/2000000) := by
            have h1 : (37500000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))))
                * (1000 * Real.exp ((k:ℝ)/2000000))
                = (37500000*1000) * (Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
                    + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32)))
                    * Real.exp ((k:ℝ)/2000000)) := by ring
            rw [h1, ← Real.exp_add]
          rw [heq]
          calc 37500000 * 1000 * Real.exp (-(min (d1^2/(160000*(k:ℝ))) (|d1|/400)
              + min ((d2-(13/3)*d1)^2/(1024*(m:ℝ))) (|d2-(13/3)*d1|/32))
              + (k:ℝ)/2000000)
              ≤ 37500000 * 1000 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_left hexp3 (by norm_num)
            _ ≤ 10^11 * Real.exp (-min (((1/10^7)^2 * (d1^2 + d2^2)) / (k:ℝ))
                  ((1/10^7) * Real.sqrt (d1^2 + d2^2))) :=
                mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
        exact le_trans hprod (div_sqrt_comp k m hk _ _ (by positivity) hAB)
  · rw [if_neg hvalid]
    positivity

lemma fpTerm_bound_explicit : ∀ s m j l : ℕ, 1 ≤ m → s < l →
    fpTerm s (m + 1) j l ≤
      (3 * 10^5 * 10^11) * chernoffEnv2 ((m:ℝ) + 1) (((1/10^7 : ℝ)/2) * ((j:ℝ) - 4*((m:ℝ)+1))) (((1/10^7 : ℝ)/2) * ((l:ℝ) - 16*((m:ℝ)+1)))
        * Real.exp (-(((l:ℝ) - s))/2000) / ((m:ℝ) + 1) := by
  have hC₀ : (0:ℝ) < 10^11 := by norm_num
  have hc₀ : (0:ℝ) < 1/10^7 := by positivity
  have hb := holdChernoff_explicit
  intro s m j l hm hsl
  have hA : fpTerm s (m + 1) j l
      ≤ 10^11 * chernoffEnv2 ((m:ℝ) + 1) ((1/10^7) * ((j:ℝ) - 4*((m:ℝ)+1))) ((1/10^7) * ((l:ℝ) - 16*((m:ℝ)+1))) / ((m:ℝ) + 1) := by
    have h := hb (m + 1) (by omega : 1 ≤ m + 1) j l
    push_cast at h
    calc fpTerm s (m + 1) j l
        ≤ ∑' vs : List (ℕ × ℕ), if vs.length = m + 1 ∧ vs.sum = (j, l) then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0 :=
          fpTerm_le_unconstrained s (m + 1) j l
      _ ≤ 10^11 * chernoffEnv2 ((m:ℝ) + 1) ((1/10^7) * ((j:ℝ) - 4*((m:ℝ)+1))) ((1/10^7) * ((l:ℝ) - 16*((m:ℝ)+1))) / (((m:ℝ) + 1) + 1) := h
      _ ≤ 10^11 * chernoffEnv2 ((m:ℝ) + 1) ((1/10^7) * ((j:ℝ) - 4*((m:ℝ)+1))) ((1/10^7) * ((l:ℝ) - 16*((m:ℝ)+1))) / ((m:ℝ) + 1) := by
          apply div_le_div_of_nonneg_left (mul_nonneg hC₀.le (Real.exp_nonneg _)) (by positivity) (by linarith)
  have hB : fpTerm s (m + 1) j l
      ≤ (10^11 / ((m:ℝ) + 1)) * (10^9 * Real.exp (-(((l:ℝ) - s) - 3)/1000)) :=
    fpTerm_tail_bound hC₀ hc₀ hb s m j l hm hsl
  set E : ℝ := chernoffEnv2 ((m:ℝ) + 1) ((1/10^7) * ((j:ℝ) - 4*((m:ℝ)+1))) ((1/10^7) * ((l:ℝ) - 16*((m:ℝ)+1))) with hEdef
  set T : ℝ := 10^9 * Real.exp (-(((l:ℝ) - s) - 3)/1000) with hTdef
  set E' : ℝ := chernoffEnv2 ((m:ℝ) + 1) (((1/10^7)/2) * ((j:ℝ) - 4*((m:ℝ)+1))) (((1/10^7)/2) * ((l:ℝ) - 16*((m:ℝ)+1))) with hE'def
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hE'0 : 0 ≤ E' := Real.exp_nonneg _
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  have hA' : fpTerm s (m + 1) j l ≤ 10^11 * E / ((m:ℝ) + 1) := hA
  have hB' : fpTerm s (m + 1) j l ≤ (10^11 / ((m:ℝ) + 1)) * T := hB
  have hA'0 : 0 ≤ 10^11 * E / ((m:ℝ) + 1) :=
    div_nonneg (mul_nonneg hC₀.le hE0) (by positivity)
  have hB'0 : 0 ≤ (10^11 / ((m:ℝ) + 1)) * T :=
    mul_nonneg (div_nonneg hC₀.le (by positivity)) hT0
  have hmin : fpTerm s (m + 1) j l ≤ Real.sqrt ((10^11 * E / ((m:ℝ) + 1)) * ((10^11 / ((m:ℝ) + 1)) * T)) := by
    have h1 : fpTerm s (m + 1) j l ≤ min (10^11 * E / ((m:ℝ) + 1)) ((10^11 / ((m:ℝ) + 1)) * T) :=
      le_min hA' hB'
    have h2 : min (10^11 * E / ((m:ℝ) + 1)) ((10^11 / ((m:ℝ) + 1)) * T)
        ≤ Real.sqrt ((10^11 * E / ((m:ℝ) + 1)) * ((10^11 / ((m:ℝ) + 1)) * T)) := by
      rw [Real.le_sqrt (le_min hA'0 hB'0) (mul_nonneg hA'0 hB'0), pow_two]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hA'0 hB'0) hA'0
    exact h1.trans h2
  have hAB : (10^11 * E / ((m:ℝ) + 1)) * ((10^11 / ((m:ℝ) + 1)) * T)
      = (10^11 * Real.sqrt E * Real.sqrt T / ((m:ℝ) + 1))^2 := by
    have hm1 : ((m:ℝ) + 1) ≠ 0 := by positivity
    have h1 : (10^11 * Real.sqrt E * Real.sqrt T / ((m:ℝ) + 1))^2
        = (10^11)^2 * E * T / ((m:ℝ) + 1)^2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE0, Real.sq_sqrt hT0]
    have h2 : (10^11 * E / ((m:ℝ) + 1)) * ((10^11 / ((m:ℝ) + 1)) * T)
        = (10^11)^2 * E * T / ((m:ℝ) + 1)^2 := by
      field_simp
    rw [h1, h2]
  have hsqrt : Real.sqrt ((10^11 * E / ((m:ℝ) + 1)) * ((10^11 / ((m:ℝ) + 1)) * T))
      = 10^11 * Real.sqrt E * Real.sqrt T / ((m:ℝ) + 1) := by
    rw [hAB, Real.sqrt_sq (by positivity)]
  have hE'le : Real.sqrt E ≤ E' := sqrt_chernoffEnv2_le (by positivity) hc₀.le
  have hTle : Real.sqrt T ≤ 10^5 * 3 * Real.exp (-(((l:ℝ) - s))/2000) := by
    have hT1 : Real.sqrt T = Real.sqrt (10^9 : ℝ) * Real.exp (-(((l:ℝ) - s) - 3)/2000) := by
      rw [hTdef, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 10^9), sqrt_exp_aux]
      congr 1
      ring
    have h10 : Real.sqrt (10^9 : ℝ) ≤ 10^5 := by
      have h := Real.sqrt_le_sqrt (show (10^9 : ℝ) ≤ (10^5)^2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10^5)] at h
    have hexp3 : Real.exp (3/2000 : ℝ) ≤ 3 := by
      have h1 : Real.exp (3/2000 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      linarith
    have hexp : Real.exp (-(((l:ℝ) - s) - 3)/2000) = Real.exp (-(((l:ℝ) - s))/2000) * Real.exp (3/2000 : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hT1, hexp]
    calc Real.sqrt (10^9 : ℝ) * (Real.exp (-(((l:ℝ) - s))/2000) * Real.exp (3/2000 : ℝ))
        ≤ 10^5 * (Real.exp (-(((l:ℝ) - s))/2000) * 3) := by
          apply mul_le_mul h10 _ (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left hexp3 (Real.exp_nonneg _)
      _ = 10^5 * 3 * Real.exp (-(((l:ℝ) - s))/2000) := by ring
  calc fpTerm s (m + 1) j l
      ≤ Real.sqrt ((10^11 * E / ((m:ℝ) + 1)) * ((10^11 / ((m:ℝ) + 1)) * T)) := hmin
    _ = 10^11 * Real.sqrt E * Real.sqrt T / ((m:ℝ) + 1) := hsqrt
    _ ≤ (3 * 10^5 * 10^11) * E' * Real.exp (-(((l:ℝ) - s))/2000) / ((m:ℝ) + 1) := by
        have hprod : 10^11 * Real.sqrt E * Real.sqrt T
            ≤ (3 * 10^5 * 10^11) * E' * Real.exp (-(((l:ℝ) - s))/2000) := by
          calc 10^11 * Real.sqrt E * Real.sqrt T
              ≤ 10^11 * E' * (10^5 * 3 * Real.exp (-(((l:ℝ) - s))/2000)) := by
                apply mul_le_mul _ hTle (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left hE'le hC₀.le
            _ = (3 * 10^5 * 10^11) * E' * Real.exp (-(((l:ℝ) - s))/2000) := by ring
        gcongr

set_option maxHeartbeats 800000 in
lemma gauss_sum_bound_uniform (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ a : ℝ, 1 ≤ n → (n : ℝ) / 8 ≤ a → a ≤ (n : ℝ) / 2 →
      ∑' m : ℕ, gaussTerm n a c m ≤ C / Real.sqrt n := by
  refine ⟨(262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c)) +
    16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)), by positivity, ?_⟩
  intro n a hn ha1 ha2
  set T : ℝ := Real.sqrt n with hTdef
  set d : ℝ := c / T with hddef
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn0' : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hT : (1 : ℝ) ≤ T := by
    rw [hTdef, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hnR
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have hT0' : T ≠ 0 := ne_of_gt hT0
  have hT2 : T ^ 2 = n := Real.sq_sqrt (by linarith)
  have hTT : T * T = n := by rw [← pow_two]; exact hT2
  have hd : (0 : ℝ) < d := div_pos hc hT0
  have hdT : d * T = c := by
    rw [hddef]
    exact div_mul_cancel₀ _ hT0'
  have hTn : T / n = 1 / T := by
    rw [← hT2, pow_two, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hT0', one_mul, one_div]
  have hdT' : c * T / n = d := by
    rw [hddef, mul_div_assoc, hTn, mul_one_div]
  have hdle : d ≤ c := by
    rw [hddef]
    exact div_le_self hc.le hT
  have hTnle : T ≤ n := by
    have h := mul_nonneg hT0.le (show (0 : ℝ) ≤ T - 1 by linarith)
    nlinarith [h, hT2]
  have h1n : (1 : ℝ) / n ≤ 1 / T := one_div_le_one_div_of_le hT0 hTnle
  have hf_nonneg : ∀ m, 0 ≤ gaussTerm n a c m := by
    intro m
    exact div_nonneg (Real.exp_pos _).le (by positivity)
  have hf_summable : Summable (gaussTerm n a c) := by
    set K : ℕ := ⌈a⌉₊ + 1 with hKdef
    have hK1 : a ≤ (K : ℝ) := by
      have h := Nat.le_ceil a
      rw [hKdef]
      push_cast
      linarith
    have hK2 : a + 1 ≤ (K : ℝ) := by
      have h := Nat.le_ceil a
      rw [hKdef]
      push_cast
      linarith
    have hgeo : Summable (fun m : ℕ => Real.exp (-c / n) ^ m) := by
      apply summable_geometric_of_lt_one
      · exact (Real.exp_pos _).le
      · have h := Real.exp_strictMono (show (-c / n) < (0 : ℝ) by
          rw [div_neg_iff]
          right
          exact ⟨by linarith, hn0⟩)
        simpa using h
    have htail : Summable (fun m => gaussTerm n a c (m + K)) := by
      refine Summable.of_nonneg_of_le (fun m => hf_nonneg _) (fun m => ?_) hgeo
      have hcast : ((m + K : ℕ) : ℝ) = (m : ℝ) + (K : ℝ) := by push_cast; ring
      have hx1 : (1 : ℝ) ≤ ((m + K : ℕ) : ℝ) - a := by rw [hcast]; linarith [hK2]
      have hxm : (m : ℝ) ≤ ((m + K : ℕ) : ℝ) - a := by rw [hcast]; linarith [hK1]
      have hx2 : (m : ℝ) ≤ (((m + K : ℕ) : ℝ) - a) ^ 2 := by
        have h1 : ((m + K : ℕ) : ℝ) - a ≤ (((m + K : ℕ) : ℝ) - a) ^ 2 := by
          have hnn2 : (0 : ℝ) ≤ (((m + K : ℕ) : ℝ) - a) * ((((m + K : ℕ) : ℝ) - a) - 1) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [hnn2]
        linarith [h1, hxm]
      have hexp : Real.exp (-c * ((((m + K : ℕ) : ℝ) - a) ^ 2 / n)) ≤
          Real.exp (-c * (m : ℝ) / n) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonpos_left (div_le_div_of_le hn0 hx2) (by linarith : (-c : ℝ) ≤ 0)
      have hexp2 : Real.exp (-c * (m : ℝ) / n) = Real.exp (-c / n) ^ m := by
        have heq : -c * (m : ℝ) / n = (m : ℝ) * (-c / n) := by field_simp
        rw [heq, Real.exp_nat_mul]
      calc gaussTerm n a c (m + K)
          = Real.exp (-c * ((((m + K : ℕ) : ℝ) - a) ^ 2 / n)) / (((m + K : ℕ) : ℝ) + 1) := rfl
        _ ≤ Real.exp (-c * ((((m + K : ℕ) : ℝ) - a) ^ 2 / n)) := by
            apply div_le_self (Real.exp_pos _).le
            have hpos : (0 : ℝ) ≤ ((m + K : ℕ) : ℝ) := by positivity
            linarith
        _ ≤ Real.exp (-c / n) ^ m := by rw [← hexp2]; exact hexp
    exact (summable_nat_add_iff K).mp htail
  set k0 : ℕ := ⌈a / 2⌉₊ with hk0def
  set k1 : ℕ := ⌈a - T⌉₊ with hk1def
  set k2 : ℕ := ⌈a + T⌉₊ + 1 with hk2def
  have hk0n : k0 ≤ n := by
    rw [hk0def]
    apply le_trans (Nat.ceil_le_ceil (show a / 2 ≤ (n : ℝ) / 2 by linarith [ha2]))
    apply le_trans (Nat.ceil_le_ceil (show (n : ℝ) / 2 ≤ (n : ℝ) by linarith [hn0]))
    exact Nat.ceil_le.mpr le_rfl
  have hk1n : k1 ≤ n := by
    rw [hk1def]
    apply le_trans (Nat.ceil_le_ceil (show a - T ≤ (n : ℝ) / 2 by linarith [ha2, hT0.le]))
    apply le_trans (Nat.ceil_le_ceil (show (n : ℝ) / 2 ≤ (n : ℝ) by linarith [hn0]))
    exact Nat.ceil_le.mpr le_rfl
  have hk12 : k1 ≤ k2 := by
    rw [hk1def, hk2def]
    have h1 : ⌈a - T⌉₊ ≤ ⌈a + T⌉₊ := Nat.ceil_le_ceil (by linarith [hT0.le])
    exact le_trans h1 (Nat.le_succ _)
  have hk02 : k0 ≤ k2 := by
    rw [hk0def, hk2def]
    exact le_trans (Nat.ceil_le_ceil (show a / 2 ≤ a + T by linarith [hT0.le])) (Nat.le_succ _)
  have hA : ∑ m ∈ Finset.range k0, gaussTerm n a c m ≤ 262144 / c ^ 2 / T := by
    have hterm : ∀ m ∈ Finset.range k0,
        gaussTerm n a c m ≤ 262144 / (c ^ 2 * n ^ 2) := by
      intro m hm
      have hm' : m < ⌈a / 2⌉₊ := Finset.mem_range.mp hm
      have hmlt : (m : ℝ) < a / 2 := (Nat.lt_ceil).mp hm'
      have h1 : (n : ℝ) / 256 < (((m : ℝ) - a) ^ 2) / n := by
        have h3 : (n : ℝ) / 16 < a - (m : ℝ) := by linarith [ha1, hmlt]
        have h2 : ((n : ℝ) / 16) ^ 2 < (((m : ℝ) - a) ^ 2) := by
          have h5 : (((m : ℝ) - a)) ^ 2 = (a - (m : ℝ)) ^ 2 := by ring
          rw [h5]
          nlinarith [mul_pos (show (0 : ℝ) < a - (m : ℝ) - (n : ℝ) / 16 by linarith)
            (show (0 : ℝ) < a - (m : ℝ) + (n : ℝ) / 16 by linarith)]
        have h6 : ((n : ℝ) / 16) ^ 2 / n = (n : ℝ) / 256 := by field_simp; ring
        rw [← h6]
        exact div_lt_div_of_lt hn0 h2
      have hexp : Real.exp (-c * ((((m : ℝ) - a) ^ 2 / n))) ≤ 262144 / (c ^ 2 * n ^ 2) := by
        have hle : Real.exp (-c * ((((m : ℝ) - a) ^ 2 / n))) ≤
            Real.exp (-c * ((n : ℝ) / 256)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonpos_left h1.le (by linarith : (-c : ℝ) ≤ 0)
        have h2 := exp_neg_le_four_div_sq
          (show (0 : ℝ) < c * ((n : ℝ) / 256) by positivity)
        have h3 : -c * ((n : ℝ) / 256) = -(c * ((n : ℝ) / 256)) := by ring
        rw [h3] at hle
        have h4 : (4 : ℝ) / (c * ((n : ℝ) / 256)) ^ 2 = 262144 / (c ^ 2 * n ^ 2) := by
          field_simp
          ring
        exact hle.trans (h2.trans_eq h4)
      calc gaussTerm n a c m
          = Real.exp (-c * ((((m : ℝ) - a) ^ 2 / n))) / (((m : ℝ) + 1)) := rfl
        _ ≤ Real.exp (-c * ((((m : ℝ) - a) ^ 2 / n))) := by
            apply div_le_self (Real.exp_pos _).le
            have hpos : (0 : ℝ) ≤ (m : ℝ) := by positivity
            linarith
        _ ≤ 262144 / (c ^ 2 * n ^ 2) := hexp
    calc ∑ m ∈ Finset.range k0, gaussTerm n a c m
        ≤ (Finset.range k0).card • (262144 / (c ^ 2 * n ^ 2)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (k0 : ℝ) * (262144 / (c ^ 2 * n ^ 2)) := by
          rw [Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (262144 / (c ^ 2 * n ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hk0n
      _ = 262144 / c ^ 2 / n := by field_simp
      _ ≤ 262144 / c ^ 2 / T :=
          div_le_div_of_nonneg_left (by positivity) hT0 hTnle
  have hD : ∑' i, gaussTerm n a c (i + k2) ≤ 8 * (1 + 1 / c) / T := by
    have hterm : ∀ i : ℕ,
        gaussTerm n a c (i + k2) ≤ (8 / n) * Real.exp (-d * i) := by
      intro i
      set j : ℕ := i + k2 with hjdef
      have hcast : (j : ℝ) = (i : ℝ) + (k2 : ℝ) := by rw [hjdef]; push_cast; ring
      have hjge : a + T < (j : ℝ) := by
        have h2 : a + T ≤ (⌈a + T⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : ((⌈a + T⌉₊ : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by
          rw [hjdef, hk2def]
          push_cast
          have hpos : (0 : ℝ) ≤ (i : ℝ) := by positivity
          linarith
        linarith [h2, h3]
      have hexp : Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) ≤ Real.exp (-d * (i : ℝ)) := by
        have h1 : Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) ≤
            Real.exp (-d * ((j : ℝ) - a)) := by
          have h3 := exp_neg_sq_le_exp_neg_mul hc hn0 hT0.le
            (show T ≤ (j : ℝ) - a by linarith [hjge])
          have heq : -c * T * ((j : ℝ) - a) / n = -d * ((j : ℝ) - a) := by
            rw [← hdT']
            field_simp
          have hpar : -c * (((j : ℝ) - a) ^ 2) / n = -c * ((((j : ℝ) - a) ^ 2 / n)) := by ring
          rw [heq] at h3
          rwa [hpar] at h3
        have h2 : Real.exp (-d * ((j : ℝ) - a)) ≤ Real.exp (-d * (i : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hij : (i : ℝ) ≤ (j : ℝ) - a := by
            have h1 : (a : ℝ) ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
            have h2 : (⌈a⌉₊ : ℝ) ≤ (k2 : ℝ) := by
              have h3 : ⌈a⌉₊ ≤ ⌈a + T⌉₊ := Nat.ceil_le_ceil (by linarith [hT0.le])
              have h4 : ⌈a + T⌉₊ ≤ k2 := by rw [hk2def]; exact Nat.le_succ _
              exact_mod_cast le_trans h3 h4
            linarith [h1, h2, hcast]
          nlinarith [hij, hd]
        exact h1.trans h2
      have hden : (1 : ℝ) / ((j : ℝ) + 1) ≤ 8 / n := by
        have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / a := by
          apply one_div_le_one_div_of_le (by linarith [ha1, hn0] : (0 : ℝ) < a)
          linarith [hjge, hT0]
        have h2 : (1 : ℝ) / a ≤ 8 / n := by
          have h3 : (1 : ℝ) / a ≤ 1 / ((n : ℝ) / 8) := by
            apply one_div_le_one_div_of_le (by linarith [ha1, hn0] : (0 : ℝ) < (n : ℝ) / 8) ha1
          have h4 : (1 : ℝ) / ((n : ℝ) / 8) = 8 / n := by field_simp
          rwa [h4] at h3
        exact h1.trans h2
      calc gaussTerm n a c (i + k2)
          = Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) / (((j : ℝ) + 1)) := rfl
        _ = Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) * (1 / ((j : ℝ) + 1)) := by
            rw [div_eq_mul_one_div]
        _ ≤ Real.exp (-d * (i : ℝ)) * (8 / n) := by
            apply mul_le_mul hexp hden (by positivity) (by positivity)
        _ = (8 / n) * Real.exp (-d * (i : ℝ)) := by ring
    have hsumm1 : Summable (fun i => gaussTerm n a c (i + k2)) :=
      (summable_nat_add_iff k2).mpr hf_summable
    have hsumm2 : Summable (fun (i : ℕ) => (8 / n) * Real.exp (-d * i)) := by
      have hs : Summable (fun (i : ℕ) => Real.exp (-d * i)) := by
        have hterm2 : ∀ i : ℕ, Real.exp (-d * i) = Real.exp (-d) ^ i := by
          intro i
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        simp only [hterm2]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le
          (by have h := Real.exp_strictMono (show (-d) < (0 : ℝ) by linarith [hd])
              simpa using h)
      exact hs.mul_left _
    have hDle : ∑' i, gaussTerm n a c (i + k2) ≤ (8 / n) * (1 + 1 / d) := by
      calc ∑' i, gaussTerm n a c (i + k2)
          ≤ ∑' (i : ℕ), (8 / n) * Real.exp (-d * (i : ℝ)) :=
            hsumm1.tsum_le_tsum (fun i => hterm i) hsumm2
        _ = (8 / n) * ∑' (i : ℕ), Real.exp (-d * (i : ℝ)) := tsum_mul_left
        _ ≤ (8 / n) * (1 + 1 / d) := by
            apply mul_le_mul_of_nonneg_left (geom_exp_tsum_le hd) (by positivity)
    have hdinv : (1 : ℝ) / d = T / c := by
      rw [hddef]
      field_simp
    have hTn8 : (8 : ℝ) / n * (T / c) = 8 / (c * T) := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hn0' hc0) (mul_ne_zero hc0 hT0')]
      linear_combination 8 * c * hTT
    exact hDle.trans (by
      calc (8 / n) * (1 + 1 / d) = 8 / n + (8 / n) * (1 / d) := by ring
        _ = 8 / n + 8 / (c * T) := by rw [hdinv, hTn8]
        _ ≤ 8 / T + 8 / (c * T) := by
            have h8n : (8 : ℝ) / n ≤ 8 / T :=
              div_le_div_of_nonneg_left (by norm_num) hT0 hTnle
            linarith [h8n]
        _ = 8 * (1 + 1 / c) / T := by field_simp)
  have hle1 : ∀ m, gaussTerm n a c m ≤ 1 := by
    intro m
    have hexp : Real.exp (-c * ((((m : ℝ) - a) ^ 2 / n))) ≤ 1 := by
      have hle : -c * ((((m : ℝ) - a) ^ 2 / n)) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg (by linarith : (-c : ℝ) ≤ 0)
        positivity
      have h := Real.exp_le_exp.mpr hle
      simpa using h
    calc gaussTerm n a c m
        = Real.exp (-c * ((((m : ℝ) - a) ^ 2 / n))) / (((m : ℝ) + 1)) := rfl
      _ ≤ 1 := by
          rw [div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have hpos : (0 : ℝ) ≤ (m : ℝ) := by positivity
          linarith [hexp, hpos]
  by_cases hn256 : 256 ≤ n
  · have hn256' : (256 : ℝ) ≤ n := by exact_mod_cast hn256
    have hT16 : (16 : ℝ) ≤ T := by
      rw [hTdef, ← Real.sqrt_sq (show (0 : ℝ) ≤ 16 by norm_num)]
      exact Real.sqrt_le_sqrt (by
        norm_num
        exact_mod_cast hn256)
    have hTa2 : T ≤ a / 2 := by
      have h1 : T ≤ (n : ℝ) / 16 := by
        have h2 : (n : ℝ) / 16 = Real.sqrt (((n : ℝ) / 16) ^ 2) :=
          (Real.sqrt_sq (by linarith [hn0])).symm
        rw [hTdef, h2]
        apply Real.sqrt_le_sqrt
        nlinarith [hn256', hn0, mul_nonneg hn0.le (show (0 : ℝ) ≤ (n : ℝ) - 256 by linarith [hn256'])]
      linarith [ha1, h1]
    have hk01 : k0 ≤ k1 := by
      rw [hk0def, hk1def]
      exact Nat.ceil_le_ceil (by linarith [hTa2])
    have hk1le : (k1 : ℝ) ≤ a - T + 1 := by
      have h2 := Nat.ceil_le_floor_add_one (a - T)
      have h3 : (⌊a - T⌋₊ : ℝ) ≤ a - T := Nat.floor_le (by linarith [ha1, hn0, hTa2])
      have h2' : (⌈a - T⌉₊ : ℝ) ≤ (⌊a - T⌋₊ : ℝ) + 1 := by exact_mod_cast h2
      rw [hk1def]
      linarith [h2', h3]
    have hBsum : ∑ m ∈ Finset.range (k1 - k0), Real.exp (-d) ^ (k1 - 1 - (m + k0)) ≤
        1 + 1 / d := by
      have h1 : ∑ m ∈ Finset.range (k1 - k0), Real.exp (-d) ^ (k1 - 1 - (m + k0))
          = ∑ m ∈ Finset.range (k1 - k0), Real.exp (-d) ^ m := by
        have hc : ∀ m ∈ Finset.range (k1 - k0),
            Real.exp (-d) ^ (k1 - 1 - (m + k0)) = Real.exp (-d) ^ ((k1 - k0) - 1 - m) := by
          intro m hm
          have hm' : m < k1 - k0 := Finset.mem_range.mp hm
          congr 1
          omega
        rw [Finset.sum_congr rfl hc]
        exact Finset.sum_range_reflect _ _
      rw [h1]
      have h2 : ∀ m : ℕ, Real.exp (-d) ^ m = Real.exp (-d * m) := by
        intro m
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hsumm : Summable (fun m : ℕ => Real.exp (-d * m)) := by
        have hterm2 : ∀ m : ℕ, Real.exp (-d * m) = Real.exp (-d) ^ m := by
          intro m
          exact (h2 m).symm
        simp only [hterm2]
        exact summable_geometric_of_lt_one (Real.exp_pos _).le
          (by have h := Real.exp_strictMono (show (-d) < (0 : ℝ) by linarith [hd])
              simpa using h)
      calc ∑ m ∈ Finset.range (k1 - k0), Real.exp (-d) ^ m
          = ∑ m ∈ Finset.range (k1 - k0), Real.exp (-d * m) := by
            apply Finset.sum_congr rfl
            intro m _
            exact h2 m
        _ ≤ ∑' (m : ℕ), Real.exp (-d * (m : ℝ)) := hsumm.sum_le_tsum _ (fun m _ => (Real.exp_pos _).le)
        _ ≤ 1 + 1 / d := geom_exp_tsum_le hd
    have hB : ∑ m ∈ Finset.range (k1 - k0), gaussTerm n a c (m + k0) ≤
        16 * (1 + 1 / c) / T := by
      have hterm : ∀ m ∈ Finset.range (k1 - k0),
          gaussTerm n a c (m + k0) ≤ (16 / n) * Real.exp (-d) ^ (k1 - 1 - (m + k0)) := by
        intro m hm
        have hm' : m < k1 - k0 := Finset.mem_range.mp hm
        set j : ℕ := m + k0 with hjdef
        have hj1 : k0 ≤ j := by rw [hjdef]; exact Nat.le_add_left _ _
        have hj2 : j < k1 := by
          rw [hjdef]
          have hlt : m + k0 < (k1 - k0) + k0 := Nat.add_lt_add_right hm' k0
          rwa [Nat.sub_add_cancel hk01] at hlt
        have hjge : a / 2 ≤ (j : ℝ) := by
          have hle : ⌈a / 2⌉₊ ≤ j := by rwa [← hk0def]
          exact (Nat.ceil_le).mp hle
        have hjlt : (j : ℝ) < a - T := by
          have hlt : j < ⌈a - T⌉₊ := by rwa [← hk1def]
          exact (Nat.lt_ceil).mp hlt
        have hden : (1 : ℝ) / ((j : ℝ) + 1) ≤ 16 / n := by
          have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / (a / 2) := by
            apply one_div_le_one_div_of_le (by linarith [ha1, hn0] : (0 : ℝ) < a / 2)
            linarith [hjge]
          have h2 : (1 : ℝ) / (a / 2) = 2 / a := by rw [one_div_div]
          have h3 : (2 : ℝ) / a ≤ 16 / n := by
            have ha0 : (0 : ℝ) < a := by linarith [ha1, hn0]
            calc (2 : ℝ) / a = 2 * (1 / a) := (mul_one_div 2 a).symm
              _ ≤ 2 * (8 / n) := by
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  have h1 : (1 : ℝ) / a ≤ 8 / n := by
                    have h2 : (1 : ℝ) / a ≤ 1 / ((n : ℝ) / 8) := by
                      apply one_div_le_one_div_of_le
                        (by linarith [ha1, hn0] : (0 : ℝ) < (n : ℝ) / 8) ha1
                    have h4 : (1 : ℝ) / ((n : ℝ) / 8) = 8 / n := by field_simp
                    rwa [h4] at h2
                  exact h1
              _ = 16 / n := by rw [← mul_div_assoc]; norm_num
          linarith [h1, h2, h3]
        have hexp : Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) ≤
            Real.exp (-d) ^ (k1 - 1 - j) := by
          have h1 : Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) ≤
              Real.exp (-d * (a - (j : ℝ))) := by
            have hsq : (((j : ℝ) - a)) ^ 2 = (a - (j : ℝ)) ^ 2 := by ring
            rw [hsq]
            have h3 := exp_neg_sq_le_exp_neg_mul hc hn0 hT0.le
              (show T ≤ a - (j : ℝ) by linarith [hjlt])
            have heq : -c * T * (a - (j : ℝ)) / n = -d * (a - (j : ℝ)) := by
              rw [← hdT']
              field_simp
            have hpar : -c * (((a : ℝ) - (j : ℝ)) ^ 2) / n = -c * ((((a : ℝ) - (j : ℝ)) ^ 2 / n)) := by ring
            rw [heq] at h3
            rwa [hpar] at h3
          have h2 : Real.exp (-d * (a - (j : ℝ))) ≤ Real.exp (-d) ^ (k1 - 1 - j) := by
            have hge : T + ((k1 - 1 - j : ℕ) : ℝ) ≤ a - (j : ℝ) := by
              have hcast : ((k1 - 1 - j : ℕ) : ℝ) = (k1 : ℝ) - 1 - (j : ℝ) := by
                have h1 : k1 - 1 - j + (j + 1) = k1 := by omega
                have h2 : ((k1 - 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (k1 : ℝ) := by
                  rw [← Nat.cast_add, h1]
                push_cast at h2
                linarith [h2]
              rw [hcast]
              linarith [hk1le]
            have hle : Real.exp (-d * (a - (j : ℝ))) ≤
                Real.exp (-d * (T + ((k1 - 1 - j : ℕ) : ℝ))) := by
              apply Real.exp_le_exp.mpr
              nlinarith [hge, hd, mul_nonneg hd.le
                (show (0 : ℝ) ≤ a - (j : ℝ) - (T + ((k1 - 1 - j : ℕ) : ℝ)) by linarith [hge])]
            have hsplit : -d * (T + ((k1 - 1 - j : ℕ) : ℝ)) =
                -c + ((k1 - 1 - j : ℕ) : ℝ) * (-d) := by
              have h1 : -d * (T + ((k1 - 1 - j : ℕ) : ℝ)) =
                  -(d * T) + ((k1 - 1 - j : ℕ) : ℝ) * (-d) := by ring
              rw [h1, hdT]
            rw [hsplit, Real.exp_add, Real.exp_nat_mul] at hle
            have h3 : Real.exp (-c) ≤ 1 := by
              have h := Real.exp_le_exp.mpr (show (-c : ℝ) ≤ 0 by linarith [hc])
              simpa using h
            have h4 : (0 : ℝ) ≤ Real.exp (-d) ^ (k1 - 1 - j) := by positivity
            calc Real.exp (-d * (a - (j : ℝ)))
                ≤ Real.exp (-c) * Real.exp (-d) ^ (k1 - 1 - j) := hle
              _ ≤ 1 * Real.exp (-d) ^ (k1 - 1 - j) :=
                  mul_le_mul_of_nonneg_right h3 h4
              _ = Real.exp (-d) ^ (k1 - 1 - j) := one_mul _
          exact h1.trans h2
        calc gaussTerm n a c (m + k0)
            = Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) / (((j : ℝ) + 1)) := rfl
          _ = Real.exp (-c * ((((j : ℝ) - a) ^ 2 / n))) * (1 / ((j : ℝ) + 1)) := by
              rw [div_eq_mul_one_div]
          _ ≤ Real.exp (-d) ^ (k1 - 1 - j) * (16 / n) := by
              apply mul_le_mul hexp hden (by positivity) (by positivity)
          _ = (16 / n) * Real.exp (-d) ^ (k1 - 1 - j) := by ring
          _ = (16 / n) * Real.exp (-d) ^ (k1 - 1 - (m + k0)) := by rw [hjdef]
      calc ∑ m ∈ Finset.range (k1 - k0), gaussTerm n a c (m + k0)
          ≤ ∑ m ∈ Finset.range (k1 - k0), (16 / n) * Real.exp (-d) ^ (k1 - 1 - (m + k0)) :=
            Finset.sum_le_sum hterm
        _ = (16 / n) * ∑ m ∈ Finset.range (k1 - k0), Real.exp (-d) ^ (k1 - 1 - (m + k0)) := by
            rw [Finset.mul_sum]
        _ ≤ (16 / n) * (1 + 1 / d) := by
            apply mul_le_mul_of_nonneg_left hBsum (by positivity)
        _ ≤ 16 * (1 + 1 / c) / T := by
            have hdinv : (1 : ℝ) / d = T / c := by
              rw [hddef]
              field_simp
            rw [hdinv]
            have h1 : (16 : ℝ) / n * (1 + T / c) = 16 / n + 16 / (c * T) := by
              have h2 : (16 : ℝ) / n * (T / c) = 16 / (c * T) := by
                have hcT0 : c * T ≠ 0 := mul_ne_zero hc0 hT0'
                field_simp
                linear_combination hTT
              rw [mul_add, mul_one, h2]
            rw [h1]
            have h2 : (16 : ℝ) / n ≤ 16 / T :=
              div_le_div_of_nonneg_left (by norm_num) hT0 hTnle
            have h3 : (16 : ℝ) / T + 16 / (c * T) = 16 * (1 + 1 / c) / T := by
              field_simp
            linarith [h2, h3]
    have hC : ∑ m ∈ Finset.range (k2 - k1), gaussTerm n a c (m + k1) ≤ 48 / T := by
      have hTle : T ≤ (n : ℝ) / 16 := by
        have h2 : (n : ℝ) / 16 = Real.sqrt (((n : ℝ) / 16) ^ 2) :=
          (Real.sqrt_sq (by linarith [hn0])).symm
        rw [hTdef, h2]
        apply Real.sqrt_le_sqrt
        nlinarith [hn256', hn0, mul_nonneg hn0.le (show (0 : ℝ) ≤ (n : ℝ) - 256 by linarith [hn256'])]
      have hCden : ∀ j : ℕ, k1 ≤ j → (1 : ℝ) / ((j : ℝ) + 1) ≤ 16 / n := by
        intro j hj
        have hjge : a - T ≤ (j : ℝ) := by
          have hle : ⌈a - T⌉₊ ≤ j := by rwa [← hk1def]
          exact (Nat.ceil_le).mp hle
        have h1 : (n : ℝ) / 16 ≤ (j : ℝ) + 1 := by linarith [ha1, hjge, hTle]
        have h2 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((n : ℝ) / 16) :=
          one_div_le_one_div_of_le (by linarith [hn0]) h1
        have h3 : (1 : ℝ) / ((n : ℝ) / 16) = 16 / n := by field_simp
        rwa [h3] at h2
      have hcard : ((k2 - k1 : ℕ) : ℝ) ≤ 2 * T + 2 := by
        have hk2 : (k2 : ℝ) ≤ a + T + 2 := by
          have h1 : (⌈a + T⌉₊ : ℝ) ≤ a + T + 1 := by
            have h2 := Nat.ceil_le_floor_add_one (a + T)
            have h3 : (⌊a + T⌋₊ : ℝ) ≤ a + T :=
              Nat.floor_le (by linarith [ha1, hn0, hT0.le])
            have h2' : (⌈a + T⌉₊ : ℝ) ≤ (⌊a + T⌋₊ : ℝ) + 1 := by exact_mod_cast h2
            linarith [h2', h3]
          rw [hk2def]
          push_cast
          linarith [h1]
        have hk1 : a - T ≤ (k1 : ℝ) := Nat.le_ceil _
        have hcast : ((k2 - k1 : ℕ) : ℝ) = (k2 : ℝ) - (k1 : ℝ) := Nat.cast_sub hk12
        rw [hcast]
        linarith [hk2, hk1]
      calc ∑ m ∈ Finset.range (k2 - k1), gaussTerm n a c (m + k1)
          ≤ ∑ m ∈ Finset.range (k2 - k1), (16 / (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm' : m < k2 - k1 := Finset.mem_range.mp hm
            have hj : k1 ≤ m + k1 := Nat.le_add_left _ _
            calc gaussTerm n a c (m + k1)
                = Real.exp (-c * ((((m + k1 : ℕ) : ℝ) - a) ^ 2 / n)) / (((m + k1 : ℕ) : ℝ) + 1) := rfl
              _ ≤ 1 / (((m + k1 : ℕ) : ℝ) + 1) := by
                  have h2 : Real.exp (-c * ((((m + k1 : ℕ) : ℝ) - a) ^ 2 / n)) ≤ 1 := by
                    have hle : -c * ((((m + k1 : ℕ) : ℝ) - a) ^ 2 / n) ≤ 0 := by
                      apply mul_nonpos_of_nonpos_of_nonneg (by linarith : (-c : ℝ) ≤ 0)
                      positivity
                    have hh := Real.exp_le_exp.mpr hle
                    simpa using hh
                  exact div_le_div_of_le (by positivity) h2
              _ ≤ 16 / (n : ℝ) := hCden (m + k1) hj
        _ = ((k2 - k1 : ℕ) : ℝ) * (16 / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * T) * (16 / (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith [hcard, hT16]
        _ = 48 / T := by
            have h1 : (3 * T) * (16 / n) = 48 * (T / n) := by field_simp; ring
            rw [h1, hTn, mul_one_div]
    have hsplit1 : (∑ i ∈ Finset.range k0, gaussTerm n a c i) + ∑' i, gaussTerm n a c (i + k0)
        = ∑' i, gaussTerm n a c i := hf_summable.sum_add_tsum_nat_add k0
    have hsumm1 : Summable (fun m => gaussTerm n a c (m + k0)) :=
      (summable_nat_add_iff k0).mpr hf_summable
    have hsplit2 : (∑ i ∈ Finset.range (k1 - k0), gaussTerm n a c (i + k0)) +
        ∑' i, gaussTerm n a c (i + k1) = ∑' i, gaussTerm n a c (i + k0) := by
      have h := hsumm1.sum_add_tsum_nat_add (k1 - k0)
      have hcong : ∀ i : ℕ, gaussTerm n a c ((i + (k1 - k0)) + k0) = gaussTerm n a c (i + k1) := by
        intro i
        congr 1
        omega
      rw [tsum_congr hcong] at h
      exact h
    have hsumm2 : Summable (fun m => gaussTerm n a c (m + k1)) :=
      (summable_nat_add_iff k1).mpr hf_summable
    have hsplit3 : (∑ i ∈ Finset.range (k2 - k1), gaussTerm n a c (i + k1)) +
        ∑' i, gaussTerm n a c (i + k2) = ∑' i, gaussTerm n a c (i + k1) := by
      have h := hsumm2.sum_add_tsum_nat_add (k2 - k1)
      have hcong : ∀ i : ℕ, gaussTerm n a c ((i + (k2 - k1)) + k1) = gaussTerm n a c (i + k2) := by
        intro i
        congr 1
        omega
      rw [tsum_congr hcong] at h
      exact h
    rw [← hsplit1, ← hsplit2, ← hsplit3]
    rw [add_div, add_div, add_div, add_div]
    have ht5 : (0 : ℝ) ≤ 16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) / T := by positivity
    have hCle : 262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c) ≤
        (262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c)) +
          16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) := by
      have hpos : (0 : ℝ) ≤ 16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) := by positivity
      linarith [hpos]
    have hCdiv : (262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c)) / T ≤
        ((262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c)) +
          16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c))) / T :=
      div_le_div_of_le hT0 hCle
    linarith [hA, hB, hC, hD, ht5, hCdiv]
  · push_neg at hn256
    have hn256' : (n : ℝ) ≤ 256 := by exact_mod_cast (le_of_lt hn256)
    have hT16 : T ≤ 16 := by
      rw [hTdef, ← Real.sqrt_sq (show (0 : ℝ) ≤ 16 by norm_num)]
      exact Real.sqrt_le_sqrt (by
        norm_num
        exact_mod_cast le_of_lt hn256)
    have hC' : ∑ m ∈ Finset.range (k2 - k0), gaussTerm n a c (m + k0) ≤ 146 := by
      calc ∑ m ∈ Finset.range (k2 - k0), gaussTerm n a c (m + k0)
          ≤ ∑ m ∈ Finset.range (k2 - k0), (1 : ℝ) :=
            Finset.sum_le_sum (fun m _ => hle1 _)
        _ = ((k2 - k0 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ ≤ 146 := by
            have h1 : k2 - k0 ≤ k2 := Nat.sub_le _ _
            have h2 : k2 ≤ 146 := by
              have hk2 : (k2 : ℝ) ≤ 146 := by
                have h1 : (⌈a + T⌉₊ : ℝ) ≤ a + T + 1 := by
                  have h2 := Nat.ceil_le_floor_add_one (a + T)
                  have h3 : (⌊a + T⌋₊ : ℝ) ≤ a + T :=
                    Nat.floor_le (by linarith [ha1, hn0, hT0.le])
                  have h2' : (⌈a + T⌉₊ : ℝ) ≤ (⌊a + T⌋₊ : ℝ) + 1 := by exact_mod_cast h2
                  linarith [h2', h3]
                rw [hk2def]
                push_cast
                have haT : a + T ≤ 144 := by
                  have h1 : a ≤ 128 := by linarith [ha2, hn256']
                  linarith [h1, hT16]
                linarith [h1, haT]
              exact_mod_cast hk2
            exact_mod_cast le_trans h1 h2
    have hsplit1 : (∑ i ∈ Finset.range k0, gaussTerm n a c i) + ∑' i, gaussTerm n a c (i + k0)
        = ∑' i, gaussTerm n a c i := hf_summable.sum_add_tsum_nat_add k0
    have hsumm1 : Summable (fun m => gaussTerm n a c (m + k0)) :=
      (summable_nat_add_iff k0).mpr hf_summable
    have hsplit2 : (∑ i ∈ Finset.range (k2 - k0), gaussTerm n a c (i + k0)) +
        ∑' i, gaussTerm n a c (i + k2) = ∑' i, gaussTerm n a c (i + k0) := by
      have h := hsumm1.sum_add_tsum_nat_add (k2 - k0)
      have hcong : ∀ i : ℕ, gaussTerm n a c ((i + (k2 - k0)) + k0) = gaussTerm n a c (i + k2) := by
        intro i
        congr 1
        omega
      rw [tsum_congr hcong] at h
      exact h
    rw [← hsplit1, ← hsplit2]
    have hDle : ∑' i, gaussTerm n a c (i + k2) ≤ 8 * (1 + 1 / c) := by
      have h2 : 8 * (1 + 1 / c) / T ≤ 8 * (1 + 1 / c) := by
        rw [div_le_iff₀ hT0]
        have hpos : (0 : ℝ) ≤ 8 * (1 + 1 / c) := by positivity
        nlinarith [hpos, hT, mul_nonneg hpos (show (0 : ℝ) ≤ T - 1 by linarith [hT])]
      exact hD.trans h2
    have hAle : (∑ m ∈ Finset.range k0, gaussTerm n a c m) ≤ 262144 / c ^ 2 := by
      have h2 : 262144 / c ^ 2 / T ≤ 262144 / c ^ 2 := by
        rw [div_le_iff₀ hT0]
        have hpos : (0 : ℝ) ≤ 262144 / c ^ 2 := by positivity
        nlinarith [hpos, hT, mul_nonneg hpos (show (0 : ℝ) ≤ T - 1 by linarith [hT])]
      exact hA.trans h2
    have htot : (∑ m ∈ Finset.range k0, gaussTerm n a c m) +
        ((∑ m ∈ Finset.range (k2 - k0), gaussTerm n a c (m + k0)) +
          ∑' i, gaussTerm n a c (i + k2)) ≤ 262144 / c ^ 2 + 146 + 8 * (1 + 1 / c) := by
      linarith [hAle, hC', hDle]
    have hle : 262144 / c ^ 2 + 146 + 8 * (1 + 1 / c) ≤
        ((262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c)) +
          16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c))) / T := by
      have hK0 : (0 : ℝ) ≤ 262144 / c ^ 2 + 146 + 8 * (1 + 1 / c) := by positivity
      have h1 : 262144 / c ^ 2 + 146 + 8 * (1 + 1 / c) ≤
          16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) / T := by
        have h2 : (1 : ℝ) / 16 ≤ 1 / T := one_div_le_one_div_of_le hT0 hT16
        have h3 : 262144 / c ^ 2 + 146 + 8 * (1 + 1 / c) ≤
            16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) * (1 / T) := by
          have h4 : (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) * (1 / 16) ≤
              (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) * (1 / T) :=
            mul_le_mul_of_nonneg_left h2 hK0
          calc 262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)
              = 16 * ((262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) * (1 / 16)) := by
                field_simp
            _ ≤ 16 * ((262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) * (1 / T)) := by
                apply mul_le_mul_of_nonneg_left h4 (by norm_num)
            _ = 16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) * (1 / T) := by ring
        rwa [mul_one_div] at h3
      have h2 : 16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c)) / T ≤
          ((262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c)) +
            16 * (262144 / c ^ 2 + 146 + 8 * (1 + 1 / c))) / T := by
        apply div_le_div_of_le hT0
        have hY : (0 : ℝ) ≤ 262144 / c ^ 2 + 16 * (1 + 1 / c) + 48 + 8 * (1 + 1 / c) := by
          positivity
        linarith [hY]
      exact h1.trans h2
    exact htot.trans hle

lemma env_pointwise_explicit : ∀ s j l k : ℕ, s < l → 1 ≤ k →
    chernoffEnv2 (k : ℝ) ((1 / (2 * 10^7) : ℝ) * ((j : ℝ) - 4 * k))
        ((1 / (2 * 10^7) : ℝ) * ((l : ℝ) - 16 * k))
      ≤ Real.exp 10 * Real.exp ((1/10^15) * ((l : ℝ) - s)) * chernoffEnv (1 + s) ((1/10^15) * ((j : ℝ) - s / 4))
        * Real.exp (-(1/10^15) * min (((k : ℝ) - (j + 4 * l) / 68)^2 / (1 + s))
            |(k : ℝ) - (j + 4 * l) / 68|) := by
  intro s j l k hsl hk
  set c₁ : ℝ := 1 / (2 * 10^7) with hc₁def
  set c : ℝ := 1 / 10^15 with hcdef
  set δ : ℝ := (j : ℝ) - s / 4 with hδdef
  set t : ℝ := (l : ℝ) - s with htdef
  set u : ℝ := (k : ℝ) - ((j : ℝ) + 4 * l) / 68 with hudef
  set w : ℝ := (l : ℝ) - 4 * j with hwdef
  set D2 : ℝ := ((j : ℝ) - 4 * k)^2 + ((l : ℝ) - 16 * k)^2 with hD2def
  set Mδ : ℝ := min (c^2 * δ^2 / (1 + s)) (c * |δ|) with hMδdef
  set Mu : ℝ := c * min (u^2 / (1 + s)) |u| with hMudef
  clear_value c₁ c δ t u w D2 Mδ Mu
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hl0 : (0 : ℝ) ≤ l := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith only [hk1]
  have ht : 0 < t := by
    rw [htdef]
    have h : (s : ℝ) < l := by exact_mod_cast hsl
    linarith only [h]
  have hc : 0 < c := by rw [hcdef]; positivity
  have hc₁ : 0 < c₁ := by rw [hc₁def]; positivity
  have hcc₁ : 272 * c₁^2 = 680 * c := by rw [hc₁def, hcdef]; norm_num
  have h136 : 136 * c₁^2 = 340 * c := by rw [hc₁def, hcdef]; norm_num
  have hc₁sq : c₁^2 = 5 * c / 2 := by rw [hc₁def, hcdef]; norm_num
  have h8c₁ : c ≤ 8 * c₁ := by rw [hc₁def, hcdef]; norm_num
  have h3c₁ : c ≤ 3 * c₁ / 10 := by rw [hc₁def, hcdef]; norm_num
  have h9c₁ : 11560 * c^2 ≤ 9 * c₁^2 := by rw [hc₁def, hcdef]; norm_num
  have hD2 : D2 = 272 * u^2 + w^2 / 17 := by rw [hD2def, hudef, hwdef]; ring
  have hju : (j : ℝ) + 4 * l = 68 * k - 68 * u := by rw [hudef]; ring
  have hδt' : δ + 4 * t = 68 * k - 68 * u - 17 * s / 4 := by
    rw [hδdef, htdef, hudef]; ring
  have hwt : w = t - 4 * δ := by rw [hwdef, htdef, hδdef]; ring
  have hδlow : -s / 4 ≤ δ := by rw [hδdef]; linarith only [hj0]
  have hδj : δ ≤ j := by rw [hδdef]; linarith only [hs0]
  have hwabs : 4 * |δ| - t ≤ |w| := by
    have h := abs_sub_abs_le_abs_sub (4 * δ) t
    rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num, abs_of_nonneg ht.le] at h
    have h2 : |4 * δ - t| = |w| := by rw [hwt, abs_sub_comm]
    rw [h2] at h
    exact h
  have hMδ1 : Mδ ≤ c^2 * δ^2 / (1 + s) := by rw [hMδdef]; exact min_le_left _ _
  have hMδ2 : Mδ ≤ c * |δ| := by rw [hMδdef]; exact min_le_right _ _
  have hMu1 : Mu ≤ c * (u^2 / (1 + s)) := by
    rw [hMudef]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
  have hMu2 : Mu ≤ c * |u| := by
    rw [hMudef]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
  have hLHS : chernoffEnv2 (k : ℝ) (c₁ * ((j : ℝ) - 4 * k))
        (c₁ * ((l : ℝ) - 16 * k))
      = Real.exp (-min (c₁^2 * D2 / k) (c₁ * Real.sqrt D2)) := by
    unfold chernoffEnv2
    have h1 : (c₁ * ((j : ℝ) - 4 * k))^2 + (c₁ * ((l : ℝ) - 16 * k))^2
        = c₁^2 * D2 := by rw [hD2def]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg c₁), Real.sqrt_sq hc₁.le]
  have hRHS : Real.exp 10 * Real.exp (c * t) * chernoffEnv (1 + s) (c * δ)
        * Real.exp (-c * min (u^2 / (1 + s)) |u|)
      = Real.exp (10 + c * t - Mδ - Mu) := by
    unfold chernoffEnv
    rw [hMδdef, hMudef, show (c * δ)^2 = c^2 * δ^2 by ring, abs_mul,
      abs_of_pos hc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hD2nn : 0 ≤ D2 := by rw [hD2]; positivity
  have hsqrt : 8 * |u| + |w| / 10 ≤ Real.sqrt D2 := by
    have h1 : 16 * |u| ≤ Real.sqrt D2 := by
      rw [Real.le_sqrt (show (0 : ℝ) ≤ 16 * |u| by positivity) hD2nn, hD2]
      nlinarith only [sq_nonneg w, sq_nonneg u, sq_abs u]
    have h2 : |w| / 5 ≤ Real.sqrt D2 := by
      rw [Real.le_sqrt (show (0 : ℝ) ≤ |w| / 5 by positivity) hD2nn, hD2]
      nlinarith only [sq_nonneg w, sq_nonneg u, sq_abs w]
    linarith only [h1, h2]
  have hI : Mδ + Mu ≤ 10 + c * t + c₁ * Real.sqrt D2 := by
    have hsqrt' : 8 * c₁ * |u| + c₁ * |w| / 10 ≤ c₁ * Real.sqrt D2 := by
      have h := mul_le_mul_of_nonneg_left hsqrt hc₁.le
      have heq : c₁ * (8 * |u| + |w| / 10) = 8 * c₁ * |u| + c₁ * |w| / 10 := by ring
      rw [heq] at h
      exact h
    have hu' : c * |u| ≤ 8 * c₁ * |u| :=
      mul_le_mul_of_nonneg_right h8c₁ (abs_nonneg u)
    have hδ' : c * |δ| ≤ c * t + c₁ * |w| / 10 := by
      rcases le_total |δ| t with hcase | hcase
      · have h1 : c * |δ| ≤ c * t := mul_le_mul_of_nonneg_left hcase hc.le
        have h2 : (0 : ℝ) ≤ c₁ * |w| / 10 :=
          div_nonneg (mul_nonneg hc₁.le (abs_nonneg w)) (by norm_num)
        linarith only [h1, h2]
      · have hw3 : 3 * |δ| ≤ |w| := by linarith only [hwabs, hcase]
        have h1 : c * |δ| ≤ 3 * c₁ / 10 * |δ| :=
          mul_le_mul_of_nonneg_right h3c₁ (abs_nonneg δ)
        have h2 : 3 * c₁ / 10 * |δ| ≤ c₁ * |w| / 10 := by
          have h4 : c₁ * (3 * |δ|) ≤ c₁ * |w| :=
            mul_le_mul_of_nonneg_left hw3 hc₁.le
          linarith only [h4]
        have hct : (0 : ℝ) ≤ c * t := mul_nonneg hc.le ht.le
        linarith only [h1, h2, hct]
    linarith only [hMδ2, hMu2, hsqrt', hu', hδ']
  have hRsplit : c₁^2 * D2 / k = 272 * c₁^2 * u^2 / k + c₁^2 * w^2 / (17 * k) := by
    rw [hD2]
    field_simp
  have hR1nn : (0 : ℝ) ≤ 272 * c₁^2 * u^2 / k := by positivity
  have hR2nn : (0 : ℝ) ≤ c₁^2 * w^2 / (17 * k) := by positivity
  have hII : Mδ + Mu ≤ 10 + c * t + c₁^2 * D2 / k := by
    rw [hRsplit]
    rcases le_total (k : ℝ) (680 * (1 + s)) with hcaseA | hcaseB
    · have hR1 : Mu ≤ 272 * c₁^2 * u^2 / k := by
        have h1 : c * k ≤ 272 * c₁^2 * (1 + s) := by
          rw [hcc₁]
          have h2 := mul_le_mul_of_nonneg_left hcaseA hc.le
          linarith only [h2]
        have h3 : c * (u^2 / (1 + s)) ≤ 272 * c₁^2 * u^2 / k := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + s) hkpos]
          nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg u)]
        linarith only [hMu1, h3]
      have hR2 : Mδ ≤ c * t + c₁^2 * w^2 / (17 * k) := by
        rcases le_total |δ| t with hcase | hcase
        · have h1 : c * |δ| ≤ c * t := mul_le_mul_of_nonneg_left hcase hc.le
          linarith only [hMδ2, h1, hR2nn]
        · have hw3 : 3 * |δ| ≤ |w| := by linarith only [hwabs, hcase]
          have hw2 : 9 * δ^2 ≤ w^2 := by
            have h1 : (3 * |δ|)^2 ≤ |w|^2 :=
              pow_le_pow_left₀ (by positivity) hw3 2
            rw [sq_abs] at h1
            nlinarith only [h1, sq_abs δ]
          have hR2' : c^2 * δ^2 / (1 + s) ≤ c₁^2 * w^2 / (17 * k) := by
            have hden : 17 * (k : ℝ) ≤ 11560 * (1 + s) := by linarith only [hcaseA]
            have hstep1 : c₁^2 * w^2 / (11560 * (1 + s)) ≤ c₁^2 * w^2 / (17 * k) := by
              rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 11560 * (1 + s))
                (by linarith only [hkpos] : (0 : ℝ) < 17 * k)]
              nlinarith only [mul_le_mul_of_nonneg_left hden
                (show (0 : ℝ) ≤ c₁^2 * w^2 by positivity)]
            have hstep2 : c^2 * δ^2 / (1 + s) ≤ c₁^2 * w^2 / (11560 * (1 + s)) := by
              rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + s)
                (by positivity : (0 : ℝ) < 11560 * (1 + s))]
              have hcore : 11560 * c^2 * δ^2 ≤ c₁^2 * w^2 := by
                nlinarith only [mul_le_mul_of_nonneg_right h9c₁ (sq_nonneg δ),
                  mul_le_mul_of_nonneg_left hw2 (sq_nonneg c₁)]
              nlinarith only [mul_le_mul_of_nonneg_right hcore
                (show (0 : ℝ) ≤ 1 + s by positivity)]
            linarith only [hstep1, hstep2]
          have hct : (0 : ℝ) ≤ c * t := mul_nonneg hc.le ht.le
          linarith only [hMδ1, hR2', hct]
      linarith only [hR1, hR2]
    · have hsB : (s : ℝ) < k / 680 := by linarith only [hcaseB, hkpos]
      rcases le_total ((k : ℝ) / 2) |u| with hB1 | hB2
      · have hR1 : 136 * c₁^2 * |u| ≤ 272 * c₁^2 * u^2 / k := by
          rw [le_div_iff₀ hkpos]
          have h2 : k * |u| ≤ 2 * u^2 := by
            rw [← sq_abs u]
            nlinarith only [mul_nonneg (abs_nonneg u)
              (show (0 : ℝ) ≤ 2 * |u| - k by linarith only [hB1])]
          nlinarith only [mul_le_mul_of_nonneg_left h2
            (show (0 : ℝ) ≤ 136 * c₁^2 by positivity)]
        have hδu : c * |δ| ≤ 339 * c * |u| := by
          have hδle : |δ| ≤ 204 * |u| := by
            rw [abs_le]
            constructor
            · have h2 : (s : ℝ) / 4 < k / 2720 := by linarith only [hsB]
              have h3 : k ≤ 2 * |u| := by linarith only [hB1]
              have h4 : (0 : ℝ) ≤ |u| := abs_nonneg u
              linarith only [hδlow, h2, h3, h4]
            · have h2 : (j : ℝ) ≤ 68 * (k + |u|) := by
                have h3 : -u ≤ |u| := neg_le_abs u
                linarith only [hju, hl0, h3]
              have h3 : k ≤ 2 * |u| := by linarith only [hB1]
              linarith only [hδj, h2, h3]
          have h := mul_le_mul_of_nonneg_left hδle hc.le
          nlinarith only [h, mul_nonneg hc.le (abs_nonneg u)]
        have h136' : 136 * c₁^2 * |u| = 340 * c * |u| := by
          rw [← h136]
        linarith only [hR1, h136', hδu, hMδ2, hMu2, hR2nn,
          mul_nonneg hc.le ht.le]
      · have hMu' : Mu ≤ c * k / 2 := by
          have h1 : c * |u| ≤ c * (k / 2) :=
            mul_le_mul_of_nonneg_left hB2 hc.le
          linarith only [hMu2, h1]
        have hδt : 33 * k < δ + 4 * t := by
          have h1 : u ≤ k / 2 := le_trans (le_abs_self u) hB2
          linarith only [hδt', h1, hsB]
        have hkey : c * |δ| + c * k / 2 ≤ c * t + c₁^2 * w^2 / (17 * k) + 10 := by
          rcases le_total (|δ| + k / 2) t with hα | hβ
          · have h1 : c * (|δ| + k / 2) ≤ c * t :=
              mul_le_mul_of_nonneg_left hα hc.le
            linarith only [h1, hR2nn]
          · have hδnn : 0 ≤ δ := by
              by_contra hneg
              rw [not_le] at hneg
              have h1 : |δ| = -δ := abs_of_neg hneg
              have h2 : -δ ≤ s / 4 := by linarith only [hδlow]
              linarith only [hβ, hδt, hsB, hkpos, h1, h2]
            have hδpos : (0 : ℝ) < δ := by
              have h1 : |δ| = δ := abs_of_nonneg hδnn
              linarith only [hβ, hδt, h1, hkpos]
            have h5δ : 31 * k < 5 * δ := by
              have h1 : |δ| = δ := abs_of_nonneg hδnn
              linarith only [hβ, hδt, h1]
            have hw2 : 4 * δ^2 < w^2 := by
              have h1 : 2 * δ < |w| := by
                have h2 : |δ| = δ := abs_of_nonneg hδnn
                linarith only [hwabs, hβ, h2, h5δ, hkpos]
              nlinarith only [sq_abs w, mul_pos (sub_pos.mpr h1)
                (show (0 : ℝ) < |w| + 2 * δ by
                  linarith only [abs_nonneg w, hδnn, h1])]
            have hR2 : c * δ + c * k / 2 ≤ c₁^2 * w^2 / (17 * k) := by
              rw [le_div_iff₀ (by linarith only [hkpos] : (0 : ℝ) < 17 * k)]
              have hcore0 : 17 * k * δ + 17 * k^2 / 2 ≤ 10 * δ^2 := by
                nlinarith only [mul_pos (sub_pos.mpr h5δ) hδpos,
                  mul_nonneg hkpos.le (sub_nonneg.mpr h5δ.le),
                  sq_nonneg k, sq_nonneg δ]
              have hcore : 17 * c * k * δ + 17 * c * k^2 / 2
                  ≤ 4 * c₁^2 * δ^2 := by
                rw [hc₁sq]
                have h := mul_le_mul_of_nonneg_left hcore0 hc.le
                nlinarith only [h]
              have h2 : c₁^2 * (4 * δ^2) < c₁^2 * w^2 :=
                mul_lt_mul_of_pos_left hw2 (by positivity : (0 : ℝ) < c₁^2)
              nlinarith only [hcore, h2]
            have h1 : c * |δ| = c * δ := by rw [abs_of_nonneg hδnn]
            have hct : (0 : ℝ) ≤ c * t := mul_nonneg hc.le ht.le
            linarith only [hR2, h1, hct]
        linarith only [hMu', hkey, hMδ2, hR1nn]
  have hexp : -min (c₁^2 * D2 / k) (c₁ * Real.sqrt D2)
      ≤ 10 + c * t - Mδ - Mu := by
    rw [← max_neg_neg]
    apply max_le_iff.mpr
    constructor <;> linarith only [hI, hII]
  calc chernoffEnv2 (k : ℝ) (c₁ * ((j : ℝ) - 4 * k)) (c₁ * ((l : ℝ) - 16 * k))
      = Real.exp (-min (c₁^2 * D2 / k) (c₁ * Real.sqrt D2)) := hLHS
    _ ≤ Real.exp (10 + c * t - Mδ - Mu) := Real.exp_le_exp.mpr hexp
    _ = Real.exp 10 * Real.exp (c * t) * chernoffEnv (1 + s) (c * δ)
          * Real.exp (-c * min (u^2 / (1 + s)) |u|) := hRHS.symm

lemma fpTerm_nonneg (s k j l : ℕ) : 0 ≤ fpTerm s k j l := by
  unfold fpTerm
  apply tsum_nonneg
  intro vs
  split_ifs with h
  · exact List.prod_nonneg (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact holdProb_nonneg y.1 y.2)
  · exact le_refl 0

lemma summable_gaussTerm {n : ℕ} (hn : 1 ≤ n) (a c : ℝ) (hc : 0 < c) :
    Summable (gaussTerm n a c) := by
  have hnR : (0:ℝ) < n := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr : Real.exp (-(c / (2 * n))) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hpos : (0:ℝ) < c / (2 * n) := by positivity
    linarith
  apply Summable.of_nonneg_of_le _ _
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left
      (Real.exp (c * a^2 / n)))
  · intro m
    unfold gaussTerm
    exact div_nonneg (Real.exp_nonneg _) (by positivity)
  · intro m
    have hm2 : (m:ℝ) ≤ (m:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · have h1 : (1:ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    have hexp : Real.exp (-c * (((m:ℝ) - a)^2 / n))
        ≤ Real.exp (c * a^2 / n) * (Real.exp (-(c / (2 * n))))^m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hkey : (m:ℝ) / 2 ≤ ((m:ℝ) - a)^2 + a^2 := by
        nlinarith [sq_nonneg ((m:ℝ) - 2*a), hm2]
      have hcn : (0:ℝ) < c / n := by positivity
      have hmul := mul_le_mul_of_nonneg_left hkey hcn.le
      have e0 : -c * (((m:ℝ) - a)^2 / n) = -(c/n) * ((m:ℝ) - a)^2 := by ring
      have e1 : c * a^2 / n = (c/n) * a^2 := by ring
      have e2 : (m:ℝ) * -(c / (2 * n)) = -(c/n) * ((m:ℝ)/2) := by ring
      rw [e0, e1, e2]
      linarith [hmul]
    unfold gaussTerm
    calc Real.exp (-c * (((m:ℝ) - a)^2 / n)) / ((m:ℝ) + 1)
        ≤ Real.exp (-c * (((m:ℝ) - a)^2 / n)) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) one_pos (by
            have : (0:ℝ) ≤ m := by positivity
            linarith)
      _ = Real.exp (-c * (((m:ℝ) - a)^2 / n)) := div_one _
      _ ≤ Real.exp (c * a^2 / n) * (Real.exp (-(c / (2 * n))))^m := hexp

lemma sqrt_mul_exp_neg_le {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 0 ≤ y → Real.sqrt y * Real.exp (-β * y) ≤ K := by
  refine ⟨max 1 (4 / β^2), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro y hy
  by_cases hy1 : y ≤ 1
  · calc Real.sqrt y * Real.exp (-β * y) ≤ 1 * 1 := by
          apply mul_le_mul _ _ (Real.exp_nonneg _) zero_le_one
          · rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt hy1
          · rw [Real.exp_le_one_iff]
            have hnn := mul_nonneg hβ.le hy
            linarith [hnn]
      _ ≤ max 1 (4 / β^2) := by
          simpa using le_max_left (1:ℝ) (4 / β^2)
  · push_neg at hy1
    have hexp : (β * y)^2 / 4 ≤ Real.exp (β * y) := by
      have h1 : β * y / 2 + 1 ≤ Real.exp (β * y / 2) := Real.add_one_le_exp _
      have h2 : Real.exp (β * y)
          = Real.exp (β * y / 2) * Real.exp (β * y / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 : (0:ℝ) ≤ β * y / 2 := by positivity
      nlinarith [Real.exp_pos (β * y / 2)]
    have hsqrt : Real.sqrt y ≤ y := by
      calc Real.sqrt y ≤ Real.sqrt (y * y) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_mul_self hy
    have hkey : Real.sqrt y * β^2 ≤ 4 * Real.exp (β * y) := by
      have h1 : Real.sqrt y * β^2 ≤ y * β^2 :=
        mul_le_mul_of_nonneg_right hsqrt (sq_nonneg β)
      have h2 : y * β^2 ≤ (β * y)^2 := by nlinarith [sq_nonneg β, hy1]
      linarith [hexp]
    calc Real.sqrt y * Real.exp (-β * y)
        ≤ 4 / β^2 := by
          rw [show (-β * y) = -(β * y) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
            div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < β^2)]
          exact hkey
      _ ≤ max 1 (4 / β^2) := le_max_right _ _

lemma sqrt_exp' (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = (Real.exp (x / 2))^2 by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring, Real.sqrt_sq (Real.exp_nonneg _)]

lemma fpTerm_term_bound {s j l : ℕ} (hsl : s < l) {m : ℕ} (hm : 1 ≤ m) :
    fpTerm s (m + 1) j l ≤
      (3 * 10^5 * 10^11) * Real.exp 5 * Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s))
        * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s / 4))
        * (Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ) + 1) - ((j:ℝ) + 4*(l:ℝ))/68)^2
            / (((m:ℝ) + 1) + ((j:ℝ) + 4*(l:ℝ))/68)) / ((m:ℝ) + 1)) := by
  have hk : 1 ≤ m + 1 := by omega
  have ht : (0:ℝ) < (l:ℝ) - s := by
    have h : (s:ℝ) < l := by exact_mod_cast hsl
    linarith
  have hkpos : (0:ℝ) < (m:ℝ) + 1 := by positivity
  set kstar : ℝ := ((j:ℝ) + 4*(l:ℝ))/68 with hkstardef
  have hkstar : 0 ≤ kstar := by rw [hkstardef]; positivity
  set E : ℝ := chernoffEnv2 ((m:ℝ)+1) ((1/(2*10^7 : ℝ)) * ((j:ℝ) - 4*((m:ℝ)+1)))
      ((1/(2*10^7 : ℝ)) * ((l:ℝ) - 16*((m:ℝ)+1))) with hEdef
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have h1 := env_pointwise_explicit s j l (m+1) hsl hk
  have h2 := env_split (m+1) j l hk
  push_cast at h1 h2
  rw [← hkstardef] at h1 h2
  rw [← hEdef] at h1 h2
  have hch : 0 ≤ chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4)) :=
    Real.exp_nonneg _
  have hdrop1 : Real.exp (-(1/10^15)
      * min ((((m:ℝ)+1) - kstar)^2 / (1 + s)) |((m:ℝ)+1) - kstar|) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hmin : (0:ℝ) ≤ min ((((m:ℝ)+1) - kstar)^2 / (1 + s))
        |((m:ℝ)+1) - kstar| :=
      le_min (by positivity) (abs_nonneg _)
    have hnn : (0:ℝ) ≤ (1/10^15)
        * min ((((m:ℝ)+1) - kstar)^2 / (1 + s)) |((m:ℝ)+1) - kstar| :=
      mul_nonneg (by positivity) hmin
    linarith [hnn]
  have h1' : E ≤ Real.exp 10 * Real.exp ((1/10^15) * ((l:ℝ) - s))
      * chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4)) := by
    refine le_trans h1 ?_
    calc Real.exp 10 * Real.exp ((1/10^15) * ((l:ℝ) - s))
          * chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4))
          * Real.exp (-(1/10^15)
            * min ((((m:ℝ)+1) - kstar)^2 / (1 + s)) |((m:ℝ)+1) - kstar|)
        ≤ Real.exp 10 * Real.exp ((1/10^15) * ((l:ℝ) - s))
          * chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4)) * 1 :=
          mul_le_mul_of_nonneg_left hdrop1
            (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hch)
      _ = Real.exp 10 * Real.exp ((1/10^15) * ((l:ℝ) - s))
          * chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4)) := mul_one _
  have hdrop2 : Real.exp (-(1/2)
      * min ((1/(2*10^7 : ℝ))^2 * ((l:ℝ) - 4*(j:ℝ))^2 / (17 * ((m:ℝ)+1)))
        ((1/(2*10^7 : ℝ)) * |(l:ℝ) - 4*(j:ℝ)| / Real.sqrt 17)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hmin : (0:ℝ) ≤ min ((1/(2*10^7 : ℝ))^2 * ((l:ℝ) - 4*(j:ℝ))^2
        / (17 * ((m:ℝ)+1)))
        ((1/(2*10^7 : ℝ)) * |(l:ℝ) - 4*(j:ℝ)| / Real.sqrt 17) :=
      le_min (by positivity) (by positivity)
    have hnn : (0:ℝ) ≤ (1/2)
        * min ((1/(2*10^7 : ℝ))^2 * ((l:ℝ) - 4*(j:ℝ))^2 / (17 * ((m:ℝ)+1)))
          ((1/(2*10^7 : ℝ)) * |(l:ℝ) - 4*(j:ℝ)| / Real.sqrt 17) :=
      mul_nonneg (by norm_num) hmin
    linarith [hnn]
  have h2' : E ≤ Real.exp (-(1/2) * min
      (272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2 / ((m:ℝ)+1))
      ((1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|)) := by
    refine le_trans h2 ?_
    calc Real.exp (-(1/2) * min
          (272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2 / ((m:ℝ)+1))
          ((1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|))
        * Real.exp (-(1/2)
          * min ((1/(2*10^7 : ℝ))^2 * ((l:ℝ) - 4*(j:ℝ))^2 / (17 * ((m:ℝ)+1)))
            ((1/(2*10^7 : ℝ)) * |(l:ℝ) - 4*(j:ℝ)| / Real.sqrt 17))
      ≤ Real.exp (-(1/2) * min
          (272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2 / ((m:ℝ)+1))
          ((1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|)) * 1 :=
        mul_le_mul_of_nonneg_left hdrop2 (Real.exp_nonneg _)
    _ = Real.exp (-(1/2) * min
          (272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2 / ((m:ℝ)+1))
          ((1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|)) := mul_one _
  set B1 : ℝ := Real.exp 10 * Real.exp ((1/10^15) * ((l:ℝ) - s))
    * chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4)) with hB1def
  set B2 : ℝ := Real.exp (-(1/2) * min
    (272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2 / ((m:ℝ)+1))
    ((1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|)) with hB2def
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hch
  have hB2 : 0 ≤ B2 := Real.exp_nonneg _
  have hsqrtE : E ≤ Real.sqrt (B1 * B2) := by
    rw [← Real.sqrt_sq hE0]
    apply Real.sqrt_le_sqrt
    calc E^2 = E * E := by ring
      _ ≤ B1 * B2 := mul_le_mul h1' h2' hE0 hB1
  have hsqrtB1 : Real.sqrt B1 ≤ Real.exp 5
      * Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
      * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4)) := by
    rw [hB1def, Real.sqrt_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      Real.sqrt_mul (Real.exp_nonneg _), sqrt_exp', sqrt_exp']
    have hch2 : Real.sqrt (chernoffEnv (1 + s) ((1/10^15) * ((j:ℝ) - s/4)))
        ≤ chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4)) := by
      unfold chernoffEnv
      rw [sqrt_exp']
      apply Real.exp_le_exp.mpr
      have hA : (0:ℝ) ≤ ((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s) := by positivity
      have hB : (0:ℝ) ≤ |(1/10^15) * ((j:ℝ) - s/4)| := abs_nonneg _
      have hmin : min (((1/(2*10^15)) * ((j:ℝ) - s/4))^2 / (1 + s))
            |(1/(2*10^15)) * ((j:ℝ) - s/4)|
          ≤ min (((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s))
            |(1/10^15) * ((j:ℝ) - s/4)| / 2 := by
        have eA : ((1/(2*10^15)) * ((j:ℝ) - s/4))^2 / (1 + s)
            = (((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s)) / 4 := by ring
        have hnum : (1/(2*10^15) : ℝ) = (1/10^15)/2 := by norm_num
        have eB : |(1/(2*10^15)) * ((j:ℝ) - s/4)|
            = |(1/10^15) * ((j:ℝ) - s/4)| / 2 := by
          rw [hnum, div_mul_eq_mul_div, abs_div,
            abs_of_pos (by norm_num : (0:ℝ) < 2)]
        rw [eA, eB]
        rcases le_total (((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s))
            |(1/10^15) * ((j:ℝ) - s/4)| with h | h
        · rw [min_eq_left h]
          calc min ((((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s)) / 4)
                (|(1/10^15) * ((j:ℝ) - s/4)| / 2)
              ≤ (((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s)) / 4 :=
                min_le_left _ _
            _ ≤ (((1/10^15) * ((j:ℝ) - s/4))^2 / (1 + s)) / 2 := by
                linarith [hA]
        · rw [min_eq_right h]
          exact min_le_right _ _
      linarith [hmin]
    have e1 : Real.exp (10/2 : ℝ) = Real.exp 5 := by norm_num
    have e2 : Real.exp ((1/10^15) * ((l:ℝ) - s) / 2)
        = Real.exp ((1/(2*10^15)) * ((l:ℝ) - s)) := by
      congr 1
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hch2
      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hsqrtB2 : Real.sqrt B2 ≤ Real.exp (-(68 * (1/(2*10^7 : ℝ))^2)
      * (((m:ℝ)+1) - kstar)^2 / (((m:ℝ)+1) + kstar)) := by
    rw [hB2def, sqrt_exp']
    apply Real.exp_le_exp.mpr
    have hkstar' : (0:ℝ) < ((m:ℝ)+1) + kstar := by linarith [hkpos, hkstar]
    have hmin : 272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2
          / (((m:ℝ)+1) + kstar)
        ≤ min (272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2 / ((m:ℝ)+1))
          ((1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|) := by
      apply le_min
      · exact div_le_div_of_nonneg_left (by positivity) hkpos (by linarith [hkstar])
      · by_cases hu : ((m:ℝ)+1) - kstar = 0
        · rw [hu]
          simp
        · rw [div_le_iff₀ hkstar']
          have habs : |((m:ℝ)+1) - kstar| ≤ ((m:ℝ)+1) + kstar := by
            rw [abs_le]
            constructor <;> linarith [hkpos, hkstar]
          have hsqrt272 : (16:ℝ) ≤ Real.sqrt 272 := by
            have h : Real.sqrt (256:ℝ) ≤ Real.sqrt 272 :=
              Real.sqrt_le_sqrt (by norm_num)
            rwa [show Real.sqrt (256:ℝ) = 16 by
              rw [show (256:ℝ) = 16^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
          have hc1le : 272 * (1/(2*10^7 : ℝ)) ≤ Real.sqrt 272 := by
            have hnum : 272 * (1/(2*10^7 : ℝ)) ≤ 16 := by norm_num
            linarith [hsqrt272]
          calc 272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2
              = (272 * (1/(2*10^7 : ℝ))) * (1/(2*10^7 : ℝ))
                * |((m:ℝ)+1) - kstar| * |((m:ℝ)+1) - kstar| := by
                have hsq : (((m:ℝ)+1) - kstar)^2
                    = |((m:ℝ)+1) - kstar| * |((m:ℝ)+1) - kstar| := by
                  rw [← sq_abs]
                  ring
                rw [hsq]
                ring
            _ ≤ Real.sqrt 272 * (1/(2*10^7 : ℝ)) * |((m:ℝ)+1) - kstar|
                * (((m:ℝ)+1) + kstar) := by
                apply mul_le_mul _ habs (abs_nonneg _) (by positivity)
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                exact mul_le_mul_of_nonneg_right hc1le (by positivity)
            _ = (1/(2*10^7 : ℝ)) * Real.sqrt 272 * |((m:ℝ)+1) - kstar|
                * (((m:ℝ)+1) + kstar) := by ring
    have hgoal : -(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
          / (((m:ℝ)+1) + kstar)
        = -(272 * (1/(2*10^7 : ℝ))^2 * (((m:ℝ)+1) - kstar)^2
          / (((m:ℝ)+1) + kstar)) / 4 := by ring
    rw [hgoal]
    linarith [hmin]
  have henv : E ≤ Real.exp 5 * Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
      * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
      * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
        / (((m:ℝ)+1) + kstar)) := by
    calc E ≤ Real.sqrt (B1 * B2) := hsqrtE
      _ = Real.sqrt B1 * Real.sqrt B2 := Real.sqrt_mul hB1 B2
      _ ≤ (Real.exp 5 * Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
            * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4)))
          * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
            / (((m:ℝ)+1) + kstar)) :=
          mul_le_mul hsqrtB1 hsqrtB2 (Real.sqrt_nonneg _)
            (le_trans (Real.sqrt_nonneg _) hsqrtB1)
      _ = Real.exp 5 * Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
            * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
            * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
              / (((m:ℝ)+1) + kstar)) := by ring
  have hfp := fpTerm_bound_explicit s m j l hm hsl
  have hc1eq : ((1/10^7 : ℝ)/2) = 1/(2*10^7) := by norm_num
  rw [hc1eq, ← hEdef] at hfp
  have hexp2 : Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
        * Real.exp (-(((l:ℝ) - s))/2000)
      ≤ Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : (1/(2*10^15) : ℝ) * ((l:ℝ) - s) + -(((l:ℝ) - s))/2000
        = -(1/(2*10^15)) * ((l:ℝ) - s) - (1/2000 - 1/10^15) * ((l:ℝ) - s) := by
      ring
    rw [heq]
    have hpos : (0:ℝ) ≤ (1/2000 - 1/10^15) * ((l:ℝ) - s) :=
      mul_nonneg (by norm_num) ht.le
    linarith
  have hm1 : ((m:ℝ) + 1) ≠ 0 := ne_of_gt hkpos
  calc fpTerm s (m + 1) j l
      ≤ (3 * 10^5 * 10^11) * E * Real.exp (-(((l:ℝ) - s))/2000)
        / ((m:ℝ) + 1) := hfp
    _ ≤ (3 * 10^5 * 10^11) * (Real.exp 5
          * Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
          * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
          * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
            / (((m:ℝ)+1) + kstar)))
        * Real.exp (-(((l:ℝ) - s))/2000) / ((m:ℝ) + 1) := by
        apply div_le_div_of_le hkpos
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_left henv (by norm_num)
    _ ≤ (3 * 10^5 * 10^11) * Real.exp 5
          * Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s))
          * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
          * (Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
              / (((m:ℝ)+1) + kstar)) / ((m:ℝ) + 1)) := by
        rw [div_le_iff₀ hkpos]
        have hch3 : 0 ≤ chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4)) :=
          Real.exp_nonneg _
        have hfactor : (0:ℝ) ≤ (3 * 10^5 * 10^11) * Real.exp 5
            * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
            * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
              / (((m:ℝ)+1) + kstar)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
            hch3) (Real.exp_nonneg _)
        calc (3 * 10^5 * 10^11) * (Real.exp 5
              * Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
              * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
              * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
                / (((m:ℝ)+1) + kstar)))
            * Real.exp (-(((l:ℝ) - s))/2000)
          = ((3 * 10^5 * 10^11) * Real.exp 5
              * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
              * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
                / (((m:ℝ)+1) + kstar)))
            * (Real.exp ((1/(2*10^15)) * ((l:ℝ) - s))
              * Real.exp (-(((l:ℝ) - s))/2000)) := by ring
          _ ≤ ((3 * 10^5 * 10^11) * Real.exp 5
              * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
              * Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
                / (((m:ℝ)+1) + kstar)))
            * Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s)) :=
            mul_le_mul_of_nonneg_left hexp2 hfactor
          _ = ((3 * 10^5 * 10^11) * Real.exp 5
              * Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s))
              * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4))
              * (Real.exp (-(68 * (1/(2*10^7 : ℝ))^2) * (((m:ℝ)+1) - kstar)^2
                  / (((m:ℝ)+1) + kstar)) / ((m:ℝ) + 1)))
            * ((m:ℝ) + 1) := by
              field_simp

set_option maxHeartbeats 800000 in
lemma fpTerm_sum_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s j l : ℕ, s < l →
      (∑' m : ℕ, if 1 ≤ m then fpTerm s (m + 1) j l else 0)
        ≤ C * Real.exp (-c * ((l : ℝ) - s)) / Real.sqrt (1 + s)
          * chernoffEnv (1 + s) (c * ((j : ℝ) - s / 4)) := by
  set c₁ : ℝ := 1/(2*10^7) with hc₁def
  have hc₁ : 0 < c₁ := by rw [hc₁def]; positivity
  set α : ℝ := 34 * c₁^2 / 3 with hαdef
  have hα : 0 < α := by rw [hαdef]; positivity
  obtain ⟨Cg, hCg, hgauss⟩ := gauss_sum_bound_uniform (20 * c₁^2) (by positivity)
  obtain ⟨K2, hK2, hK2le⟩ := sqrt_mul_exp_neg_le (β := α/34) (by positivity)
  set Kt : ℝ := Real.exp (-α/2) / (1 - Real.exp (-α/2)) with hKtdef
  have hexpα : Real.exp (-α/2) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [hα])
  have hKt : 0 < Kt := by
    rw [hKtdef]
    exact div_pos (Real.exp_pos _) (by linarith [hexpα])
  have htail_cong : ∀ m : ℕ, Real.exp (-α * ((m:ℝ)+1) / 2)
      = Real.exp (-α/2) * (Real.exp (-α/2))^m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have htail_sum : ∑' m : ℕ, Real.exp (-α * ((m:ℝ)+1) / 2) = Kt := by
    rw [tsum_congr htail_cong, tsum_mul_left,
      tsum_geometric_of_lt_one (Real.exp_nonneg _) hexpα, hKtdef,
      div_eq_mul_inv, div_eq_mul_inv]
  have htail_summable : Summable (fun m : ℕ => Real.exp (-α * ((m:ℝ)+1) / 2)) := by
    simp_rw [htail_cong]
    exact (summable_geometric_of_lt_one (Real.exp_nonneg _) hexpα).mul_left _
  have hCpos : 0 < (3 * 10^5 * 10^11) * Real.exp 5
      * (Cg * Real.sqrt 17 + (1/2) * K2 * Kt
        + Real.exp (2*α) * Kt * Real.sqrt 34) := by
    apply mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    apply add_pos (add_pos _ _) _
    · exact mul_pos hCg (Real.sqrt_pos.mpr (by norm_num))
    · exact mul_pos (mul_pos (by norm_num) hK2) hKt
    · exact mul_pos (mul_pos (Real.exp_pos _) hKt)
        (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨(3 * 10^5 * 10^11) * Real.exp 5
      * (Cg * Real.sqrt 17 + (1/2) * K2 * Kt
        + Real.exp (2*α) * Kt * Real.sqrt 34),
    1/(2*10^15), hCpos, by positivity, ?_⟩
  intro s j l hsl
  set kstar : ℝ := ((j:ℝ) + 4*(l:ℝ))/68 with hkstardef
  have hkstar0 : 0 ≤ kstar := by rw [hkstardef]; positivity
  have hkstar_ge : (1 + (s:ℝ))/34 ≤ kstar := by
    rw [hkstardef]
    have h1 : (s:ℝ) + 1 ≤ l := by
      have h : s + 1 ≤ l := hsl
      exact_mod_cast h
    have hj : (0:ℝ) ≤ j := by positivity
    linarith
  set g : ℕ → ℝ := fun m => Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
      / (((m:ℝ)+1) + kstar)) / ((m:ℝ)+1) with hgdef
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m =>
    div_nonneg (Real.exp_nonneg _) (by positivity)
  have hE_tail : ∀ m : ℕ, 2 * kstar < (m:ℝ)+1 →
      α * ((m:ℝ)+1)
        ≤ 68 * c₁^2 * (((m:ℝ)+1) - kstar)^2 / (((m:ℝ)+1) + kstar) := by
    intro m hm
    have hkpos : (0:ℝ) < (m:ℝ)+1 := by positivity
    have hden : (0:ℝ) < ((m:ℝ)+1) + kstar := by linarith [hkpos, hkstar0]
    rw [le_div_iff₀ hden]
    have hu : ((m:ℝ)+1)/2 < ((m:ℝ)+1) - kstar := by linarith
    have h1 : α * ((m:ℝ)+1) * (((m:ℝ)+1) + kstar)
        ≤ 17 * c₁^2 * ((m:ℝ)+1)^2 := by
      rw [hαdef]
      have hle : ((m:ℝ)+1) + kstar ≤ 3 * ((m:ℝ)+1) / 2 := by linarith
      have hcoef : (0:ℝ) ≤ 34 * c₁^2 / 3 * ((m:ℝ)+1) := by positivity
      calc 34 * c₁^2 / 3 * ((m:ℝ)+1) * (((m:ℝ)+1) + kstar)
          ≤ 34 * c₁^2 / 3 * ((m:ℝ)+1) * (3 * ((m:ℝ)+1) / 2) :=
            mul_le_mul_of_nonneg_left hle hcoef
        _ = 17 * c₁^2 * ((m:ℝ)+1)^2 := by ring
    have h2 : 17 * c₁^2 * ((m:ℝ)+1)^2
        ≤ 68 * c₁^2 * (((m:ℝ)+1) - kstar)^2 := by
      have hprod : (0:ℝ) < (2 * (((m:ℝ)+1) - kstar) - ((m:ℝ)+1))
          * (2 * (((m:ℝ)+1) - kstar) + ((m:ℝ)+1)) :=
        mul_pos (by linarith) (by linarith [hkpos, hkstar0])
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 17 * c₁^2 by positivity) hprod.le]
    exact le_trans h1 h2
  have hg_le_majorant : ∀ m : ℕ, g m
      ≤ Real.exp (α * kstar) * Real.exp (-α * ((m:ℝ)+1) / 2) := by
    intro m
    have hkpos : (0:ℝ) < (m:ℝ)+1 := by positivity
    have hE : α * ((m:ℝ)+1) / 2 - α * kstar
        ≤ 68 * c₁^2 * (((m:ℝ)+1) - kstar)^2 / (((m:ℝ)+1) + kstar) := by
      by_cases hm : 2 * kstar < (m:ℝ)+1
      · have h := hE_tail m hm
        nlinarith [h, mul_nonneg hα.le hkstar0, mul_pos hα hkpos]
      · push_neg at hm
        have hnn : (0:ℝ) ≤ 68 * c₁^2 * (((m:ℝ)+1) - kstar)^2
            / (((m:ℝ)+1) + kstar) := by positivity
        have hle : α * ((m:ℝ)+1) ≤ α * (2 * kstar) :=
          mul_le_mul_of_nonneg_left hm hα.le
        linarith [hnn, hle]
    show Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
          / (((m:ℝ)+1) + kstar)) / ((m:ℝ)+1)
        ≤ Real.exp (α * kstar) * Real.exp (-α * ((m:ℝ)+1) / 2)
    calc Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
            / (((m:ℝ)+1) + kstar)) / ((m:ℝ)+1)
        ≤ Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
            / (((m:ℝ)+1) + kstar)) / 1 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) one_pos (by
            have h0 : (0:ℝ) ≤ m := by positivity
            linarith)
      _ = Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
            / (((m:ℝ)+1) + kstar)) := div_one _
      _ ≤ Real.exp (α * kstar) * Real.exp (-α * ((m:ℝ)+1) / 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have heq : -(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
                / (((m:ℝ)+1) + kstar)
              = -(68 * c₁^2 * (((m:ℝ)+1) - kstar)^2
                / (((m:ℝ)+1) + kstar)) := by ring
          rw [heq]
          linarith [hE]
  have hg_summable : Summable (fun m : ℕ => if 1 ≤ m then g m else 0) := by
    apply Summable.of_nonneg_of_le _ _
      (htail_summable.mul_left (Real.exp (α * kstar)))
    · intro m
      split_ifs
      · exact hg_nonneg m
      · exact le_refl 0
    · intro m
      split_ifs with hm
      · exact hg_le_majorant m
      · exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hexp_kstar : Real.exp (-α * kstar)
      ≤ K2 / Real.sqrt (1 + (s:ℝ)) := by
    have h1 : Real.exp (-α * kstar)
        ≤ Real.exp (-(α/34) * (1 + (s:ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hle := mul_le_mul_of_nonneg_left hkstar_ge hα.le
      linarith [hle]
    refine le_trans h1 ?_
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < 1 + (s:ℝ)))]
    have h2 := hK2le (1 + (s:ℝ)) (by positivity)
    calc Real.exp (-(α/34) * (1 + (s:ℝ))) * Real.sqrt (1 + (s:ℝ))
        = Real.sqrt (1 + (s:ℝ)) * Real.exp (-(α/34) * (1 + (s:ℝ))) := by ring
      _ ≤ K2 := h2
  have hsum_g : (∑' m : ℕ, if 1 ≤ m then g m else 0)
      ≤ (Cg * Real.sqrt 17 + (1/2) * K2 * Kt
          + Real.exp (2*α) * Kt * Real.sqrt 34)
        / Real.sqrt (1 + (s:ℝ)) := by
    by_cases hk2 : 2 ≤ kstar
    · set n : ℕ := ⌈2 * kstar⌉₊ with hndef
      have hn_ge : 2 * kstar ≤ (n:ℝ) := Nat.le_ceil _
      have hn_lt : (n:ℝ) < 2 * kstar + 1 :=
        Nat.ceil_lt_add_one (by linarith [hkstar0])
      have hn1 : 1 ≤ n := by
        have h : (4:ℝ) ≤ n := by linarith [hn_ge, hk2]
        have h4 : 4 ≤ n := by exact_mod_cast h
        omega
      have hnR : (0:ℝ) < n := by
        have h : (1:ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have ha1 : (n:ℝ)/8 ≤ kstar - 1 := by linarith [hn_lt, hk2]
      have ha2 : kstar - 1 ≤ (n:ℝ)/2 := by linarith [hn_ge]
      have hgauss_nn : ∀ m : ℕ, 0 ≤ gaussTerm n (kstar - 1) (20 * c₁^2) m := by
        intro m
        unfold gaussTerm
        exact div_nonneg (Real.exp_nonneg _) (by positivity)
      have hpoint : ∀ m : ℕ, (if 1 ≤ m then g m else 0)
          ≤ gaussTerm n (kstar - 1) (20 * c₁^2) m
            + (1/2) * Real.exp (-α * kstar)
              * Real.exp (-α * ((m:ℝ)+1) / 2) := by
        intro m
        by_cases hm : 1 ≤ m
        · rw [if_pos hm]
          by_cases hcent : (m:ℝ)+1 ≤ 2 * kstar
          · have hgauss_term : g m ≤ gaussTerm n (kstar - 1) (20 * c₁^2) m := by
              unfold gaussTerm
              show Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
                    / (((m:ℝ)+1) + kstar)) / ((m:ℝ)+1)
                  ≤ Real.exp (-(20 * c₁^2)
                    * (((m:ℝ) - (kstar - 1))^2 / (n:ℝ))) / ((m:ℝ)+1)
              apply div_le_div_of_le (by positivity)
              have hfrac : (20 * c₁^2) / (n:ℝ)
                  ≤ (68 * c₁^2) / (((m:ℝ)+1) + kstar) := by
                rw [div_le_div_iff₀ hnR (by
                  have hkpos : (0:ℝ) < (m:ℝ)+1 := by positivity
                  linarith [hkstar0])]
                have hle : 20 * (((m:ℝ)+1) + kstar) ≤ 68 * (n:ℝ) := by
                  linarith [hcent, hn_ge, hkstar0]
                nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg c₁)]
              have heq1 : -(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
                    / (((m:ℝ)+1) + kstar)
                  = -((68 * c₁^2) / (((m:ℝ)+1) + kstar))
                    * (((m:ℝ)+1) - kstar)^2 := by ring
              have heq2 : -(20 * c₁^2) * (((m:ℝ) - (kstar - 1))^2 / (n:ℝ))
                  = -((20 * c₁^2) / (n:ℝ)) * (((m:ℝ)+1) - kstar)^2 := by ring
              rw [heq1, heq2]
              apply Real.exp_le_exp.mpr
              have hmul := mul_le_mul_of_nonneg_right hfrac
                (sq_nonneg (((m:ℝ)+1) - kstar))
              linarith [hmul]
            calc g m ≤ gaussTerm n (kstar - 1) (20 * c₁^2) m := hgauss_term
              _ ≤ gaussTerm n (kstar - 1) (20 * c₁^2) m
                  + (1/2) * Real.exp (-α * kstar)
                    * Real.exp (-α * ((m:ℝ)+1) / 2) :=
                  le_add_of_nonneg_right (by positivity)
          · push_neg at hcent
            have htail_term : g m ≤ (1/2) * Real.exp (-α * kstar)
                * Real.exp (-α * ((m:ℝ)+1) / 2) := by
              have hE := hE_tail m hcent
              have hk2m : (2:ℝ) ≤ (m:ℝ)+1 := by
                have h : (1:ℝ) ≤ m := by exact_mod_cast hm
                linarith
              show Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
                    / (((m:ℝ)+1) + kstar)) / ((m:ℝ)+1)
                  ≤ (1/2) * Real.exp (-α * kstar)
                    * Real.exp (-α * ((m:ℝ)+1) / 2)
              calc Real.exp (-(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
                      / (((m:ℝ)+1) + kstar)) / ((m:ℝ)+1)
                  ≤ Real.exp (-α * kstar - α * ((m:ℝ)+1) / 2) / 2 := by
                    refine le_trans (b := Real.exp (-α * kstar
                        - α * ((m:ℝ)+1) / 2) / ((m:ℝ)+1)) ?_ ?_
                    · apply div_le_div_of_le (by positivity)
                      apply Real.exp_le_exp.mpr
                      have heq : -(68 * c₁^2) * (((m:ℝ)+1) - kstar)^2
                            / (((m:ℝ)+1) + kstar)
                          = -(68 * c₁^2 * (((m:ℝ)+1) - kstar)^2
                            / (((m:ℝ)+1) + kstar)) := by ring
                      rw [heq]
                      have hkpos : (0:ℝ) < (m:ℝ)+1 := by positivity
                      nlinarith [hE, mul_nonneg hα.le hkstar0,
                        mul_pos hα hkpos]
                    · exact div_le_div_of_nonneg_left (Real.exp_nonneg _)
                        (by norm_num) hk2m
                _ = (1/2) * Real.exp (-α * kstar)
                    * Real.exp (-α * ((m:ℝ)+1) / 2) := by
                    have hsplit : (-α * kstar - α * ((m:ℝ)+1) / 2)
                        = (-α * kstar) + (-α * ((m:ℝ)+1) / 2) := by ring
                    rw [hsplit, Real.exp_add]
                    ring
            calc g m ≤ (1/2) * Real.exp (-α * kstar)
                  * Real.exp (-α * ((m:ℝ)+1) / 2) := htail_term
              _ ≤ gaussTerm n (kstar - 1) (20 * c₁^2) m
                  + (1/2) * Real.exp (-α * kstar)
                    * Real.exp (-α * ((m:ℝ)+1) / 2) :=
                  le_add_of_nonneg_left (hgauss_nn m)
        · rw [if_neg hm]
          exact add_nonneg (hgauss_nn m) (by positivity)
      have hsum_le : (∑' m : ℕ, if 1 ≤ m then g m else 0)
          ≤ Cg / Real.sqrt (n:ℝ) + (1/2) * Real.exp (-α * kstar) * Kt := by
        calc (∑' m : ℕ, if 1 ≤ m then g m else 0)
            ≤ ∑' m : ℕ, (gaussTerm n (kstar - 1) (20 * c₁^2) m
                + (1/2) * Real.exp (-α * kstar)
                  * Real.exp (-α * ((m:ℝ)+1) / 2)) :=
              Summable.tsum_le_tsum hpoint hg_summable
                ((summable_gaussTerm hn1 _ _ (by positivity)).add
                  (htail_summable.mul_left _))
          _ = (∑' m : ℕ, gaussTerm n (kstar - 1) (20 * c₁^2) m)
              + (1/2) * Real.exp (-α * kstar) * Kt := by
              rw [Summable.tsum_add (summable_gaussTerm hn1 _ _ (by positivity))
                (htail_summable.mul_left _), tsum_mul_left, htail_sum]
          _ ≤ Cg / Real.sqrt (n:ℝ)
              + (1/2) * Real.exp (-α * kstar) * Kt := by
              have h := hgauss n (kstar - 1) hn1 ha1 ha2
              linarith [h]
      have hCg_bound : Cg / Real.sqrt (n:ℝ)
          ≤ Cg * Real.sqrt 17 / Real.sqrt (1 + (s:ℝ)) := by
        have hn_ge2 : (1 + (s:ℝ))/17 ≤ (n:ℝ) := by
          linarith [hn_ge, hkstar_ge]
        have hsqrt_le : Real.sqrt (1 + (s:ℝ)) / Real.sqrt 17
            ≤ Real.sqrt (n:ℝ) := by
          rw [← Real.sqrt_div (by positivity : (0:ℝ) ≤ 1 + (s:ℝ))]
          exact Real.sqrt_le_sqrt hn_ge2
        calc Cg / Real.sqrt (n:ℝ)
            ≤ Cg / (Real.sqrt (1 + (s:ℝ)) / Real.sqrt 17) :=
              div_le_div_of_nonneg_left hCg.le
                (by positivity : (0:ℝ)
                  < Real.sqrt (1 + (s:ℝ)) / Real.sqrt 17) hsqrt_le
          _ = Cg * Real.sqrt 17 / Real.sqrt (1 + (s:ℝ)) := by
              rw [div_div_eq_mul_div]
      have htail_bound : (1/2) * Real.exp (-α * kstar) * Kt
          ≤ (1/2) * K2 * Kt / Real.sqrt (1 + (s:ℝ)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr
          (by positivity : (0:ℝ) < 1 + (s:ℝ)))]
        calc (1/2) * Real.exp (-α * kstar) * Kt * Real.sqrt (1 + (s:ℝ))
            = ((1/2) * Kt)
              * (Real.exp (-α * kstar) * Real.sqrt (1 + (s:ℝ))) := by ring
          _ ≤ ((1/2) * Kt) * K2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← le_div_iff₀ (Real.sqrt_pos.mpr
                (by positivity : (0:ℝ) < 1 + (s:ℝ)))]
              exact hexp_kstar
          _ = (1/2) * K2 * Kt := by ring
      calc (∑' m : ℕ, if 1 ≤ m then g m else 0)
          ≤ Cg / Real.sqrt (n:ℝ) + (1/2) * Real.exp (-α * kstar) * Kt :=
            hsum_le
        _ ≤ Cg * Real.sqrt 17 / Real.sqrt (1 + (s:ℝ))
            + (1/2) * K2 * Kt / Real.sqrt (1 + (s:ℝ)) :=
            add_le_add hCg_bound htail_bound
        _ ≤ (Cg * Real.sqrt 17 + (1/2) * K2 * Kt
            + Real.exp (2*α) * Kt * Real.sqrt 34)
            / Real.sqrt (1 + (s:ℝ)) := by
            rw [add_div, add_div]
            have hnn : (0:ℝ) ≤ Real.exp (2*α) * Kt * Real.sqrt 34
                / Real.sqrt (1 + (s:ℝ)) := by positivity
            linarith [hnn]
    · push_neg at hk2
      have hs34 : (1:ℝ) + s ≤ 34 := by
        have h1 : (j:ℝ) + 4*(l:ℝ) < 136 := by
          have h := hk2
          rw [hkstardef] at h
          linarith [h]
        have hj : (0:ℝ) ≤ j := by positivity
        have h2 : (s:ℝ) + 1 ≤ l := by
          have h : s + 1 ≤ l := hsl
          exact_mod_cast h
        linarith
      have hsum_le : (∑' m : ℕ, if 1 ≤ m then g m else 0)
          ≤ Real.exp (2*α) * Kt := by
        calc (∑' m : ℕ, if 1 ≤ m then g m else 0)
            ≤ ∑' m : ℕ, Real.exp (2*α) * Real.exp (-α * ((m:ℝ)+1) / 2) := by
              apply Summable.tsum_le_tsum _ hg_summable
                (htail_summable.mul_left _)
              intro m
              split_ifs with hm
              · refine le_trans (hg_le_majorant m) ?_
                apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
                apply Real.exp_le_exp.mpr
                have hle := mul_le_mul_of_nonneg_left hk2.le hα.le
                linarith [hle]
              · exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (2*α) * Kt := by
              rw [tsum_mul_left, htail_sum]
      calc (∑' m : ℕ, if 1 ≤ m then g m else 0)
          ≤ Real.exp (2*α) * Kt := hsum_le
        _ ≤ Real.exp (2*α) * Kt * Real.sqrt 34
            / Real.sqrt (1 + (s:ℝ)) := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr
              (by positivity : (0:ℝ) < 1 + (s:ℝ)))]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs34)
              (mul_nonneg (Real.exp_nonneg _) hKt.le)
        _ ≤ (Cg * Real.sqrt 17 + (1/2) * K2 * Kt
            + Real.exp (2*α) * Kt * Real.sqrt 34)
            / Real.sqrt (1 + (s:ℝ)) := by
            rw [add_div, add_div]
            have hnn1 : (0:ℝ) ≤ Cg * Real.sqrt 17
                / Real.sqrt (1 + (s:ℝ)) := by positivity
            have hnn2 : (0:ℝ) ≤ (1/2) * K2 * Kt
                / Real.sqrt (1 + (s:ℝ)) := by positivity
            linarith [hnn1, hnn2]
  set P : ℝ := (3 * 10^5 * 10^11) * Real.exp 5
    * Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s))
    * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4)) with hPdef
  have hP : 0 ≤ P := by
    rw [hPdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hpoint2 : ∀ m : ℕ, (if 1 ≤ m then fpTerm s (m + 1) j l else 0)
      ≤ P * (if 1 ≤ m then g m else 0) := by
    intro m
    by_cases hm : 1 ≤ m
    · rw [if_pos hm, if_pos hm]
      have h := fpTerm_term_bound (j := j) hsl hm
      rw [← hc₁def, ← hkstardef] at h
      refine le_trans h (le_of_eq ?_)
      rw [hPdef]
    · rw [if_neg hm, if_neg hm, mul_zero]
  have hf_summable : Summable
      (fun m : ℕ => if 1 ≤ m then fpTerm s (m + 1) j l else 0) := by
    apply Summable.of_nonneg_of_le _ _ (hg_summable.mul_left P)
    · intro m
      split_ifs
      · exact fpTerm_nonneg s (m+1) j l
      · exact le_refl 0
    · intro m
      exact hpoint2 m
  calc (∑' m : ℕ, if 1 ≤ m then fpTerm s (m + 1) j l else 0)
      ≤ ∑' m : ℕ, P * (if 1 ≤ m then g m else 0) :=
        Summable.tsum_le_tsum hpoint2 hf_summable (hg_summable.mul_left P)
    _ = P * (∑' m : ℕ, if 1 ≤ m then g m else 0) := tsum_mul_left
    _ ≤ P * ((Cg * Real.sqrt 17 + (1/2) * K2 * Kt
          + Real.exp (2*α) * Kt * Real.sqrt 34)
          / Real.sqrt (1 + (s:ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_g hP
    _ = ((3 * 10^5 * 10^11) * Real.exp 5
          * (Cg * Real.sqrt 17 + (1/2) * K2 * Kt
            + Real.exp (2*α) * Kt * Real.sqrt 34))
        * Real.exp (-(1/(2*10^15)) * ((l:ℝ) - s))
        / Real.sqrt (1 + (s:ℝ))
        * chernoffEnv (1 + s) ((1/(2*10^15)) * ((j:ℝ) - s/4)) := by
        rw [hPdef]
        have hsqrt_ne : Real.sqrt (1 + (s:ℝ)) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (by positivity)
        field_simp

lemma fpTerm_eq_zero_of_lt (s k j l : ℕ) (hjk : j < k) : fpTerm s k j l = 0 := by
  unfold fpTerm
  have h0 : ∀ vs : List (ℕ × ℕ),
      (if vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l ∧ vs.sum = (j, l)
        then ((vs.map (fun v => holdProb v.1 v.2)).prod) else 0) = 0 := by
    intro vs
    by_cases hc : vs.length = k ∧ (∀ i, i < k → (vs.take i).sum.2 ≤ s) ∧ s < l
        ∧ vs.sum = (j, l)
    · rw [if_pos hc]
      have hex : ∃ v ∈ vs, v.1 = 0 := by
        by_contra hcon
        push_neg at hcon
        have hge : ∀ v ∈ vs, 1 ≤ v.1 := fun v hv => Nat.pos_of_ne_zero (hcon v hv)
        have hle := length_le_sum_fst hge
        rw [hc.1, hc.2.2.2] at hle
        change k ≤ j at hle
        omega
      obtain ⟨v, hv, hv1⟩ := hex
      apply List.prod_eq_zero
      rw [List.mem_map]
      exact ⟨v, hv, by rw [hv1]; exact holdProb_zero_left v.2⟩
    · rw [if_neg hc]
  rw [tsum_congr h0]
  exact tsum_zero

lemma summable_fpTerm_k (s j l : ℕ) : Summable (fun k => fpTerm s k j l) := by
  apply summable_of_ne_finset_zero (s := Finset.range (j + 1))
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  exact fpTerm_eq_zero_of_lt s k j l (by omega)

lemma fpTerm_tsum_split (s j l : ℕ) :
    (∑' k, fpTerm s k j l) = fpTerm s 0 j l + fpTerm s 1 j l
      + (∑' m : ℕ, if 1 ≤ m then fpTerm s (m + 1) j l else 0) := by
  have hsumm := summable_fpTerm_k s j l
  have hg : Summable (fun m : ℕ => if 1 ≤ m then fpTerm s (m + 1) j l else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range (j + 1))
    intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    by_cases h1 : 1 ≤ m
    · rw [if_pos h1]
      exact fpTerm_eq_zero_of_lt s (m + 1) j l (by omega)
    · rw [if_neg h1]
  have hsplit : (∑' k, fpTerm s k j l)
      = (∑ i ∈ Finset.range 2, fpTerm s i j l) + ∑' i, fpTerm s (i + 2) j l :=
    (hsumm.sum_add_tsum_nat_add 2).symm
  have hgsplit : (∑' m : ℕ, if 1 ≤ m then fpTerm s (m + 1) j l else 0)
      = (∑ i ∈ Finset.range 1, if 1 ≤ i then fpTerm s (i + 1) j l else 0)
        + ∑' i, (if 1 ≤ i + 1 then fpTerm s (i + 1 + 1) j l else 0) :=
    (hg.sum_add_tsum_nat_add 1).symm
  rw [hsplit, hgsplit]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [if_neg (by omega : ¬ (1 : ℕ) ≤ 0), zero_add]
  congr 1

lemma chernoffEnv_mono_rate {n c c' δ : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hcc : c ≤ c') :
    chernoffEnv n (c' * δ) ≤ chernoffEnv n (c * δ) := by
  have hc' : 0 ≤ c' := le_trans hc hcc
  unfold chernoffEnv
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply min_le_min
  · have hsq : (c * δ) ^ 2 ≤ (c' * δ) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcc 2) (sq_nonneg δ)
    have hninv : (0 : ℝ) ≤ n⁻¹ := inv_nonneg.mpr hn.le
    calc (c * δ) ^ 2 / n = (c * δ) ^ 2 * n⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (c' * δ) ^ 2 * n⁻¹ := mul_le_mul_of_nonneg_right hsq hninv
      _ = (c' * δ) ^ 2 / n := by rw [div_eq_mul_inv]
  · rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hc']
    exact mul_le_mul_of_nonneg_right hcc (abs_nonneg δ)

lemma bound_mono_rate {C c c' t δ : ℝ} {s : ℕ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hcc : c ≤ c')
    (ht : 0 ≤ t) :
    C * Real.exp (-c' * t) / Real.sqrt (1 + (s : ℝ)) * chernoffEnv (1 + (s : ℝ)) (c' * δ)
      ≤ C * Real.exp (-c * t) / Real.sqrt (1 + (s : ℝ))
        * chernoffEnv (1 + (s : ℝ)) (c * δ) := by
  have henv : chernoffEnv (1 + (s : ℝ)) (c' * δ) ≤ chernoffEnv (1 + (s : ℝ)) (c * δ) :=
    chernoffEnv_mono_rate (by positivity) hc hcc
  have hexp : Real.exp (-c' * t) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr
    have h : c * t ≤ c' * t := mul_le_mul_of_nonneg_right hcc ht
    linarith
  have henvnn' : 0 ≤ chernoffEnv (1 + (s : ℝ)) (c' * δ) := by
    unfold chernoffEnv; positivity
  have hfrac : C * Real.exp (-c' * t) / Real.sqrt (1 + (s : ℝ))
      ≤ C * Real.exp (-c * t) / Real.sqrt (1 + (s : ℝ)) := by
    have hsqrtinv : (0 : ℝ) ≤ (Real.sqrt (1 + (s : ℝ)))⁻¹ := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC) hsqrtinv
  calc C * Real.exp (-c' * t) / Real.sqrt (1 + (s : ℝ)) * chernoffEnv (1 + (s : ℝ)) (c' * δ)
      ≤ C * Real.exp (-c * t) / Real.sqrt (1 + (s : ℝ))
          * chernoffEnv (1 + (s : ℝ)) (c' * δ) :=
        mul_le_mul_of_nonneg_right hfrac henvnn'
    _ ≤ C * Real.exp (-c * t) / Real.sqrt (1 + (s : ℝ))
          * chernoffEnv (1 + (s : ℝ)) (c * δ) := by
        apply mul_le_mul_of_nonneg_left henv
        positivity

/-- Lemma 7.7 (distribution of first passage location): the first-passage
location is roughly uniform in a `(1+s)^{1/2}`-wide band around
`(s/4, s)`, with an exponential tail in `l - s`. (7.31) -/
theorem lemma_7_7 :
    ∃ C : ℝ, ∃ c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℕ, ∀ j l : ℕ, s < l →
      firstPassProb s j l ≤
        C * Real.exp (-c * ((l : ℝ) - s)) / Real.sqrt (1 + s) *
          chernoffEnv (1 + s) (c * ((j : ℝ) - s / 4)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := fpTerm_one_bound
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := fpTerm_sum_bound
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  intro s j l hsl
  rw [firstPassProbFixed_eq_tsum_fpTerm, fpTerm_tsum_split, fpTerm_zero s j l hsl,
    zero_add]
  have ht0 : (0 : ℝ) ≤ (l : ℝ) - s := by
    have h : (s : ℝ) ≤ l := by exact_mod_cast hsl.le
    linarith
  have hm1 := bound_mono_rate (C := C₁) (c := min c₁ c₂) (c' := c₁)
    (t := (l : ℝ) - s) (δ := (j : ℝ) - s / 4) (s := s)
    hC₁.le (lt_min hc₁ hc₂).le (min_le_left _ _) ht0
  have hm2 := bound_mono_rate (C := C₂) (c := min c₁ c₂) (c' := c₂)
    (t := (l : ℝ) - s) (δ := (j : ℝ) - s / 4) (s := s)
    hC₂.le (lt_min hc₁ hc₂).le (min_le_right _ _) ht0
  have hsum : fpTerm s 1 j l + (∑' m : ℕ, if 1 ≤ m then fpTerm s (m + 1) j l else 0)
      ≤ C₁ * Real.exp (-(min c₁ c₂) * ((l : ℝ) - s)) / Real.sqrt (1 + (s : ℝ))
          * chernoffEnv (1 + (s : ℝ)) (min c₁ c₂ * ((j : ℝ) - s / 4))
        + C₂ * Real.exp (-(min c₁ c₂) * ((l : ℝ) - s)) / Real.sqrt (1 + (s : ℝ))
          * chernoffEnv (1 + (s : ℝ)) (min c₁ c₂ * ((j : ℝ) - s / 4)) :=
    add_le_add (le_trans (h1 s j l hsl) hm1) (le_trans (h2 s j l hsl) hm2)
  refine le_trans hsum (le_of_eq ?_)
  ring

/-! ### Helpers for `Q_recursion` (path algebra, tsum-over-lists
summability, first-step decomposition; proved 2026-12-06 under approved
Option A — see `whiteGain`/`Q` and ~/workspace/q-recursion-audit.md) -/

/-- `scanl` with a general accumulator is the zero-accumulator `scanl`
shifted by the accumulator. -/
lemma scanl_add_map (a : ℕ × ℕ) (vs : List (ℕ × ℕ)) :
    vs.scanl (fun acc v => (acc.1 + v.1, acc.2 + v.2)) a =
      (vs.scanl (fun acc v => (acc.1 + v.1, acc.2 + v.2)) (0, 0)).map
        (fun p => (a.1 + p.1, a.2 + p.2)) := by
  induction vs generalizing a with
  | nil => simp
  | cons w ws ih =>
    have h1 := ih (a := (a.1 + w.1, a.2 + w.2))
    have h2 := ih (a := (w.1, w.2))
    simp [List.scanl_cons, h1, h2, List.map_map, add_assoc]

lemma pathPoints_nil (j : ℕ) (l : ℤ) : pathPoints j l [] = [] := by
  simp [pathPoints]

lemma pathPoints_length (j : ℕ) (l : ℤ) (vs : List (ℕ × ℕ)) :
    (pathPoints j l vs).length = vs.length := by
  simp [pathPoints]

lemma pathPoints_cons (j : ℕ) (l : ℤ) (v : ℕ × ℕ) (ws : List (ℕ × ℕ)) :
    pathPoints j l (v :: ws) =
      (j + v.1, l + (v.2 : ℤ)) :: pathPoints (j + v.1) (l + (v.2 : ℤ)) ws := by
  have hscan : ws.scanl (fun acc v => (acc.1 + v.1, acc.2 + v.2)) (0, 0) =
      (0, 0) :: (ws.scanl (fun acc v => (acc.1 + v.1, acc.2 + v.2)) (0, 0)).tail := by
    cases ws with
    | nil => rfl
    | cons w ws' => simp [List.scanl_cons]
  have hfun : ((fun p : ℕ × ℕ => (j + p.1, l + (p.2 : ℤ))) ∘
        (fun p : ℕ × ℕ => (v.1 + p.1, v.2 + p.2))) =
      (fun p : ℕ × ℕ => (j + v.1 + p.1, l + (v.2 : ℤ) + (p.2 : ℤ))) := by
    funext p
    simp only [Function.comp_apply]
    apply Prod.ext <;> simp <;> omega
  unfold pathPoints
  simp only [List.scanl_cons, List.tail_cons]
  rw [show ((0 : ℕ) + v.1, (0 : ℕ) + v.2) = (v.1, v.2) from by simp,
    scanl_add_map (v.1, v.2) ws, List.map_map, hfun, hscan]
  simp

/-- The `dropLast` gain product over a cons path splits off the first
point's gain (unless the path is a singleton, when it is `1`). -/
lemma pathPoints_dropLast_prod_cons (g : ℕ × ℤ → ℝ) (j : ℕ) (l : ℤ)
    (v : ℕ × ℕ) (ws : List (ℕ × ℕ)) :
    ((pathPoints j l (v :: ws)).dropLast.map g).prod =
      if ws = [] then 1
      else g (j + v.1, l + (v.2 : ℤ)) *
        ((pathPoints (j + v.1) (l + (v.2 : ℤ)) ws).dropLast.map g).prod := by
  rw [pathPoints_cons]
  cases ws with
  | nil => simp [pathPoints_nil]
  | cons w ws' =>
    rw [pathPoints_cons]
    simp [List.dropLast_cons_cons]

/-- First coordinates of path points do not depend on the starting
second coordinate. -/
lemma pathPoints_map_fst (j : ℕ) (l : ℤ) (vs : List (ℕ × ℕ)) :
    (pathPoints j l vs).map Prod.fst = (pathPoints j 0 vs).map Prod.fst := by
  simp [pathPoints, List.map_map, Function.comp_def]

/-- `exitsAtEnd` depends only on first coordinates. -/
lemma exitsAtEnd_fst (n j : ℕ) (vs : List (ℕ × ℕ)) :
    exitsAtEnd n j vs ↔
      (∀ x ∈ ((pathPoints j 0 vs).map Prod.fst).dropLast, x ≤ n / 2) ∧
        ∃ x, ((pathPoints j 0 vs).map Prod.fst).getLast? = some x ∧
          n / 2 < x := by
  unfold exitsAtEnd
  rw [← List.map_dropLast, List.getLast?_map]
  constructor
  · rintro ⟨h1, p, hp, h2⟩
    refine ⟨fun x hx => ?_, p.1, by rw [hp]; rfl, h2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact h1 q hq
  · rintro ⟨h1, x, hx, h2⟩
    obtain ⟨p, hp, rfl⟩ : ∃ p, (pathPoints j 0 vs).getLast? = some p ∧
        p.1 = x := by
      cases hgl : (pathPoints j 0 vs).getLast? with
      | none => simp [hgl] at hx
      | some p => exact ⟨p, rfl, by simpa [hgl] using hx⟩
    exact ⟨fun q hq => h1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩), p, hp, h2⟩

lemma exitsAtEnd_ne_nil {n j : ℕ} {vs : List (ℕ × ℕ)}
    (h : exitsAtEnd n j vs) : vs ≠ [] := by
  rintro rfl
  obtain ⟨-, p, hp, -⟩ := h
  simp [pathPoints_nil] at hp

/-- First-step characterization of exit-truncated paths: either the
first step already exits (singleton path), or it stays in the strip
and the tail is exit-truncated from the shifted start. -/
lemma exitsAtEnd_cons (n j : ℕ) (v : ℕ × ℕ) (ws : List (ℕ × ℕ)) :
    exitsAtEnd n j (v :: ws) ↔
      (n / 2 < j + v.1 ∧ ws = []) ∨
        (j + v.1 ≤ n / 2 ∧ exitsAtEnd n (j + v.1) ws) := by
  have hL : (pathPoints j 0 (v :: ws)).map Prod.fst =
      (j + v.1) :: (pathPoints (j + v.1) 0 ws).map Prod.fst := by
    rw [pathPoints_cons, List.map_cons, pathPoints_map_fst]
  rw [exitsAtEnd_fst, hL]
  cases ws with
  | nil =>
    have hne : ¬ exitsAtEnd n (j + v.1) [] :=
      fun h => exitsAtEnd_ne_nil h rfl
    simp [pathPoints_nil, hne]
  | cons w ws' =>
    have hL2 : (pathPoints (j + v.1) 0 (w :: ws')).map Prod.fst =
        (j + v.1 + w.1) :: (pathPoints (j + v.1 + w.1) 0 ws').map Prod.fst := by
      rw [pathPoints_cons, List.map_cons, pathPoints_map_fst]
    rw [exitsAtEnd_fst, hL2]
    simp only [List.dropLast_cons_cons, List.getLast?_cons_cons,
      List.forall_mem_cons, reduceCtorEq, and_false, false_or]
    tauto

/-- Exit-truncated paths on the `holdProb` support (`v.1 ≥ 1`) have
bounded length. -/
lemma exitsAtEnd_length_le (n : ℕ) : ∀ (j : ℕ) (vs : List (ℕ × ℕ)),
    exitsAtEnd n j vs → (∀ v ∈ vs, 1 ≤ v.1) →
      vs.length ≤ n / 2 - j + 1 := by
  intro j vs
  induction vs generalizing j with
  | nil =>
    intro h _
    exact (exitsAtEnd_ne_nil h rfl).elim
  | cons v ws ih =>
    intro h h1
    rw [exitsAtEnd_cons] at h
    have hv : 1 ≤ v.1 := h1 v List.mem_cons_self
    have hws : ∀ u ∈ ws, 1 ≤ u.1 :=
      fun u hu => h1 u (List.mem_cons_of_mem v hu)
    cases h with
    | inl h =>
      obtain ⟨-, rfl⟩ := h
      simp only [List.length_cons, List.length_nil]
      omega
    | inr h =>
      obtain ⟨hj, hex⟩ := h
      have hlen := ih (j + v.1) hex hws
      simp only [List.length_cons]
      omega

/-- Lists of pairs split as `[]` or `v :: ws`. -/
def listPairConsEquiv : List (ℕ × ℕ) ≃ Unit ⊕ (ℕ × ℕ) × List (ℕ × ℕ) where
  toFun vs := match vs with
    | [] => Sum.inl ()
    | v :: ws => Sum.inr (v, ws)
  invFun x := match x with
    | Sum.inl _ => []
    | Sum.inr p => p.1 :: p.2
  left_inv vs := by cases vs <;> rfl
  right_inv x := by cases x with
    | inl u => cases u; rfl
    | inr p => rfl

lemma summable_cons_pair {f : List (ℕ × ℕ) → ℝ} (hf : Summable f) :
    Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => f (p.1 :: p.2)) := by
  have h := (Equiv.summable_iff listPairConsEquiv.symm).mpr hf
  have h2 := h.comp_injective Sum.inr_injective
  exact h2

lemma tsum_cons_pair_all {f : List (ℕ × ℕ) → ℝ} (hf : Summable f) :
    (∑' vs : List (ℕ × ℕ), f vs)
      = f [] + ∑' v : ℕ × ℕ, ∑' ws : List (ℕ × ℕ), f (v :: ws) := by
  have h := (Equiv.summable_iff listPairConsEquiv.symm).mpr hf
  have h1 : Summable ((f ∘ listPairConsEquiv.symm) ∘ Sum.inl) :=
    h.comp_injective Sum.inl_injective
  have h2 : Summable ((f ∘ listPairConsEquiv.symm) ∘ Sum.inr) :=
    h.comp_injective Sum.inr_injective
  rw [← Equiv.tsum_eq listPairConsEquiv.symm f]
  change (∑' c, (f ∘ listPairConsEquiv.symm) c) = _
  rw [Summable.tsum_sum h1 h2]
  simp only [Function.comp_apply, listPairConsEquiv, Equiv.coe_fn_symm_mk]
  simp only [tsum_const, Nat.card_eq_fintype_card, Fintype.card_unit, one_smul]
  congr 1
  exact (summable_cons_pair hf).tsum_prod' (fun v =>
    (summable_cons_pair hf).comp_injective
      (fun a b h => by injection h))

lemma summable_of_cons_pair {f : List (ℕ × ℕ) → ℝ}
    (h : Summable (fun p : (ℕ × ℕ) × List (ℕ × ℕ) => f (p.1 :: p.2))) :
    Summable f := by
  refine (Equiv.summable_iff listPairConsEquiv.symm).mp ?_
  refine Summable.sum (f := f ∘ listPairConsEquiv.symm) ?_ ?_
  · exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)
  · exact h

lemma holdProb_list_mass (m : ℕ) :
    Summable (fun vs : List (ℕ × ℕ) =>
      if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) ∧
    (∑' vs : List (ℕ × ℕ),
      if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) = 1 := by
  induction m with
  | zero =>
    constructor
    · apply summable_of_ne_finset_zero (s := {[]})
      intro vs hvs
      simp only [Finset.mem_singleton] at hvs
      have : vs.length ≠ 0 := fun h => hvs (by cases vs with | nil => rfl | cons a t => simp at h)
      simp [this]
    · rw [tsum_eq_single []]
      · simp
      · intro vs hvs
        have : vs.length ≠ 0 := fun h => hvs (by cases vs with | nil => rfl | cons a t => simp at h)
        simp [this]
  | succ m ih =>
    have hnonneg : ∀ vs : List (ℕ × ℕ), 0 ≤
        (if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by
      intro vs
      split
      · exact List.prod_nonneg (fun x hx => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
          exact holdProb_nonneg v.1 v.2)
      · exact le_rfl
    have hsum : Summable (fun vs : List (ℕ × ℕ) =>
        if vs.length = m + 1 then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by
      apply summable_of_cons_pair
      have h := holdProb_summable.mul_of_nonneg ih.1
        (fun v => holdProb_nonneg v.1 v.2) hnonneg
      refine h.congr (fun p => ?_)
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      by_cases hm : p.2.length = m
      · simp [hm]
      · simp [hm]
    refine ⟨hsum, ?_⟩
    rw [tsum_cons_pair_all hsum]
    simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte, zero_add]
    have hinner : ∀ v : ℕ × ℕ,
        (∑' ws : List (ℕ × ℕ),
          if (v :: ws).length = m + 1
          then ((v :: ws).map (fun u => holdProb u.1 u.2)).prod else 0)
          = holdProb v.1 v.2 := by
      intro v
      have heq : (fun ws : List (ℕ × ℕ) =>
            if (v :: ws).length = m + 1
            then ((v :: ws).map (fun u => holdProb u.1 u.2)).prod else 0)
          = fun ws => holdProb v.1 v.2 *
            (if ws.length = m then (ws.map (fun u => holdProb u.1 u.2)).prod
             else 0) := by
        funext ws
        simp only [List.length_cons, List.map_cons, List.prod_cons]
        by_cases hm : ws.length = m
        · simp [hm]
        · simp [hm]
      rw [heq, Summable.tsum_mul_left _ ih.1, ih.2, mul_one]
    rw [tsum_congr hinner]
    exact holdProb_total_mass

lemma holdProb_list_summable (m : ℕ) :
    Summable (fun vs : List (ℕ × ℕ) =>
      if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod
      else 0) :=
  (holdProb_list_mass m).1

lemma summable_sum_finset_list (G : ℕ → List (ℕ × ℕ) → ℝ)
    (hsumm : ∀ k, Summable (G k)) (s : Finset ℕ) :
    Summable (fun vs => ∑ k ∈ s, G k vs) := by
  induction s using Finset.induction with
  | empty => simpa using summable_zero
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hsumm a).add ih

lemma renewalExp_summable (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (F : List (ℕ × ℕ) → ℝ) (B : ℝ) (hB : ∀ vs, |F vs| ≤ B) :
    Summable (fun vs => if exitsAtEnd n j vs
      then ((vs.map (fun v => holdProb v.1 v.2)).prod) * F vs else 0) := by
  have hprod_nonneg : ∀ vs : List (ℕ × ℕ),
      0 ≤ (vs.map (fun v => holdProb v.1 v.2)).prod :=
    fun vs => List.prod_nonneg (fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      exact holdProb_nonneg v.1 v.2)
  have hg_nonneg : ∀ vs : List (ℕ × ℕ), 0 ≤ |B| *
      ∑ m ∈ Finset.range (n / 2 - j + 2),
        (if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod
         else 0) := by
    intro vs
    apply mul_nonneg (abs_nonneg B)
    apply Finset.sum_nonneg
    intro m _
    split
    · exact hprod_nonneg vs
    · exact le_rfl
  have h1 : Summable (fun vs : List (ℕ × ℕ) =>
      ∑ m ∈ Finset.range (n / 2 - j + 2),
        (if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod
         else 0)) :=
    summable_sum_finset_list _ (fun m => holdProb_list_summable m) _
  have hg_sum := h1.mul_left |B|
  refine Summable.of_norm_bounded hg_sum (fun vs => ?_)
  change ‖(if exitsAtEnd n j vs
      then ((vs.map (fun v => holdProb v.1 v.2)).prod) * F vs else 0)‖ ≤
    |B| * ∑ m ∈ Finset.range (n / 2 - j + 2),
      (if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod
       else 0)
  by_cases hex : exitsAtEnd n j vs
  · rw [if_pos hex]
    by_cases hsupp : ∀ v ∈ vs, 1 ≤ v.1
    · have hlen : vs.length ≤ n / 2 - j + 1 :=
        exitsAtEnd_length_le n j vs hex hsupp
      have hsingle : (vs.map (fun v => holdProb v.1 v.2)).prod ≤
          ∑ m ∈ Finset.range (n / 2 - j + 2),
            (if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod
             else 0) := by
        have hnn : ∀ m ∈ Finset.range (n / 2 - j + 2), 0 ≤
            (if vs.length = m
             then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by
          intro m _
          split
          · exact hprod_nonneg vs
          · exact le_rfl
        have h := Finset.single_le_sum hnn
          (Finset.mem_range.mpr (by omega : vs.length < n / 2 - j + 2))
        simpa using h
      calc ‖((vs.map (fun v => holdProb v.1 v.2)).prod) * F vs‖
          = (vs.map (fun v => holdProb v.1 v.2)).prod * |F vs| := by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (hprod_nonneg vs)]
        _ ≤ (vs.map (fun v => holdProb v.1 v.2)).prod * |B| :=
            mul_le_mul_of_nonneg_left
              (le_trans (hB vs) (le_abs_self B)) (hprod_nonneg vs)
        _ ≤ |B| * ∑ m ∈ Finset.range (n / 2 - j + 2),
              (if vs.length = m
               then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsingle (abs_nonneg B)
    · push_neg at hsupp
      obtain ⟨v, hv, hv1⟩ := hsupp
      have hv0 : v.1 = 0 := by omega
      have hprod0 : (vs.map (fun u => holdProb u.1 u.2)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        exact ⟨v, hv, by rw [hv0]; exact holdProb_zero v.2⟩
      have h0 : ‖((vs.map (fun u => holdProb u.1 u.2)).prod) * F vs‖ = 0 := by
        rw [hprod0, zero_mul, norm_zero]
      rw [h0]
      exact hg_nonneg vs
  · rw [if_neg hex, norm_zero]
    exact hg_nonneg vs

lemma renewalExp_nonneg (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (F : List (ℕ × ℕ) → ℝ) (hF : ∀ vs, 0 ≤ F vs) :
    0 ≤ renewalExp n ξ j l F := by
  apply tsum_nonneg
  intro vs
  split
  · exact mul_nonneg
      (List.prod_nonneg (fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact holdProb_nonneg v.1 v.2)) (hF vs)
  · exact le_rfl

/-- `whiteGain` is positive and at most `1`. -/
lemma whiteGain_pos (n : ℕ) (ξ : ZMod (3 ^ n)) (p : ℕ × ℤ) :
    0 < whiteGain n ξ p := by
  unfold whiteGain
  split
  · exact Real.exp_pos _
  · exact one_pos

lemma whiteGain_le_one (n : ℕ) (ξ : ZMod (3 ^ n)) (p : ℕ × ℤ) :
    whiteGain n ξ p ≤ 1 := by
  unfold whiteGain
  split
  · rw [Real.exp_le_one_iff]
    unfold fourierEps
    norm_num
  · exact le_rfl

/-- Outside the strip the gain is `1` (paper: `W ⊆ [n/2] × ℤ`). -/
lemma whiteGain_eq_one_of_gt {n : ℕ} {ξ : ZMod (3 ^ n)} {p : ℕ × ℤ}
    (hp : n / 2 < p.1) : whiteGain n ξ p = 1 := by
  unfold whiteGain
  exact if_neg (fun h => absurd h.1 (not_le.mpr hp))

lemma prod_le_one_of_forall {l : List ℝ} (h0 : ∀ x ∈ l, 0 ≤ x)
    (h1 : ∀ x ∈ l, x ≤ 1) : l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_le_one₀ (h1 a (by simp))
      (List.prod_nonneg (fun x hx => h0 x (List.mem_cons_of_mem a hx)))
      (ih (fun x hx => h0 x (List.mem_cons_of_mem a hx))
        (fun x hx => h1 x (List.mem_cons_of_mem a hx)))

/-- The `dropLast` gain product lies in `(0, 1]`. -/
lemma dropLast_gain_prod_bounds (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) :
    0 < ((pathPoints j l vs).dropLast.map (whiteGain n ξ)).prod ∧
      ((pathPoints j l vs).dropLast.map (whiteGain n ξ)).prod ≤ 1 := by
  constructor
  · apply List.prod_pos
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact whiteGain_pos n ξ p
  · apply prod_le_one_of_forall
    · intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact le_of_lt (whiteGain_pos n ξ p)
    · intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact whiteGain_le_one n ξ p

/-- First-step decomposition, strip case: the first step stays in the
strip, so the inner `tsum` over tails is the shifted `renewalExp`
times the first point's gain. -/
lemma renewalExp_dropLastGain_inner_strip (n : ℕ) (ξ : ZMod (3 ^ n))
    (j : ℕ) (l : ℤ) (v : ℕ × ℕ) (hstrip : j + v.1 ≤ n / 2) :
    (∑' ws : List (ℕ × ℕ),
      if exitsAtEnd n j (v :: ws)
      then (((v :: ws).map (fun v => holdProb v.1 v.2)).prod) *
        ((pathPoints j l (v :: ws)).dropLast.map (whiteGain n ξ)).prod
      else 0)
    = holdProb v.1 v.2 * (whiteGain n ξ (j + v.1, l + (v.2 : ℤ)) *
        renewalExp n ξ (j + v.1) (l + (v.2 : ℤ))
          (fun ws => ((pathPoints (j + v.1) (l + (v.2 : ℤ)) ws).dropLast.map
            (whiteGain n ξ)).prod)) := by
  have hpoint : ∀ ws : List (ℕ × ℕ),
      (if exitsAtEnd n j (v :: ws)
       then (((v :: ws).map (fun v => holdProb v.1 v.2)).prod) *
         ((pathPoints j l (v :: ws)).dropLast.map (whiteGain n ξ)).prod
       else 0)
      = (holdProb v.1 v.2 * whiteGain n ξ (j + v.1, l + (v.2 : ℤ))) *
          (if exitsAtEnd n (j + v.1) ws
           then ((ws.map (fun v => holdProb v.1 v.2)).prod) *
             ((pathPoints (j + v.1) (l + (v.2 : ℤ)) ws).dropLast.map
               (whiteGain n ξ)).prod
           else 0) := by
    intro ws
    by_cases hex : exitsAtEnd n (j + v.1) ws
    · have hcons : exitsAtEnd n j (v :: ws) :=
        (exitsAtEnd_cons n j v ws).mpr (Or.inr ⟨hstrip, hex⟩)
      rw [if_pos hcons, if_pos hex, pathPoints_dropLast_prod_cons,
        if_neg (exitsAtEnd_ne_nil hex)]
      simp only [List.map_cons, List.prod_cons]
      ring
    · have hcons : ¬ exitsAtEnd n j (v :: ws) := by
        rw [exitsAtEnd_cons]
        rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · omega
        · exact hex h2
      rw [if_neg hcons, if_neg hex, mul_zero]
  rw [tsum_congr hpoint, tsum_mul_left]
  unfold renewalExp
  ring

/-- First-step decomposition, exit case: the first step already leaves
the strip, so only the singleton path contributes. -/
lemma renewalExp_dropLastGain_inner_exit (n : ℕ) (ξ : ZMod (3 ^ n))
    (j : ℕ) (l : ℤ) (v : ℕ × ℕ) (hexit : n / 2 < j + v.1) :
    (∑' ws : List (ℕ × ℕ),
      if exitsAtEnd n j (v :: ws)
      then (((v :: ws).map (fun v => holdProb v.1 v.2)).prod) *
        ((pathPoints j l (v :: ws)).dropLast.map (whiteGain n ξ)).prod
      else 0)
    = holdProb v.1 v.2 := by
  have hpoint : ∀ ws : List (ℕ × ℕ),
      (if exitsAtEnd n j (v :: ws)
       then (((v :: ws).map (fun v => holdProb v.1 v.2)).prod) *
         ((pathPoints j l (v :: ws)).dropLast.map (whiteGain n ξ)).prod
       else 0)
      = if ws = [] then holdProb v.1 v.2 else 0 := by
    intro ws
    by_cases hws : ws = []
    · subst hws
      have hcons : exitsAtEnd n j (v :: []) :=
        (exitsAtEnd_cons n j v []).mpr (Or.inl ⟨hexit, rfl⟩)
      rw [if_pos hcons, if_pos rfl, pathPoints_dropLast_prod_cons, if_pos rfl]
      simp
    · have hcons : ¬ exitsAtEnd n j (v :: ws) := by
        rw [exitsAtEnd_cons]
        rintro (⟨-, h2⟩ | ⟨h1, -⟩)
        · exact hws h2
        · omega
      rw [if_neg hcons, if_neg hws]
  rw [tsum_congr hpoint, tsum_eq_single [] (fun ws hws => if_neg hws),
    if_pos rfl]

/-- First-step decomposition of the `dropLast`-gain renewal
expectation. -/
lemma renewalExp_dropLastGain_cons (n : ℕ) (ξ : ZMod (3 ^ n))
    (j : ℕ) (l : ℤ) :
    renewalExp n ξ j l
        (fun vs => ((pathPoints j l vs).dropLast.map (whiteGain n ξ)).prod)
      = ∑' v : ℕ × ℕ, holdProb v.1 v.2 *
          (if j + v.1 ≤ n / 2
           then whiteGain n ξ (j + v.1, l + (v.2 : ℤ)) *
             renewalExp n ξ (j + v.1) (l + (v.2 : ℤ))
               (fun ws => ((pathPoints (j + v.1) (l + (v.2 : ℤ)) ws).dropLast.map
                 (whiteGain n ξ)).prod)
           else 1) := by
  have hsumm : Summable (fun vs : List (ℕ × ℕ) =>
      if exitsAtEnd n j vs
      then ((vs.map (fun v => holdProb v.1 v.2)).prod) *
        ((pathPoints j l vs).dropLast.map (whiteGain n ξ)).prod
      else 0) := by
    apply renewalExp_summable n ξ j l _ 1
    intro vs
    rw [abs_of_pos (dropLast_gain_prod_bounds n ξ j l vs).1]
    exact (dropLast_gain_prod_bounds n ξ j l vs).2
  unfold renewalExp
  rw [tsum_cons_pair_all hsumm]
  have hempty : (if exitsAtEnd n j ([] : List (ℕ × ℕ))
      then ((([] : List (ℕ × ℕ)).map (fun v : ℕ × ℕ => holdProb v.1 v.2)).prod) *
        ((pathPoints j l []).dropLast.map (whiteGain n ξ)).prod
      else 0) = 0 :=
    if_neg (fun h => exitsAtEnd_ne_nil h rfl)
  rw [hempty, zero_add]
  apply tsum_congr
  intro v
  by_cases hstrip : j + v.1 ≤ n / 2
  · rw [if_pos hstrip]
    exact renewalExp_dropLastGain_inner_strip n ξ j l v hstrip
  · rw [if_neg hstrip, mul_one]
    exact renewalExp_dropLastGain_inner_exit n ξ j l v
      (Nat.lt_of_not_ge hstrip)

/-- Outside the strip, `Q = 1` (paper (7.34): `W ⊆ [n/2] × ℤ`). -/
lemma Q_eq_one_of_gt {n : ℕ} {ξ : ZMod (3 ^ n)} {j : ℕ} {l : ℤ}
    (hj : n / 2 < j) : Q n ξ j l = 1 := by
  unfold Q
  rw [whiteGain_eq_one_of_gt (p := (j, l)) hj, one_mul,
    renewalExp_dropLastGain_cons]
  have hpoint : ∀ v : ℕ × ℕ,
      holdProb v.1 v.2 *
          (if j + v.1 ≤ n / 2
           then whiteGain n ξ (j + v.1, l + (v.2 : ℤ)) *
             renewalExp n ξ (j + v.1) (l + (v.2 : ℤ))
               (fun ws => ((pathPoints (j + v.1) (l + (v.2 : ℤ)) ws).dropLast.map
                 (whiteGain n ξ)).prod)
           else 1)
        = holdProb v.1 v.2 := by
    intro v
    rw [if_neg (by omega), mul_one]
  rw [tsum_congr hpoint]
  exact holdProb_total_mass

/-- (7.35): the recursion for `Q`, valid for all `j, l` with the
strip-restricted gain factor. (Restated 2026-12-06 under approved
Option A; see `whiteGain`/`Q`.) -/
theorem Q_recursion (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    Q n ξ j l =
      whiteGain n ξ (j, l) *
        (∑' v : ℕ × ℕ, holdProb v.1 v.2 *
          Q n ξ (j + v.1) (l + (v.2 : ℤ))) := by
  conv_lhs => unfold Q
  rw [renewalExp_dropLastGain_cons]
  congr 1
  apply tsum_congr
  intro v
  by_cases hstrip : j + v.1 ≤ n / 2
  · rw [if_pos hstrip]
    rfl
  · rw [if_neg hstrip, mul_one,
      Q_eq_one_of_gt (Nat.lt_of_not_ge hstrip), mul_one]


/-- `Q` is nonnegative: positive starting gain times a renewal
expectation of a positive gain product. -/
theorem Q_nonneg (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    0 ≤ Q n ξ j l := by
  unfold Q
  exact mul_nonneg (le_of_lt (whiteGain_pos n ξ (j, l)))
    (renewalExp_nonneg n ξ j l _
      (fun vs => le_of_lt (dropLast_gain_prod_bounds n ξ j l vs).1))

/-- `Q ≤ 1`: strong induction on `n / 2 - j` via the recursion
(7.35); outside the strip `Q = 1`, and each step with `v.1 ≥ 1`
strictly decreases `n / 2 - j` (steps with `v.1 = 0` have weight `0`). -/
theorem Q_le_one (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    Q n ξ j l ≤ 1 := by
  have key : ∀ d : ℕ, ∀ j : ℕ, ∀ l : ℤ, n / 2 - j = d →
      Q n ξ j l ≤ 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j l hd
      by_cases hj : n / 2 < j
      · rw [Q_eq_one_of_gt hj]
      · have hQ : ∀ v : ℕ × ℕ, holdProb v.1 v.2 *
            Q n ξ (j + v.1) (l + (v.2 : ℤ)) ≤ holdProb v.1 v.2 := by
          intro v
          by_cases hv : v.1 = 0
          · simp [hv, holdProb_zero]
          · have hv1 : 1 ≤ v.1 := Nat.one_le_iff_ne_zero.mpr hv
            have hle : Q n ξ (j + v.1) (l + (v.2 : ℤ)) ≤ 1 := by
              by_cases hgt : n / 2 < j + v.1
              · rw [Q_eq_one_of_gt hgt]
              · exact ih (n / 2 - (j + v.1)) (by omega) (j + v.1) _ rfl
            exact mul_le_of_le_one_right (holdProb_nonneg v.1 v.2) hle
        have hnn : ∀ v : ℕ × ℕ, 0 ≤ holdProb v.1 v.2 *
            Q n ξ (j + v.1) (l + (v.2 : ℤ)) :=
          fun v => mul_nonneg (holdProb_nonneg v.1 v.2) (Q_nonneg n ξ _ _)
        have hsum_le : (∑' v : ℕ × ℕ, holdProb v.1 v.2 *
            Q n ξ (j + v.1) (l + (v.2 : ℤ))) ≤ 1 := by
          have hsumm := Summable.of_nonneg_of_le hnn hQ holdProb_summable
          calc (∑' v : ℕ × ℕ, holdProb v.1 v.2 *
                Q n ξ (j + v.1) (l + (v.2 : ℤ)))
              ≤ ∑' v : ℕ × ℕ, holdProb v.1 v.2 :=
                Summable.tsum_le_tsum hQ hsumm holdProb_summable
            _ = 1 := holdProb_total_mass
        rw [Q_recursion]
        exact mul_le_one₀ (whiteGain_le_one n ξ (j, l))
          (tsum_nonneg hnn) hsum_le
  exact key (n / 2 - j) j l rfl

/-- The maximal functional `Q_m` (7.38): the supremum of
`max(⌊n/2⌋ - j, 1)^A · Q(j, l)` over `1 ≤ j`, `j ≥ ⌊n/2⌋ - m` (paper
domain `(ℕ+1) × ℤ`; `1 ≤ j` added 2026-12-06 under approved Option A). -/
noncomputable def Qm (n : ℕ) (ξ : ZMod (3 ^ n)) (A : ℝ) (m : ℕ) : ℝ :=
  ⨆ (j : ℕ) (l : ℤ),
    if 1 ≤ j ∧ n / 2 - m ≤ j
    then (max (((n / 2 : ℕ) : ℝ) - j) 1) ^ A * Q n ξ j l
    else 0

/-- Proposition 7.8 (monotonicity): `Q_m ≤ Q_{m-1}` for `m` large
(`≥ C_{A,ε}`) — the induction step that yields (7.37). Its proof is the
three-case argument (white point / near the top of a triangle / deep inside
a large triangle), using Lemmas 7.7, 7.9 and 7.10. -/
theorem prop_7_8 (A : ℝ) (n : ℕ) (ξ : ZMod (3 ^ n)) :
    0 < A → ξ.val % 3 ≠ 0 →
    ∃ C₀ : ℝ, ∀ m : ℕ, C₀ ≤ m → m ≤ n / 2 →
      Qm n ξ A m ≤ Qm n ξ A (m - 1) := by
  sorry

/-- (7.37): the bound on `Q` that Proposition 7.8 yields by induction from
the trivial bound `Q_m ≤ m^A` (7.39). -/
theorem Q_bound (A : ℝ) (n : ℕ) (ξ : ZMod (3 ^ n)) :
    0 < A → ξ.val % 3 ≠ 0 →
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ l : ℤ,
      Q n ξ j l ≤ C * (max (((n / 2 : ℕ) : ℝ) - j) 1) ^ (-A) := by
  sorry

/-- The number of white points among the first `K` points of a path
starting at `(j, l)`. -/
noncomputable def whiteCountUpTo (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) (K : ℕ) : ℕ :=
  ((pathPoints j l vs).take K).countP (fun p => isWhite n ξ p.1 p.2)

/-! ### Lemma 7.9/7.10 restatements (approved 2026-12-06; audit
~/workspace/lemma79-710-audit.md). The original sketches were false
(7.9: no hypotheses on `T`, proxy counts) resp. vacuous (7.10:
free-tail tsum, non-uniform constants). Both are now stated for
`cornerSet n ξ` directly, as in the paper. -/

/-- Whether the `p`-th point (1-based) of a path starting at `(j, l)`
lies in a `cornerSet` triangle, with `l`-coordinate exceeding `L`
when `L` is given. -/
def triStopAt (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) (L : Option ℤ) (p : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ vs.length ∧
    ∃ q Δ, (pathPoints j l vs)[p - 1]? = some q ∧
      Δ ∈ cornerSet n ξ ∧ q ∈ triangle Δ.1 Δ.2.1 Δ.2.2 ∧
      (match L with | none => True | some L' => L' < q.2)

/-- Next triangle-stopping time: least index `p ≥ 1` whose point lies
in a `cornerSet` triangle (with `l`-coordinate `> L` if given),
together with a triangle containing that point (unique by
disjointness). -/
noncomputable def nextTriStop (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) (L : Option ℤ) :
    Option (ℕ × (ℕ × ℤ × ℝ)) :=
  if h : ∃ p, triStopAt n ξ j l vs L p then
    let p := Nat.find h
    some (p, Classical.choose (Classical.choose_spec (Nat.find_spec h).2.2))
  else none

/-- The `i`-th triangle-stopping time/triangle (0-based), recursively:
`t₀` is the first entry into any triangle; `t_{i+1}` the first entry
into a triangle strictly above the top `l_{Δ_i}` of the previous. -/
noncomputable def triStop (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) : ℕ → Option (ℕ × (ℕ × ℤ × ℝ))
  | 0 => nextTriStop n ξ j l vs none
  | i + 1 => match triStop n ξ j l vs i with
             | some (_, Δ) => nextTriStop n ξ j l vs (some Δ.2.1)
             | none => none

/-- The number `r` of constructible triangle-stopping times. -/
noncomputable def triStopCount (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ)
    (l : ℤ) (vs : List (ℕ × ℕ)) : ℕ :=
  (List.range (vs.length + 1)).countP
    (fun i => (triStop n ξ j l vs i).isSome)

/-- The `i`-th stopping time `t_i` (0 if not constructible). -/
noncomputable def triStopTime (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ)
    (l : ℤ) (vs : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  ((triStop n ξ j l vs i).map Prod.fst).getD 0

/-- Lemma 7.9 (many triangles usually imply many white points,
(7.57), `δ`-form): passing through at least `R` triangles (stopping
times) usually means many white points by time `t_R`. The paper's
`ε` coefficient is weakened to an existential `δ > 0` since
`ε = 1/100` is fixed here (separation `0.46 < 1`); downstream
chooses `R ≍ A²/(δ ε³)`. -/
theorem lemma_7_9 :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) (R : ℕ),
      ξ.val % 3 ≠ 0 → 1 ≤ j → 1 ≤ R →
      renewalExp n ξ j l (fun vs =>
        if R ≤ triStopCount n ξ j l vs
        then Real.exp (-(whiteCountUpTo n ξ j l vs
                (triStopTime n ξ j l vs
                  (min (triStopCount n ξ j l vs) R - 1)) : ℝ)
              + δ * R)
        else 0)
        ≤ Real.exp δ := by
  sorry

/-! ### Lemma 7.10 helpers (proved in scratch_710.lean, transplanted 2026-12-06) -/

lemma firstPassIdx_eq_some_iff {s k : ℕ} {vs : List (ℕ × ℕ)} :
    firstPassIdx s vs = some k ↔
      k ≤ vs.length ∧ s < (vs.take k).sum.2 ∧
        ∀ i, i < k → (vs.take i).sum.2 ≤ s := by
  have hfind : firstPassIdx s vs =
      (List.range (vs.length + 1)).find?
        (fun i => s < (vs.take i).sum.2) := by
    simp [firstPassIdx]
  rw [hfind, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, i, hi, hget, hneg⟩
    rw [List.getElem_range hi] at hget
    subst hget
    rw [List.length_range] at hi
    refine ⟨by omega, of_decide_eq_true hp, ?_⟩
    intro j hj
    have hj' : j < (List.range (vs.length + 1)).length := by
      rw [List.length_range]; omega
    have h3 := hneg j hj
    rw [List.getElem_range hj'] at h3
    have h4 : ¬ s < (vs.take j).sum.2 := by simpa using h3
    omega
  · rintro ⟨hk, hlast, hpre⟩
    refine ⟨decide_eq_true hlast, k, ?_, ?_, ?_⟩
    · rw [List.length_range]; omega
    · rw [List.getElem_range (by rw [List.length_range]; omega)]
    · intro j hj
      have hj' : j < (List.range (vs.length + 1)).length := by
        rw [List.length_range]; omega
      rw [List.getElem_range hj']
      simpa using hpre j hj

lemma firstPassIdx_append_of_eq_length {s : ℕ} {us ws : List (ℕ × ℕ)}
    (hus : firstPassIdx s us = some us.length) :
    firstPassIdx s (us ++ ws) = some us.length := by
  rw [firstPassIdx_eq_some_iff] at hus ⊢
  obtain ⟨-, hlast, hpre⟩ := hus
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.take_left]
    simpa using hlast
  · intro i hi
    have htake : (us ++ ws).take i = us.take i := by
      rw [List.take_append, Nat.sub_eq_zero_of_le hi.le]
      simp
    rw [htake]
    exact hpre i hi

lemma firstPassIdx_take_of_eq_some {s k : ℕ} {vs : List (ℕ × ℕ)}
    (h : firstPassIdx s vs = some k) :
    firstPassIdx s (vs.take k) = some (vs.take k).length := by
  rw [firstPassIdx_eq_some_iff] at h ⊢
  obtain ⟨hk, hlast, hpre⟩ := h
  rw [List.length_take, Nat.min_eq_left hk]
  refine ⟨le_rfl, ?_, ?_⟩
  · rwa [List.take_take, Nat.min_self]
  · intro i hi
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact hpre i hi

lemma firstPass_split_iff {s p : ℕ} {vs : List (ℕ × ℕ)} :
    (∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p) ↔
      ∃ us ws, vs = us ++ ws ∧
        firstPassIdx s us = some us.length ∧ ws.length = p := by
  constructor
  · rintro ⟨k, hk, hlen⟩
    refine ⟨vs.take k, vs.drop k, (List.take_append_drop k vs).symm,
      firstPassIdx_take_of_eq_some hk, ?_⟩
    rw [List.length_drop, hlen]
    omega
  · rintro ⟨us, ws, rfl, hus, hws⟩
    exact ⟨us.length, firstPassIdx_append_of_eq_length hus, by simp [hws]⟩

lemma list_sum_fst (vs : List (ℕ × ℕ)) :
    vs.sum.1 = (vs.map Prod.fst).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.sum_cons, ih]

lemma list_sum_snd (vs : List (ℕ × ℕ)) :
    vs.sum.2 = (vs.map Prod.snd).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.sum_cons, ih]

lemma pathPoints_append (j : ℕ) (l : ℤ) (us ws : List (ℕ × ℕ)) :
    pathPoints j l (us ++ ws) =
      pathPoints j l us ++
        pathPoints (j + us.sum.1) (l + (us.sum.2 : ℤ)) ws := by
  induction us generalizing j l with
  | nil => simp [pathPoints_nil]
  | cons v us ih =>
    rw [List.cons_append, pathPoints_cons, ih, pathPoints_cons,
      List.cons_append]
    congr 1
    have h1 : j + (v :: us).sum.1 = (j + v.1) + us.sum.1 := by
      simp [List.sum_cons]; omega
    have h2 : l + ((v :: us).sum.2 : ℤ) =
        (l + (v.2 : ℤ)) + (us.sum.2 : ℤ) := by
      simp [List.sum_cons]; ring
    rw [h1, h2]

lemma pathPoints_getElem?_last (j : ℕ) (l : ℤ) {vs : List (ℕ × ℕ)}
    (hvs : vs ≠ []) :
    (pathPoints j l vs)[vs.length - 1]? =
      some (j + vs.sum.1, l + (vs.sum.2 : ℤ)) := by
  induction vs generalizing j l with
  | nil => exact absurd rfl hvs
  | cons v ws ih =>
    by_cases hws : ws = []
    · subst hws
      simp [pathPoints_cons, pathPoints_nil]
    · have hlen : (v :: ws).length - 1 = ws.length := by simp
      rw [pathPoints_cons, hlen]
      have hidx : ws.length = (ws.length - 1) + 1 := by
        cases ws with
        | nil => exact absurd rfl hws
        | cons _ _ => simp
      rw [hidx, List.getElem?_cons_succ, ih _ _ hws]
      congr 1
      simp [List.sum_cons]
      constructor <;> omega

lemma pathPoints_append_getElem?_last (j : ℕ) (l : ℤ)
    {us ws : List (ℕ × ℕ)} {k p : ℕ}
    (hus : us.length = k) (hws : ws.length = p) (hkp : 1 ≤ k + p) :
    (pathPoints j l (us ++ ws))[k + p - 1]? =
      some (j + (us.map Prod.fst).sum + (ws.map Prod.fst).sum,
        l + (((us.map Prod.snd).sum + (ws.map Prod.snd).sum : ℕ) : ℤ)) := by
  rw [pathPoints_append, List.getElem?_append, pathPoints_length, hus]
  by_cases hp : p = 0
  · subst hp
    have hk : 1 ≤ k := by omega
    have hus' : us ≠ [] := by
      intro h; rw [h] at hus; simp at hus; omega
    rw [if_pos (by omega)]
    have h := pathPoints_getElem?_last j l hus'
    rw [hus] at h
    rw [show k + 0 - 1 = k - 1 by omega, h]
    have hws0 : ws = [] := by
      cases ws with
      | nil => rfl
      | cons _ _ => simp at hws
    simp [hws0, list_sum_fst, list_sum_snd]
  · have hws' : ws ≠ [] := by
      intro h; rw [h] at hws; simp at hws; exact hp hws.symm
    rw [if_neg (by omega)]
    have h := pathPoints_getElem?_last (j + us.sum.1)
      (l + (us.sum.2 : ℤ)) hws'
    rw [hws] at h
    rw [show k + p - 1 - k = p - 1 by omega, h]
    congr 1
    simp [list_sum_fst, list_sum_snd]
    ring

lemma holdProb_prod_ne_zero_support {vs : List (ℕ × ℕ)}
    (h : (vs.map (fun v => holdProb v.1 v.2)).prod ≠ 0) :
    ∀ v ∈ vs, 1 ≤ v.1 ∧ 3 ≤ v.2 := by
  intro v hv
  have hfac : holdProb v.1 v.2 ≠ 0 := by
    intro hz
    apply h
    exact List.prod_eq_zero (List.mem_map.mpr ⟨v, hv, hz⟩)
  have hj : 1 ≤ v.1 := by
    by_contra hj
    push_neg at hj
    rw [show v.1 = 0 by omega] at hfac
    exact hfac (holdProb_zero v.2)
  refine ⟨hj, ?_⟩
  by_contra hl
  push_neg at hl
  exact hfac (holdProb_eq_zero_of_lt_three v.1 v.2 hj hl)

lemma firstPass_length_le_of_prod_ne_zero {s : ℕ} {vs : List (ℕ × ℕ)}
    (hfp : firstPassIdx s vs = some vs.length)
    (hprod : (vs.map (fun v => holdProb v.1 v.2)).prod ≠ 0) :
    vs.length ≤ s + 1 := by
  rw [firstPassIdx_eq_some_iff] at hfp
  obtain ⟨-, -, hpre⟩ := hfp
  by_cases hlen : vs.length ≤ 1
  · omega
  · have hsupp := holdProb_prod_ne_zero_support hprod
    have hsum : 3 * (vs.length - 1) ≤
        (vs.take (vs.length - 1)).sum.2 := by
      rw [list_sum_snd]
      calc 3 * (vs.length - 1)
          = ((vs.take (vs.length - 1)).map (fun _ => 3)).sum := by
            simp [mul_comm]
        _ ≤ ((vs.take (vs.length - 1)).map Prod.snd).sum := by
            apply List.sum_le_sum
            intro x hx
            exact (hsupp x (List.mem_of_mem_take hx)).2
    have hle := hpre (vs.length - 1) (by omega)
    omega

lemma holdProb_prod_nonneg (vs : List (ℕ × ℕ)) :
    0 ≤ (vs.map (fun v => holdProb v.1 v.2)).prod :=
  List.prod_nonneg (fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact holdProb_nonneg v.1 v.2)

lemma summable_firstPass_indicator (s : ℕ) :
    Summable (fun vs : List (ℕ × ℕ) =>
      if firstPassIdx s vs = some vs.length
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by
  apply Summable.of_norm_bounded
    (g := fun vs => ∑ m ∈ Finset.range (s + 2),
      if vs.length = m then (vs.map (fun v => holdProb v.1 v.2)).prod else 0)
  · exact summable_sum_finset_list _ (fun m => holdProb_list_summable m) _
  · intro vs
    by_cases hfp : firstPassIdx s vs = some vs.length
    · rw [if_pos hfp, Real.norm_eq_abs, abs_of_nonneg (holdProb_prod_nonneg vs)]
      by_cases hprod : (vs.map (fun v => holdProb v.1 v.2)).prod = 0
      · have hnn : (0 : ℝ) ≤ ∑ m ∈ Finset.range (s + 2),
            if vs.length = m
            then (vs.map (fun v => holdProb v.1 v.2)).prod else 0 :=
          Finset.sum_nonneg (fun m _ => by
            split
            · exact holdProb_prod_nonneg vs
            · exact le_rfl)
        rwa [hprod] at hnn ⊢
      · have hlen := firstPass_length_le_of_prod_ne_zero hfp hprod
        calc (vs.map (fun v => holdProb v.1 v.2)).prod
            = (if vs.length = vs.length
              then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by simp
          _ ≤ ∑ m ∈ Finset.range (s + 2),
              if vs.length = m
              then (vs.map (fun v => holdProb v.1 v.2)).prod else 0 := by
            apply Finset.single_le_sum (f := fun m =>
              if vs.length = m
              then (vs.map (fun v => holdProb v.1 v.2)).prod else 0)
            · intro m _
              split
              · exact holdProb_prod_nonneg vs
              · exact le_rfl
            · simp only [Finset.mem_range]
              omega
    · rw [if_neg hfp, norm_zero]
      exact Finset.sum_nonneg (fun m _ => by
        split
        · exact holdProb_prod_nonneg vs
        · exact le_rfl)

lemma firstPassIdx_cons_eq_length_iff {s : ℕ} {v : ℕ × ℕ}
    {ws : List (ℕ × ℕ)} :
    firstPassIdx s (v :: ws) = some (v :: ws).length ↔
      (s < v.2 ∧ ws = []) ∨
        (v.2 ≤ s ∧ firstPassIdx (s - v.2) ws = some ws.length) := by
  rw [firstPassIdx_eq_some_iff]
  constructor
  · rintro ⟨-, hlast, hpre⟩
    by_cases hws : ws = []
    · subst hws
      left
      refine ⟨?_, rfl⟩
      simpa using hlast
    · right
      have hv : v.2 ≤ s := by
        have h1 := hpre 1 (by
          cases ws with
          | nil => exact absurd rfl hws
          | cons _ _ => simp)
        simpa using h1
      refine ⟨hv, ?_⟩
      rw [firstPassIdx_eq_some_iff]
      refine ⟨le_rfl, ?_, ?_⟩
      · have htotal : s < v.2 + ws.sum.2 := by
          simpa [List.sum_cons] using hlast
        rw [List.take_length]
        omega
      · intro i hi
        have h := hpre (i + 1) (by simp; omega)
        have htake : ((v :: ws).take (i + 1)).sum.2 =
            v.2 + (ws.take i).sum.2 := by
          simp [List.sum_cons]
        omega
  · rintro (⟨hv, rfl⟩ | ⟨hv, hws⟩)
    · refine ⟨le_rfl, by simpa using hv, ?_⟩
      intro i hi
      have hi1 : i < 1 := by simpa using hi
      interval_cases i <;> simp
    · rw [firstPassIdx_eq_some_iff] at hws
      obtain ⟨-, hlast, hpre⟩ := hws
      refine ⟨le_rfl, ?_, ?_⟩
      · have htotal : s - v.2 < ws.sum.2 := by
          simpa using hlast
        have hgoal : s < v.2 + ws.sum.2 := by omega
        simpa [List.sum_cons] using hgoal
      · intro i hi
        cases i with
        | zero => simp
        | succ i =>
          have htake : ((v :: ws).take (i + 1)).sum.2 =
              v.2 + (ws.take i).sum.2 := by
            simp [List.sum_cons]
          have hi' : i < ws.length := by simp at hi; omega
          have h := hpre i hi'
          omega

set_option maxHeartbeats 1600000 in
/-- Total mass of paths ending exactly at first passage over level `s`. -/
noncomputable def firstPassMass (s : ℕ) : ℝ :=
  ∑' vs : List (ℕ × ℕ),
    if firstPassIdx s vs = some vs.length
    then (vs.map (fun v => holdProb v.1 v.2)).prod else 0

lemma firstPassMass_nonneg (s : ℕ) : 0 ≤ firstPassMass s := by
  apply tsum_nonneg
  intro vs
  split
  · exact holdProb_prod_nonneg vs
  · exact le_rfl

lemma holdProb_eq_zero_of_snd_lt_three (v : ℕ × ℕ) (hv : v.2 < 3) :
    holdProb v.1 v.2 = 0 := by
  by_cases hj : 1 ≤ v.1
  · exact holdProb_eq_zero_of_lt_three v.1 v.2 hj hv
  · have : v.1 = 0 := by omega
    rw [this]
    exact holdProb_zero v.2

lemma firstPassMass_cons_inner (s : ℕ) (v : ℕ × ℕ) :
    (∑' ws : List (ℕ × ℕ),
      if firstPassIdx s (v :: ws) = some (v :: ws).length
      then ((v :: ws).map (fun u => holdProb u.1 u.2)).prod else 0)
      = holdProb v.1 v.2 *
          (if s < v.2 then 1 else firstPassMass (s - v.2)) := by
  by_cases hv : s < v.2
  · rw [if_pos hv, mul_one, tsum_eq_single []]
    · rw [if_pos (by
        rw [firstPassIdx_cons_eq_length_iff]
        exact Or.inl ⟨hv, rfl⟩)]
      simp
    · intro ws hws
      rw [if_neg]
      intro hcon
      rw [firstPassIdx_cons_eq_length_iff] at hcon
      rcases hcon with ⟨-, hnil⟩ | ⟨hle, -⟩
      · exact hws hnil
      · omega
  · rw [if_neg hv]
    have hfun : (fun ws : List (ℕ × ℕ) =>
          if firstPassIdx s (v :: ws) = some (v :: ws).length
          then ((v :: ws).map (fun u => holdProb u.1 u.2)).prod else 0)
        = fun ws => holdProb v.1 v.2 *
            (if firstPassIdx (s - v.2) ws = some ws.length
             then (ws.map (fun u => holdProb u.1 u.2)).prod else 0) := by
      funext ws
      by_cases hws : firstPassIdx (s - v.2) ws = some ws.length
      · rw [if_pos hws, if_pos]
        · simp [List.map_cons, List.prod_cons]
        · rw [firstPassIdx_cons_eq_length_iff]
          exact Or.inr ⟨by omega, hws⟩
      · rw [if_neg hws, mul_zero, if_neg]
        intro hcon
        rw [firstPassIdx_cons_eq_length_iff] at hcon
        rcases hcon with ⟨hlt, -⟩ | ⟨-, hfp⟩
        · exact hv hlt
        · exact hws hfp
    rw [hfun, Summable.tsum_mul_left _ (summable_firstPass_indicator _)]
    rfl

lemma firstPassMass_le_one (s : ℕ) : firstPassMass s ≤ 1 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have hrec : firstPassMass s =
        ∑' v : ℕ × ℕ, holdProb v.1 v.2 *
          (if s < v.2 then 1 else firstPassMass (s - v.2)) := by
      unfold firstPassMass
      rw [tsum_cons_pair_all (summable_firstPass_indicator s)]
      have hnil : (if firstPassIdx s ([] : List (ℕ × ℕ)) =
            some ([] : List (ℕ × ℕ)).length
          then (([] : List (ℕ × ℕ)).map
            (fun v => holdProb v.1 v.2)).prod else 0) = 0 := by
        rw [if_neg]
        intro hcon
        rw [firstPassIdx_eq_some_iff] at hcon
        simp at hcon
      rw [hnil, zero_add]
      exact tsum_congr (fun v => firstPassMass_cons_inner s v)
    rw [hrec]
    calc (∑' v : ℕ × ℕ, holdProb v.1 v.2 *
            (if s < v.2 then 1 else firstPassMass (s - v.2)))
        ≤ ∑' v : ℕ × ℕ, holdProb v.1 v.2 := by
          apply Summable.tsum_le_tsum _ _ holdProb_summable
          · intro v
            by_cases hv : s < v.2
            · rw [if_pos hv, mul_one]
            · rw [if_neg hv]
              by_cases hv2 : v.2 = 0
              · have hz : holdProb v.1 v.2 = 0 :=
                  holdProb_eq_zero_of_snd_lt_three v (by omega)
                rw [hz, zero_mul]
              · have hlt : s - v.2 < s := by omega
                have hle := ih (s - v.2) hlt
                have hnn := firstPassMass_nonneg (s - v.2)
                calc holdProb v.1 v.2 * firstPassMass (s - v.2)
                    ≤ holdProb v.1 v.2 * 1 :=
                      mul_le_mul_of_nonneg_left hle (holdProb_nonneg _ _)
                  _ = holdProb v.1 v.2 := mul_one _
          · apply Summable.of_nonneg_of_le _ _ holdProb_summable
            · intro v
              apply mul_nonneg (holdProb_nonneg _ _)
              split
              · exact zero_le_one
              · exact firstPassMass_nonneg _
            · intro v
              by_cases hv : s < v.2
              · rw [if_pos hv, mul_one]
              · rw [if_neg hv]
                by_cases hv2 : v.2 = 0
                · have hz : holdProb v.1 v.2 = 0 :=
                    holdProb_eq_zero_of_snd_lt_three v (by omega)
                  rw [hz, zero_mul]
                · have hlt : s - v.2 < s := by omega
                  have hle := ih (s - v.2) hlt
                  calc holdProb v.1 v.2 * firstPassMass (s - v.2)
                      ≤ holdProb v.1 v.2 * 1 :=
                        mul_le_mul_of_nonneg_left hle (holdProb_nonneg _ _)
                    _ = holdProb v.1 v.2 := mul_one _
      _ = 1 := holdProb_total_mass

lemma holdProb_prod_append (us ws : List (ℕ × ℕ)) :
    ((us ++ ws).map (fun v => holdProb v.1 v.2)).prod =
      (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod := by
  rw [List.map_append, List.prod_append]

lemma summable_firstPass_split_pair (s p : ℕ)
    (P : List (ℕ × ℕ) → Prop) :
    Summable (fun q : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
          P (q.1 ++ q.2)
      then (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod else 0) := by
  have hnn1 : ∀ us : List (ℕ × ℕ), 0 ≤
      (if firstPassIdx s us = some us.length
       then (us.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    intro us
    split
    · exact holdProb_prod_nonneg us
    · exact le_rfl
  have hnn2 : ∀ ws : List (ℕ × ℕ), 0 ≤
      (if ws.length = p
       then (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    intro ws
    split
    · exact holdProb_prod_nonneg ws
    · exact le_rfl
  apply Summable.of_nonneg_of_le _ _
    ((summable_firstPass_indicator s).mul_of_nonneg
      (holdProb_list_summable p) hnn1 hnn2)
  · intro q
    split
    · exact mul_nonneg (holdProb_prod_nonneg q.1) (holdProb_prod_nonneg q.2)
    · exact le_rfl
  · intro q
    by_cases hq : firstPassIdx s q.1 = some q.1.length ∧
        q.2.length = p ∧ P (q.1 ++ q.2)
    · rw [if_pos hq, if_pos hq.1, if_pos hq.2.1]
    · rw [if_neg hq]
      exact mul_nonneg (hnn1 q.1) (hnn2 q.2)

lemma firstPass_indicator_eq_split_pair (s p : ℕ)
    (P : List (ℕ × ℕ) → Prop) (vs : List (ℕ × ℕ)) :
    (if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
     then (vs.map (fun v => holdProb v.1 v.2)).prod else 0)
    = (if firstPassIdx s (vs.take ((firstPassIdx s vs).getD 0)) =
          some (vs.take ((firstPassIdx s vs).getD 0)).length ∧
        (vs.drop ((firstPassIdx s vs).getD 0)).length = p ∧
        P (vs.take ((firstPassIdx s vs).getD 0) ++
          vs.drop ((firstPassIdx s vs).getD 0))
      then ((vs.take ((firstPassIdx s vs).getD 0)).map
          (fun v => holdProb v.1 v.2)).prod *
        ((vs.drop ((firstPassIdx s vs).getD 0)).map
          (fun v => holdProb v.1 v.2)).prod else 0) := by
  by_cases hvs : ∃ k, firstPassIdx s vs = some k ∧
      vs.length = k + p ∧ P vs
  · obtain ⟨k, hk, hlen, hP⟩ := hvs
    have hget : (firstPassIdx s vs).getD 0 = k := by rw [hk]; rfl
    rw [if_pos ⟨k, hk, hlen, hP⟩, hget, if_pos]
    · rw [← holdProb_prod_append, List.take_append_drop]
    · refine ⟨firstPassIdx_take_of_eq_some hk, ?_, ?_⟩
      · rw [List.length_drop, hlen]; omega
      · rwa [List.take_append_drop]
  · rw [if_neg hvs, if_neg]
    rintro ⟨hfp, hlen, hP⟩
    apply hvs
    set k := (firstPassIdx s vs).getD 0 with hkdef
    have happ : vs.take k ++ vs.drop k = vs := List.take_append_drop k vs
    refine ⟨(vs.take k).length, ?_, ?_, ?_⟩
    · have h := firstPassIdx_append_of_eq_length (ws := vs.drop k) hfp
      rwa [happ] at h
    · have h1 : vs.length = (vs.take k).length + p := by
        conv_lhs => rw [← happ]
        rw [List.length_append, hlen]
      exact h1
    · rwa [happ] at hP

lemma firstPass_tsum_le_split_pair (s p : ℕ)
    (P : List (ℕ × ℕ) → Prop) :
    (∑' vs : List (ℕ × ℕ),
      if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' q : List (ℕ × ℕ) × List (ℕ × ℕ),
      if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
          P (q.1 ++ q.2)
      then (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  set Ψ : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ) :=
    fun vs => (vs.take ((firstPassIdx s vs).getD 0),
      vs.drop ((firstPassIdx s vs).getD 0)) with hΨdef
  have hΨinj : Function.Injective Ψ := by
    apply Function.LeftInverse.injective (g := fun q => q.1 ++ q.2)
    intro vs
    simp [hΨdef, List.take_append_drop]
  have hg := summable_firstPass_split_pair s p P
  have hf : Summable (fun vs : List (ℕ × ℕ) =>
      if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) :=
    (hg.comp_injective hΨinj).congr
      (fun vs => (firstPass_indicator_eq_split_pair s p P vs).symm)
  refine Summable.tsum_le_tsum_of_inj Ψ hΨinj ?_ ?_ hf hg
  · intro q _
    split
    · exact mul_nonneg (holdProb_prod_nonneg q.1)
        (holdProb_prod_nonneg q.2)
    · exact le_rfl
  · intro vs
    exact le_of_eq (firstPass_indicator_eq_split_pair s p P vs)

lemma split_pair_tsum_le_firstPass (s p : ℕ)
    (P : List (ℕ × ℕ) → Prop) :
    (∑' q : List (ℕ × ℕ) × List (ℕ × ℕ),
      if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
          P (q.1 ++ q.2)
      then (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' vs : List (ℕ × ℕ),
      if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  set Cpair : Set (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
    {q | firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
      P (q.1 ++ q.2)} with hCdef
  have hg := summable_firstPass_split_pair s p P
  have hf : Summable (fun vs : List (ℕ × ℕ) =>
      if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    have hΨinj : Function.Injective
        (fun vs : List (ℕ × ℕ) =>
          (vs.take ((firstPassIdx s vs).getD 0),
            vs.drop ((firstPassIdx s vs).getD 0))) := by
      apply Function.LeftInverse.injective (g := fun q => q.1 ++ q.2)
      intro vs
      simp [List.take_append_drop]
    exact (hg.comp_injective hΨinj).congr
      (fun vs => (firstPass_indicator_eq_split_pair s p P vs).symm)
  have hsupp : Function.support (fun q : List (ℕ × ℕ) × List (ℕ × ℕ) =>
        if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
            P (q.1 ++ q.2)
        then (q.1.map (fun v => holdProb v.1 v.2)).prod *
          (q.2.map (fun v => holdProb v.1 v.2)).prod else 0)
      ⊆ Cpair := by
    intro q hq
    by_contra hcon
    apply hq
    simp only [hCdef, Set.mem_setOf_eq] at hcon
    dsimp only
    rw [if_neg hcon]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine Summable.tsum_le_tsum_of_inj
    (fun x : Cpair => x.1.1 ++ x.1.2) ?_ ?_ ?_
    (hg.comp_injective Subtype.coe_injective) hf
  · rintro ⟨q, hq⟩ ⟨r, hr⟩ happ
    simp only at happ
    have hlen : q.1.length = r.1.length := by
      have h1 := firstPassIdx_append_of_eq_length (ws := q.2) hq.1
      have h2 := firstPassIdx_append_of_eq_length (ws := r.2) hr.1
      rw [happ] at h1
      rw [h1] at h2
      exact Option.some.inj h2
    have hus : q.1 = r.1 := by
      calc q.1 = (q.1 ++ q.2).take q.1.length := (List.take_left).symm
        _ = (r.1 ++ r.2).take r.1.length := by rw [happ, hlen]
        _ = r.1 := List.take_left
    have hws : q.2 = r.2 := by
      calc q.2 = (q.1 ++ q.2).drop q.1.length := by simp
        _ = (r.1 ++ r.2).drop r.1.length := by rw [happ, hlen]
        _ = r.2 := by simp
    exact Subtype.ext (Prod.ext hus hws)
  · intro vs _
    split
    · exact holdProb_prod_nonneg vs
    · exact le_rfl
  · rintro ⟨q, hq⟩
    simp only [hCdef, Set.mem_setOf_eq] at hq
    rw [if_pos hq, if_pos]
    · exact le_of_eq (holdProb_prod_append q.1 q.2).symm
    · exact ⟨q.1.length, firstPassIdx_append_of_eq_length hq.1,
        by rw [List.length_append, hq.2.1], hq.2.2⟩

lemma firstPass_tsum_split (s p : ℕ) (P : List (ℕ × ℕ) → Prop) :
    (∑' vs : List (ℕ × ℕ),
      if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0)
    = ∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧
          P (us ++ ws)
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  have hpair : (∑' vs : List (ℕ × ℕ),
        if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
        then (vs.map (fun v => holdProb v.1 v.2)).prod else 0)
      = ∑' q : List (ℕ × ℕ) × List (ℕ × ℕ),
        if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
            P (q.1 ++ q.2)
        then (q.1.map (fun v => holdProb v.1 v.2)).prod *
          (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 :=
    le_antisymm (firstPass_tsum_le_split_pair s p P)
      (split_pair_tsum_le_firstPass s p P)
  rw [hpair]
  exact (summable_firstPass_split_pair s p P).tsum_prod' (fun us =>
    (summable_firstPass_split_pair s p P).comp_injective
      (fun a b h => by injection h))

lemma firstPass_tsum_le_one (s p : ℕ) (P : List (ℕ × ℕ) → Prop) :
    (∑' vs : List (ℕ × ℕ),
      if ∃ k, firstPassIdx s vs = some k ∧ vs.length = k + p ∧ P vs
      then (vs.map (fun v => holdProb v.1 v.2)).prod else 0) ≤ 1 := by
  rw [firstPass_tsum_split]
  have hg := summable_firstPass_split_pair s p P
  have houter : Summable (fun us : List (ℕ × ℕ) =>
      ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            P (us ++ ws)
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0) :=
    (hg.hasSum.prod_fiberwise
      (fun us => (hg.prod_factor us).hasSum)).summable
  calc (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            P (us ++ ws)
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ ∑' us : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length
          then (us.map (fun v => holdProb v.1 v.2)).prod else 0 := by
        refine Summable.tsum_le_tsum (fun us => ?_) houter
          (summable_firstPass_indicator s)
        by_cases hfp : firstPassIdx s us = some us.length
        · rw [if_pos hfp]
          conv_rhs => rw [
            ← mul_one ((us.map (fun v => holdProb v.1 v.2)).prod),
            ← (holdProb_list_mass p).2, ← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun ws => ?_)
            (hg.prod_factor us) ((holdProb_list_mass p).1.mul_left _)
          by_cases hlen : ws.length = p
          · rw [if_pos hlen]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (holdProb_prod_nonneg us)
                (holdProb_prod_nonneg ws)
          · rw [if_neg hlen, mul_zero,
              if_neg (fun h => hlen h.2.1)]
        · rw [if_neg hfp,
            tsum_congr (fun ws => if_neg (fun h => hfp h.1)),
            tsum_zero]
    _ = firstPassMass s := rfl
    _ ≤ 1 := firstPassMass_le_one s

/-! ### Step 2 (rebuild): geometry of cornerSet triangles -/

lemma log_two_bounds : 0.69 < Real.log 2 ∧ Real.log 2 < 0.694 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9,
   lt_trans Real.log_two_lt_d9 (by norm_num)⟩

lemma log_nine_bounds : 2 < Real.log 9 ∧ Real.log 9 < 2.21 := by
  have h2 := log_two_bounds
  have h9 : Real.log 9 = 3 * Real.log 2 + Real.log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 9 / 8 by norm_num)
    linarith
  have h98' : 0 < Real.log (9 / 8 : ℝ) :=
    Real.log_pos (by norm_num)
  constructor <;> linarith

lemma mem_triangle_iff {j₀ : ℕ} {l₀ : ℤ} {s : ℝ} {p : ℕ × ℤ} :
    p ∈ triangle j₀ l₀ s ↔
      j₀ ≤ p.1 ∧ p.2 ≤ l₀ ∧
        ((p.1 : ℝ) - j₀) * Real.log 9 +
          ((l₀ : ℝ) - p.2) * Real.log 2 ≤ s :=
  Iff.rfl

lemma mem_triangle_bounds {j₀ : ℕ} {l₀ : ℤ} {s : ℝ} {p : ℕ × ℤ}
    (hp : p ∈ triangle j₀ l₀ s) :
    j₀ ≤ p.1 ∧ p.2 ≤ l₀ ∧ 0 ≤ s ∧
      ((p.1 : ℝ) - j₀) * Real.log 9 ≤ s ∧
      ((l₀ : ℝ) - p.2) * Real.log 2 ≤ s := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have ha : 0 ≤ ((p.1 : ℝ) - j₀) * Real.log 9 := by
    apply mul_nonneg _ hl9.le
    have : (j₀ : ℝ) ≤ p.1 := by exact_mod_cast h1
    linarith
  have hb : 0 ≤ ((l₀ : ℝ) - p.2) * Real.log 2 := by
    apply mul_nonneg _ hl2.le
    have : (p.2 : ℝ) ≤ l₀ := by exact_mod_cast h2
    linarith
  exact ⟨h1, h2, le_trans ha (by linarith), by linarith, by linarith⟩

lemma corner_height_upper {Δ' : ℕ × ℤ × ℝ} {x : ℕ} {y : ℤ} {T : ℝ}
    {lΔ : ℤ} (hq : (x, y) ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2)
    (hy2 : (y : ℝ) < lΔ + T) :
    Δ'.2.1 - Δ'.2.2 / Real.log 2 ≤ lΔ + T := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb := (mem_triangle_bounds hq).2.2.2.2
  have hdiv : (Δ'.2.1 : ℝ) - y ≤ Δ'.2.2 / Real.log 2 :=
    (le_div_iff₀ hl2).mpr (by linarith)
  linarith

lemma corner_height_lower {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {Δ Δ' : ℕ × ℤ × ℝ}
    (hΔ : Δ ∈ cornerSet n ξ) (hΔ' : Δ' ∈ cornerSet n ξ)
    (hne : Δ ≠ Δ') {x : ℕ} {y : ℤ} {T : ℝ}
    (hxΔ : (x, Δ.2.1) ∈ triangle Δ.1 Δ.2.1 Δ.2.2)
    (hroom : (Δ.1 : ℝ) + T ≤ x)
    (hq : (x, y) ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2)
    (hy1 : Δ.2.1 < y) (hy2 : (y : ℝ) < Δ.2.1 + T) :
    (Δ.2.1 : ℝ) ≤ Δ'.2.1 - Δ'.2.2 / Real.log 2 := by
  by_contra hcon
  push_neg at hcon
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hσ : ((Δ'.2.1 : ℝ) - Δ.2.1) * Real.log 2 < Δ'.2.2 := by
    have := (lt_div_iff₀ hl2).mp (by linarith : (Δ'.2.1 : ℝ) - Δ.2.1
      < Δ'.2.2 / Real.log 2)
    linarith
  obtain ⟨hx1, -, hx3⟩ := hxΔ
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hT : 0 < T := by
    have : (Δ.2.1 : ℝ) < y := by exact_mod_cast hy1
    linarith
  set X : ℕ := max Δ.1 Δ'.1 with hXdef
  have hXx : X ≤ x := max_le hx1 hq1
  have hXΔ : (X, Δ.2.1) ∈ triangle Δ.1 Δ.2.1 Δ.2.2 := by
    refine ⟨le_max_left _ _, le_rfl, ?_⟩
    simp only [Prod.fst, Prod.snd] at hx3 ⊢
    have hle : ((X : ℝ) - Δ.1) * Real.log 9 ≤
        ((x : ℝ) - Δ.1) * Real.log 9 := by
      apply mul_le_mul_of_nonneg_right _ hl9.le
      have : (X : ℝ) ≤ x := by exact_mod_cast hXx
      linarith
    simp at hx3 ⊢
    linarith
  have hXΔ' : (X, Δ.2.1) ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2 := by
    refine ⟨le_max_right _ _, by omega, ?_⟩
    simp only [Prod.fst, Prod.snd] at hq3 ⊢
    rcases le_total Δ'.1 Δ.1 with hcase | hcase
    · have hXeq : X = Δ.1 := max_eq_left hcase
      rw [hXeq]
      have e1 : ((y : ℝ) - Δ.2.1) * Real.log 2 < T * Real.log 2 :=
        mul_lt_mul_of_pos_right (by linarith) hl2
      have e2 : T * Real.log 2 < T * Real.log 9 :=
        mul_lt_mul_of_pos_left
          (Real.log_lt_log (by norm_num) (by norm_num)) hT
      have e3 : ((Δ.1 : ℝ) - Δ'.1) * Real.log 9 ≤
          ((x : ℝ) - Δ'.1) * Real.log 9 - T * Real.log 9 := by
        have h := mul_le_mul_of_nonneg_right
          (show (Δ.1 : ℝ) - Δ'.1 ≤ (x : ℝ) - T - Δ'.1 by linarith)
          hl9.le
        linarith [h]
      push_cast
      linarith
    · have hXeq : X = Δ'.1 := max_eq_right hcase
      rw [hXeq]
      push_cast
      simp
      linarith
  exact Set.disjoint_left.mp
    (cornerSet_disjoint hξ Δ hΔ Δ' hΔ' hne) hXΔ hXΔ'

lemma corner_height_pinning {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {Δ Δ' : ℕ × ℤ × ℝ}
    (hΔ : Δ ∈ cornerSet n ξ) (hΔ' : Δ' ∈ cornerSet n ξ)
    (hne : Δ ≠ Δ') {x : ℕ} {y : ℤ} {T : ℝ}
    (hxΔ : (x, Δ.2.1) ∈ triangle Δ.1 Δ.2.1 Δ.2.2)
    (hroom : (Δ.1 : ℝ) + T ≤ x)
    (hq : (x, y) ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2)
    (hy1 : Δ.2.1 < y) (hy2 : (y : ℝ) < Δ.2.1 + T) :
    (Δ.2.1 : ℝ) ≤ Δ'.2.1 - Δ'.2.2 / Real.log 2 ∧
    Δ'.2.1 - Δ'.2.2 / Real.log 2 ≤ Δ.2.1 + T :=
  ⟨corner_height_lower hξ hΔ hΔ' hne hxΔ hroom hq hy1 hy2,
   corner_height_upper hq hy2⟩

lemma corner_horizontal_pinning {Δ' : ℕ × ℤ × ℝ} {x : ℕ} {y : ℤ}
    {T : ℝ} {lΔ : ℤ}
    (hq : (x, y) ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2)
    (hlow : (lΔ : ℝ) ≤ Δ'.2.1 - Δ'.2.2 / Real.log 2)
    (hy1 : lΔ < y) (hy2 : (y : ℝ) < lΔ + T) :
    Δ'.1 ≤ x ∧ (x : ℝ) - Δ'.1 ≤ T / 3 := by
  obtain ⟨hq1, hq2, hq3⟩ := hq
  refine ⟨hq1, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hσ : Δ'.2.2 ≤ ((Δ'.2.1 : ℝ) - lΔ) * Real.log 2 :=
    (div_le_iff₀ hl2).mp (by linarith)
  have hT : 0 < T := by
    have : (lΔ : ℝ) < y := by exact_mod_cast hy1
    linarith
  have hlog : Real.log 2 < Real.log 9 / 3 := by
    have h8 : Real.log 8 < Real.log 9 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  simp only [Prod.fst, Prod.snd] at hq3
  have key : ((x : ℝ) - Δ'.1) * Real.log 9 < T * Real.log 2 := by
    have e1 : ((y : ℝ) - lΔ) * Real.log 2 < T * Real.log 2 :=
      mul_lt_mul_of_pos_right (by linarith) hl2
    push_cast at hq3
    linarith
  have h3 : (T / 3) * Real.log 9 > T * Real.log 2 := by
    have := mul_lt_mul_of_pos_left hlog hT
    linarith
  by_contra hcon
  push_neg at hcon
  have := mul_lt_mul_of_pos_right hcon hl9
  linarith

/-- A candidate triangle (pinned height, size `≥ s'`) contains every
lattice point at height `lΔ + ⌈s'/(2 log 2)⌉` within `s'/10` to the
right of its corner. -/
lemma mem_triangle_candidate_height {Δ' : ℕ × ℤ × ℝ} {lΔ : ℤ}
    {s' T : ℝ} (hs' : 10 ≤ s') (hT : T ≤ s' / 100)
    (hσ : s' ≤ Δ'.2.2)
    (hpin : (lΔ : ℝ) ≤ Δ'.2.1 - Δ'.2.2 / Real.log 2 ∧
      Δ'.2.1 - Δ'.2.2 / Real.log 2 ≤ lΔ + T)
    {X : ℕ} (hX1 : Δ'.1 ≤ X) (hX2 : (X : ℝ) - Δ'.1 < s' / 10) :
    (X, lΔ + ⌈s' / (2 * Real.log 2)⌉) ∈
      triangle Δ'.1 Δ'.2.1 Δ'.2.2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have h2b := log_two_bounds
  have h9b := log_nine_bounds
  set Y : ℤ := lΔ + ⌈s' / (2 * Real.log 2)⌉ with hYdef
  have hYge : (lΔ : ℝ) + s' / (2 * Real.log 2) ≤ Y := by
    rw [hYdef]
    push_cast
    have := Int.le_ceil (s' / (2 * Real.log 2))
    linarith
  have hYlt : (Y : ℝ) < lΔ + s' / (2 * Real.log 2) + 1 := by
    rw [hYdef]
    push_cast
    have := Int.ceil_lt_add_one (s' / (2 * Real.log 2))
    linarith
  have hhalf : s' / Real.log 2 = 2 * (s' / (2 * Real.log 2)) := by
    field_simp
  have hone : 1 ≤ s' / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hs', h2b.2]
  have htop : (lΔ : ℝ) + s' / Real.log 2 ≤ Δ'.2.1 := by
    have h1 : s' / Real.log 2 ≤ Δ'.2.2 / Real.log 2 := by
      gcongr
    linarith [hpin.1]
  refine ⟨hX1, ?_, ?_⟩
  · have : (Y : ℝ) ≤ Δ'.2.1 := by linarith
    exact_mod_cast this
  · simp only [Prod.fst, Prod.snd]
    have hσlow : ((Δ'.2.1 : ℝ) - lΔ) * Real.log 2 -
        T * Real.log 2 ≤ Δ'.2.2 := by
      have h := (le_div_iff₀ hl2).mp (show (Δ'.2.1 : ℝ) - (lΔ + T)
          ≤ Δ'.2.2 / Real.log 2 by linarith [hpin.2])
      linarith [h]
    have e1 : ((X : ℝ) - Δ'.1) * Real.log 9 < (s' / 10) * 2.21 := by
      apply mul_lt_mul'' hX2 h9b.2
      · have : (Δ'.1 : ℝ) ≤ X := by exact_mod_cast hX1
        linarith
      · linarith [hs']
    have e2 : s' / 2 ≤ ((Y : ℝ) - lΔ) * Real.log 2 := by
      have h := mul_le_mul_of_nonneg_right
        (show s' / (2 * Real.log 2) ≤ (Y : ℝ) - lΔ by linarith)
        hl2.le
      have e : s' / (2 * Real.log 2) * Real.log 2 = s' / 2 := by
        field_simp
      linarith [h]
    have e3 : T * Real.log 2 ≤ (s' / 100) * 0.694 := by
      calc T * Real.log 2 ≤ (s' / 100) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hT hl2.le
        _ ≤ (s' / 100) * 0.694 :=
            mul_le_mul_of_nonneg_left h2b.2.le (by linarith)
    push_cast
    linarith

lemma corner_separation {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {Δ Δ₁ Δ₂ : ℕ × ℤ × ℝ}
    (hΔ₁ : Δ₁ ∈ cornerSet n ξ) (hΔ₂ : Δ₂ ∈ cornerSet n ξ)
    (hne : Δ₁ ≠ Δ₂) {s' T : ℝ} (hs' : 10 ≤ s') (hT : T ≤ s' / 100)
    (hσ₁ : s' ≤ Δ₁.2.2) (hσ₂ : s' ≤ Δ₂.2.2)
    (hpin₁ : (Δ.2.1 : ℝ) ≤ Δ₁.2.1 - Δ₁.2.2 / Real.log 2 ∧
      Δ₁.2.1 - Δ₁.2.2 / Real.log 2 ≤ Δ.2.1 + T)
    (hpin₂ : (Δ.2.1 : ℝ) ≤ Δ₂.2.1 - Δ₂.2.2 / Real.log 2 ∧
      Δ₂.2.1 - Δ₂.2.2 / Real.log 2 ≤ Δ.2.1 + T) :
    s' / 10 ≤ |(Δ₁.1 : ℝ) - Δ₂.1| := by
  by_contra hcon
  push_neg at hcon
  rcases le_total Δ₁.1 Δ₂.1 with hcase | hcase
  · have hdiff : (Δ₂.1 : ℝ) - Δ₁.1 < s' / 10 := by
      rw [abs_lt] at hcon
      have h1 : (Δ₁.1 : ℝ) ≤ Δ₂.1 := by exact_mod_cast hcase
      linarith [hcon.1]
    have hmem₁ := mem_triangle_candidate_height hs' hT hσ₁ hpin₁
      hcase hdiff
    have hmem₂ := mem_triangle_candidate_height hs' hT hσ₂ hpin₂
      (le_refl Δ₂.1) (by simp; linarith)
    exact Set.disjoint_left.mp
      (cornerSet_disjoint hξ Δ₁ hΔ₁ Δ₂ hΔ₂ hne) hmem₁ hmem₂
  · have hdiff : (Δ₁.1 : ℝ) - Δ₂.1 < s' / 10 := by
      rw [abs_lt] at hcon
      have h1 : (Δ₂.1 : ℝ) ≤ Δ₁.1 := by exact_mod_cast hcase
      linarith [hcon.2]
    have hmem₂ := mem_triangle_candidate_height hs' hT hσ₂ hpin₂
      hcase hdiff
    have hmem₁ := mem_triangle_candidate_height hs' hT hσ₁ hpin₁
      (le_refl Δ₁.1) (by simp; linarith)
    exact Set.disjoint_left.mp
      (cornerSet_disjoint hξ Δ₁ hΔ₁ Δ₂ hΔ₂ hne) hmem₁ hmem₂


/-! ### Step B1 (rebuild): envelope sums + first-passage tails -/

#check @Summable.tsum_le_tsum_of_inj
#check @Real.exp_nat_mul

lemma chernoffEnv_nonneg (n y : ℝ) : 0 ≤ chernoffEnv n y :=
  Real.exp_nonneg _

lemma chernoffEnv_le_exp_neg_abs {n c t : ℝ} (hn : 1 ≤ n) (hc : 0 < c) :
    chernoffEnv n (c * t) ≤
      Real.exp (1 / 16) * Real.exp (-(c / (2 * Real.sqrt n)) * |t|) := by
  have hn0 : (0:ℝ) < n := by linarith
  have hsqrt : (1:ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hsqrt0 : (0:ℝ) < Real.sqrt n := by linarith
  set u : ℝ := c * |t| / Real.sqrt n with hu
  have hu0 : 0 ≤ u := by positivity
  have hsq : (c * t) ^ 2 / n = u ^ 2 := by
    have h1 : (c * t) ^ 2 = (c * |t|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [hu, div_pow, Real.sq_sqrt hn0.le, ← h1]
  have habs : |c * t| = u * Real.sqrt n := by
    rw [hu, abs_mul, abs_of_pos hc]
    field_simp
  have hmin : u / 2 - 1 / 16 ≤ min ((c * t) ^ 2 / n) |c * t| := by
    rw [hsq, habs]
    apply le_min
    · nlinarith [sq_nonneg (u - 1 / 4)]
    · nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hsqrt)]
  unfold chernoffEnv
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hγ : -(c / (2 * Real.sqrt n)) * |t| = -(u / 2) := by
    rw [hu]; field_simp
  rw [hγ]
  linarith


lemma summable_pow_natDist {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    Summable (fun J : ℕ => q ^ (if J ≤ m then m - J else J - m)) := by
  apply (summable_nat_add_iff m).mp
  have htail : (fun k : ℕ => q ^ (if k + m ≤ m then m - (k + m)
      else k + m - m)) = (fun k : ℕ => q ^ k) := by
    funext k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg (by omega), Nat.add_sub_cancel]
  rw [htail]
  exact summable_geometric_of_lt_one hq0 hq1

lemma tsum_pow_natDist_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    (∑' J : ℕ, q ^ (if J ≤ m then m - J else J - m)) ≤ 2 / (1 - q) := by
  have hf := summable_pow_natDist hq0 hq1 m
  have hsplit := hf.sum_add_tsum_nat_add m
  have htail : (∑' k : ℕ, q ^ (if k + m ≤ m then m - (k + m)
      else k + m - m)) = (1 - q)⁻¹ := by
    have hfun : (fun k : ℕ => q ^ (if k + m ≤ m then m - (k + m)
        else k + m - m)) = (fun k : ℕ => q ^ k) := by
      funext k
      by_cases hk : k = 0
      · simp [hk]
      · rw [if_neg (by omega), Nat.add_sub_cancel]
    rw [hfun, tsum_geometric_of_lt_one hq0 hq1]
  have hhead : (∑ J ∈ Finset.range m,
      q ^ (if J ≤ m then m - J else J - m)) ≤ (1 - q)⁻¹ := by
    have hreindex : (∑ J ∈ Finset.range m,
        q ^ (if J ≤ m then m - J else J - m))
        = ∑ i ∈ Finset.range m, q ^ (i + 1) := by
      rw [← Finset.sum_range_reflect (fun i => q ^ (i + 1)) m]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [Finset.mem_range] at hJ
      rw [if_pos (by omega)]
      congr 1
      omega
    rw [hreindex]
    calc (∑ i ∈ Finset.range m, q ^ (i + 1))
        ≤ ∑' i : ℕ, q ^ (i + 1) := by
          have h := summable_geometric_of_lt_one hq0 hq1
          have hsum : Summable (fun i : ℕ => q ^ (i + 1)) :=
            (h.mul_left q).congr (fun i => by rw [pow_succ'])
          exact hsum.sum_le_tsum _ (fun i _ => by positivity)
      _ = q * (1 - q)⁻¹ := by
          rw [tsum_congr (fun i => by rw [pow_succ']), tsum_mul_left,
            tsum_geometric_of_lt_one hq0 hq1]
      _ ≤ (1 - q)⁻¹ := by
          have h1 : (0:ℝ) < 1 - q := by linarith
          have h2 : (0:ℝ) ≤ (1 - q)⁻¹ := by positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) h2]
  have hsum : (∑' J : ℕ, q ^ (if J ≤ m then m - J else J - m))
      ≤ (1 - q)⁻¹ + (1 - q)⁻¹ := by
    rw [← hsplit, htail]
    exact add_le_add hhead le_rfl
  calc (∑' J : ℕ, q ^ (if J ≤ m then m - J else J - m))
      ≤ (1 - q)⁻¹ + (1 - q)⁻¹ := hsum
    _ = 2 / (1 - q) := by field_simp; ring



lemma exp_neg_abs_le_pow {γ : ℝ} (hγ : 0 < γ) (a : ℝ) (J : ℕ) :
    Real.exp (-γ * |(J : ℝ) - a|)
      ≤ Real.exp γ * Real.exp (-γ) ^
          (if J ≤ ⌊a⌋₊ then ⌊a⌋₊ - J else J - ⌊a⌋₊) := by
  set m : ℕ := ⌊a⌋₊ with hm
  have hdist : ((if J ≤ m then m - J else J - m : ℕ) : ℝ)
      ≤ |(J : ℝ) - a| + 1 := by
    by_cases ha : a < 0
    · have hm0 : m = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hm0]
      by_cases hJ : J = 0
      · rw [hJ]
        norm_num
        linarith [abs_nonneg a]
      · rw [if_neg (by omega : ¬ J ≤ 0), Nat.sub_zero]
        have h1 : |(J : ℝ) - a| = J - a := by
          rw [abs_of_nonneg]
          have hJ' : (0:ℝ) ≤ J := Nat.cast_nonneg J
          linarith
        rw [h1]
        push_cast
        linarith
    · have ha0 : 0 ≤ a := le_of_not_gt ha
      have hmle : (m : ℝ) ≤ a := Nat.floor_le ha0
      have hmlt : a < m + 1 := Nat.lt_floor_add_one a
      by_cases hJ : J ≤ m
      · rw [if_pos hJ]
        have h1 : a - J ≤ |(J : ℝ) - a| := by
          have h2 := neg_le_abs ((J : ℝ) - a)
          linarith
        have hcast : ((m - J : ℕ) : ℝ) = m - J := Nat.cast_sub hJ
        rw [hcast]
        linarith
      · rw [if_neg hJ]
        have h1 : (J : ℝ) - a ≤ |(J : ℝ) - a| := le_abs_self _
        have hcast : ((J - m : ℕ) : ℝ) = J - m :=
          Nat.cast_sub (by omega)
        rw [hcast]
        push_cast at hmlt
        linarith
  have hpow : Real.exp (-γ) ^ (if J ≤ m then m - J else J - m)
      = Real.exp (-γ * (if J ≤ m then m - J else J - m : ℕ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hdist hγ.le
  push_cast at hmul ⊢
  linarith

lemma summable_exp_neg_abs {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    Summable (fun J : ℕ => Real.exp (-γ * |(J : ℝ) - a|)) := by
  have hq0 : (0:ℝ) ≤ Real.exp (-γ) := Real.exp_nonneg _
  have hq1 : Real.exp (-γ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  apply Summable.of_nonneg_of_le _ _
    ((summable_pow_natDist hq0 hq1 ⌊a⌋₊).mul_left (Real.exp γ))
  · intro J; exact Real.exp_nonneg _
  · intro J; exact exp_neg_abs_le_pow hγ a J

lemma tsum_exp_neg_abs_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (a : ℝ) :
    (∑' J : ℕ, Real.exp (-γ * |(J : ℝ) - a|)) ≤ 8 / γ := by
  have hq0 : (0:ℝ) ≤ Real.exp (-γ) := Real.exp_nonneg _
  have hq1 : Real.exp (-γ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hexpγ : Real.exp γ ≤ 2 := by
    have h1 : (1:ℝ) - γ ≤ Real.exp (-γ) := by
      have h := Real.add_one_le_exp (-γ)
      linarith
    have h2 : Real.exp γ * (1 - γ) ≤ 1 := by
      calc Real.exp γ * (1 - γ)
          ≤ Real.exp γ * Real.exp (-γ) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg γ)
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_nonneg γ]
  have h1q : γ / 2 ≤ 1 - Real.exp (-γ) := by
    have h1 : (1:ℝ) + γ ≤ Real.exp γ := by
      have h := Real.add_one_le_exp γ
      linarith
    have h2 : Real.exp (-γ) ≤ 1 / (1 + γ) := by
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos γ) (by linarith)).mpr h1
    have h3 : (0:ℝ) < 1 + γ := by linarith
    rw [le_div_iff₀ h3] at h2
    have h6 : (1:ℝ) / 2 ≤ Real.exp (-γ) := by
      have h := Real.add_one_le_exp (-γ)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hγ0.le]
  calc (∑' J : ℕ, Real.exp (-γ * |(J : ℝ) - a|))
      ≤ ∑' J : ℕ, Real.exp γ * Real.exp (-γ) ^
          (if J ≤ ⌊a⌋₊ then ⌊a⌋₊ - J else J - ⌊a⌋₊) :=
        Summable.tsum_le_tsum (fun J => exp_neg_abs_le_pow hγ0 a J)
          (summable_exp_neg_abs hγ0 a)
          ((summable_pow_natDist hq0 hq1 ⌊a⌋₊).mul_left _)
    _ = Real.exp γ * ∑' J : ℕ, Real.exp (-γ) ^
          (if J ≤ ⌊a⌋₊ then ⌊a⌋₊ - J else J - ⌊a⌋₊) := tsum_mul_left
    _ ≤ 2 * (2 / (1 - Real.exp (-γ))) :=
        mul_le_mul hexpγ (tsum_pow_natDist_le hq0 hq1 ⌊a⌋₊)
          (by positivity) (by norm_num)
    _ ≤ 8 / γ := by
        have h4 : (0:ℝ) < 1 - Real.exp (-γ) := by linarith
        have h5 : 2 * (2 / (1 - Real.exp (-γ)))
            = 4 / (1 - Real.exp (-γ)) := by ring
        rw [h5, div_le_div_iff₀ h4 hγ0]
        nlinarith


lemma env_sum_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → ∀ a : ℝ,
      (∑' J : ℕ, chernoffEnv n (c * ((J : ℝ) - a))) ≤ C * Real.sqrt n := by
  refine ⟨16 * Real.exp (1 / 16) / c, by positivity, ?_⟩
  intro n hn a
  have hn0 : (0:ℝ) < n := by linarith
  have hsqrt : (1:ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hsqrt0 : (0:ℝ) < Real.sqrt n := by linarith
  set γ : ℝ := c / (2 * Real.sqrt n) with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 2 := by
    rw [hγdef, div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt n)]
    nlinarith
  have hpoint : ∀ J : ℕ, chernoffEnv n (c * ((J : ℝ) - a))
      ≤ Real.exp (1 / 16) * Real.exp (-γ * |(J : ℝ) - a|) := by
    intro J
    have h := chernoffEnv_le_exp_neg_abs (n := n) (c := c)
      (t := (J : ℝ) - a) hn hc0
    have hγeq : -(c / (2 * Real.sqrt n)) * |(J : ℝ) - a|
        = -γ * |(J : ℝ) - a| := by rw [hγdef]
    rwa [hγeq] at h
  calc (∑' J : ℕ, chernoffEnv n (c * ((J : ℝ) - a)))
      ≤ ∑' J : ℕ, Real.exp (1 / 16) * Real.exp (-γ * |(J : ℝ) - a|) :=
        Summable.tsum_le_tsum hpoint
          (Summable.of_nonneg_of_le (fun J => chernoffEnv_nonneg _ _)
            hpoint ((summable_exp_neg_abs hγ0 a).mul_left _))
          ((summable_exp_neg_abs hγ0 a).mul_left _)
    _ = Real.exp (1 / 16) *
          ∑' J : ℕ, Real.exp (-γ * |(J : ℝ) - a|) := tsum_mul_left
    _ ≤ Real.exp (1 / 16) * (8 / γ) :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_abs_le hγ0 hγ1 a)
          (Real.exp_nonneg _)
    _ = 16 * Real.exp (1 / 16) / c * Real.sqrt n := by
        rw [hγdef]
        field_simp
        ring

lemma chernoffEnv_le_exp_dev {n c t D : ℝ} (hn : 1 ≤ n) (hc : 0 < c)
    (hD0 : 0 ≤ D) (hD : D / 2 ≤ |t|) :
    chernoffEnv n (c * t) ≤ Real.exp (1 / 32) *
      Real.exp (-(c / (4 * Real.sqrt n)) * |t|) *
      Real.exp (-min (c ^ 2 * D ^ 2 / (8 * n)) (c * D / 4)) := by
  have hn0 : (0:ℝ) < n := by linarith
  have hsqrt : (1:ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hsqrt0 : (0:ℝ) < Real.sqrt n := by linarith
  set u : ℝ := c * |t| / Real.sqrt n with hu
  have hu0 : 0 ≤ u := by positivity
  have hsq : (c * t) ^ 2 / n = u ^ 2 := by
    have h1 : (c * t) ^ 2 = (c * |t|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [hu, div_pow, Real.sq_sqrt hn0.le, ← h1]
  have habs : |c * t| = u * Real.sqrt n := by
    rw [hu, abs_mul, abs_of_pos hc]
    field_simp
  have hmin1 : u / 2 - 1 / 16 ≤ min ((c * t) ^ 2 / n) |c * t| := by
    rw [hsq, habs]
    apply le_min
    · nlinarith [sq_nonneg (u - 1 / 4)]
    · nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hsqrt)]
  have hmin2 : min (c ^ 2 * D ^ 2 / (4 * n)) (c * D / 2)
      ≤ min ((c * t) ^ 2 / n) |c * t| := by
    apply le_min
    · apply le_trans (min_le_left _ _)
      rw [hsq, hu, div_pow, Real.sq_sqrt hn0.le]
      rw [div_le_div_iff₀ (by positivity) hn0]
      have ht2 : D ^ 2 / 4 ≤ t ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hD)
          (show (0:ℝ) ≤ |t| + D / 2 by linarith [abs_nonneg t]),
          sq_abs t]
      have h4 : c ^ 2 * D ^ 2 ≤ 4 * (c * |t|) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg c),
          sq_abs t]
      nlinarith [mul_le_mul_of_nonneg_right h4 hn0.le]
    · apply le_trans (min_le_right _ _)
      rw [abs_mul, abs_of_pos hc]
      linarith [mul_le_mul_of_nonneg_left hD hc.le]
  unfold chernoffEnv
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hγ : -(c / (4 * Real.sqrt n)) * |t| = -(u / 4) := by
    rw [hu]; field_simp
  rw [hγ]
  have hminhalf : min (c ^ 2 * D ^ 2 / (8 * n)) (c * D / 4)
      = min (c ^ 2 * D ^ 2 / (4 * n)) (c * D / 2) / 2 := by
    have heq1 : c ^ 2 * D ^ 2 / (8 * n)
        = (c ^ 2 * D ^ 2 / (4 * n)) / 2 := by
      field_simp
      ring
    by_cases hcase : c ^ 2 * D ^ 2 / (4 * n) ≤ c * D / 2
    · rw [min_eq_left hcase, min_eq_left (by rw [heq1]; linarith :
          c ^ 2 * D ^ 2 / (8 * n) ≤ c * D / 4)]
      ring
    · rw [min_eq_right (le_of_not_ge hcase),
        min_eq_right (by rw [heq1]; linarith :
          c * D / 4 ≤ c ^ 2 * D ^ 2 / (8 * n))]
      ring
  rw [hminhalf]
  linarith

lemma env_sum_dev_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → ∀ a D : ℝ, 0 ≤ D →
      (∑' J : ℕ, if D / 2 ≤ |(J : ℝ) - a|
        then chernoffEnv n (c * ((J : ℝ) - a)) else 0)
        ≤ C * Real.sqrt n *
          Real.exp (-min (c ^ 2 * D ^ 2 / (8 * n)) (c * D / 4)) := by
  refine ⟨32 * Real.exp (1 / 32) / c, by positivity, ?_⟩
  intro n hn a D hD0
  have hn0 : (0:ℝ) < n := by linarith
  have hsqrt : (1:ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hsqrt0 : (0:ℝ) < Real.sqrt n := by linarith
  set γ : ℝ := c / (4 * Real.sqrt n) with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 2 := by
    rw [hγdef, div_le_iff₀ (by positivity : (0:ℝ) < 4 * Real.sqrt n)]
    nlinarith
  set K : ℝ := Real.exp (1 / 32) *
    Real.exp (-min (c ^ 2 * D ^ 2 / (8 * n)) (c * D / 4)) with hK
  have hpoint : ∀ J : ℕ, (if D / 2 ≤ |(J : ℝ) - a|
        then chernoffEnv n (c * ((J : ℝ) - a)) else 0)
      ≤ K * Real.exp (-γ * |(J : ℝ) - a|) := by
    intro J
    by_cases hJ : D / 2 ≤ |(J : ℝ) - a|
    · rw [if_pos hJ]
      have h := chernoffEnv_le_exp_dev (n := n) (c := c)
        (t := (J : ℝ) - a) (D := D) hn hc0 hD0 hJ
      have hγeq : -(c / (4 * Real.sqrt n)) * |(J : ℝ) - a|
          = -γ * |(J : ℝ) - a| := by rw [hγdef]
      rw [hγeq] at h
      calc chernoffEnv n (c * ((J : ℝ) - a))
          ≤ Real.exp (1 / 32) * Real.exp (-γ * |(J : ℝ) - a|) *
              Real.exp (-min (c ^ 2 * D ^ 2 / (8 * n)) (c * D / 4)) := h
        _ = K * Real.exp (-γ * |(J : ℝ) - a|) := by
            rw [hK]; ring
    · rw [if_neg hJ]
      positivity
  calc (∑' J : ℕ, if D / 2 ≤ |(J : ℝ) - a|
          then chernoffEnv n (c * ((J : ℝ) - a)) else 0)
      ≤ ∑' J : ℕ, K * Real.exp (-γ * |(J : ℝ) - a|) :=
        Summable.tsum_le_tsum hpoint
          (Summable.of_nonneg_of_le
            (fun J => by
              by_cases hJ : D / 2 ≤ |(J : ℝ) - a|
              · rw [if_pos hJ]; exact chernoffEnv_nonneg _ _
              · rw [if_neg hJ])
            hpoint ((summable_exp_neg_abs hγ0 a).mul_left _))
          ((summable_exp_neg_abs hγ0 a).mul_left _)
    _ = K * ∑' J : ℕ, Real.exp (-γ * |(J : ℝ) - a|) := tsum_mul_left
    _ ≤ K * (8 / γ) :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_abs_le hγ0 hγ1 a)
          (by rw [hK]; positivity)
    _ = 32 * Real.exp (1 / 32) / c * Real.sqrt n *
          Real.exp (-min (c ^ 2 * D ^ 2 / (8 * n)) (c * D / 4)) := by
        rw [hK, hγdef]
        field_simp
        ring


lemma firstPassProb_eq_zero_of_le {s J L : ℕ} (hL : L ≤ s) :
    firstPassProb s J L = 0 := by
  unfold firstPassProb
  refine tsum_congr (fun w => ?_) |>.trans tsum_zero
  by_cases hw : firstPassIdx s w = some w.length ∧ w.sum = (J, L)
  · exfalso
    have h := (firstPassIdx_eq_some_iff.mp hw.1).2.1
    rw [List.take_of_length_le le_rfl] at h
    have h2 : w.sum.2 = L := by rw [hw.2]
    omega
  · rw [if_neg hw]

lemma firstPass_event_le (s : ℕ) (cond : ℕ × ℕ → Prop)
    [DecidablePred cond] :
    (∑' us : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ cond us.sum
      then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' p : ℕ × ℕ, if cond p then firstPassProb s p.1 p.2 else 0 := by
  set g : (ℕ × ℕ) × List (ℕ × ℕ) → ℝ := fun q =>
    if cond q.1 ∧ firstPassIdx s q.2 = some q.2.length ∧ q.2.sum = q.1
    then (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 with hgdef
  have hg_apply : ∀ q : (ℕ × ℕ) × List (ℕ × ℕ), g q =
      if cond q.1 ∧ firstPassIdx s q.2 = some q.2.length ∧ q.2.sum = q.1
      then (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 :=
    fun q => rfl
  have hgnn : ∀ q, 0 ≤ g q := by
    intro q
    rw [hg_apply]
    split
    · exact holdProb_prod_nonneg q.2
    · exact le_rfl
  have hgsum : Summable g := by
    apply Summable.of_nonneg_of_le (f := fun q : (ℕ × ℕ) × List (ℕ × ℕ) =>
      (if firstPassIdx s q.2 = some q.2.length
        then (q.2.map (fun v => holdProb v.1 v.2)).prod else 0) *
      (if q.1 = q.2.sum then (1:ℝ) else 0)) hgnn _ _
    · intro q
      rw [hg_apply]
      by_cases hq : cond q.1 ∧ firstPassIdx s q.2 = some q.2.length
          ∧ q.2.sum = q.1
      · rw [if_pos hq]
        have h1 : (if firstPassIdx s q.2 = some q.2.length
            then (q.2.map (fun v => holdProb v.1 v.2)).prod else 0)
            = (q.2.map (fun v => holdProb v.1 v.2)).prod := if_pos hq.2.1
        have h2 : (if q.1 = q.2.sum then (1:ℝ) else 0) = 1 :=
          if_pos hq.2.2.symm
        rw [h1, h2, mul_one]
      · rw [if_neg hq]
        apply mul_nonneg
        · split
          · exact holdProb_prod_nonneg q.2
          · exact le_rfl
        · split <;> norm_num
    · -- dominating function summable via swap
      have hswap : Summable (fun r : List (ℕ × ℕ) × (ℕ × ℕ) =>
          (if firstPassIdx s r.1 = some r.1.length
            then (r.1.map (fun v => holdProb v.1 v.2)).prod else 0) *
          (if r.2 = r.1.sum then (1:ℝ) else 0)) := by
        rw [summable_prod_of_nonneg]
        · constructor
          · intro us
            apply summable_of_ne_finset_zero (s := {us.sum})
            intro p hp
            simp only [Finset.mem_singleton] at hp
            rw [if_neg hp, mul_zero]
          · have hfun : (fun us : List (ℕ × ℕ) =>
                ∑' p : ℕ × ℕ,
                  (if firstPassIdx s us = some us.length
                    then (us.map (fun v => holdProb v.1 v.2)).prod
                    else 0) *
                  (if p = us.sum then (1:ℝ) else 0))
              = (fun us : List (ℕ × ℕ) =>
                  if firstPassIdx s us = some us.length
                  then (us.map (fun v => holdProb v.1 v.2)).prod
                  else 0) := by
              funext us
              rw [tsum_mul_left]
              simp [tsum_ite_eq]
            rw [hfun]
            exact summable_firstPass_indicator s
        · intro r
          apply mul_nonneg
          · split
            · exact holdProb_prod_nonneg r.1
            · exact le_rfl
          · split <;> norm_num
      have hequiv := (Equiv.prodComm (ℕ × ℕ) (List (ℕ × ℕ))).summable_iff
        (f := fun r : List (ℕ × ℕ) × (ℕ × ℕ) =>
          (if firstPassIdx s r.1 = some r.1.length
            then (r.1.map (fun v => holdProb v.1 v.2)).prod else 0) *
          (if r.2 = r.1.sum then (1:ℝ) else 0))
      exact (hequiv.mpr hswap).congr (fun q => by
        simp [Equiv.prodComm])
  have hinner : ∀ p : ℕ × ℕ, (∑' us : List (ℕ × ℕ), g (p, us))
      = if cond p then firstPassProb s p.1 p.2 else 0 := by
    intro p
    by_cases hp : cond p
    · rw [if_pos hp]
      unfold firstPassProb
      apply tsum_congr
      intro us
      rw [hg_apply]
      by_cases hus : firstPassIdx s us = some us.length ∧
          us.sum = (p.1, p.2)
      · rw [if_pos ⟨hp, hus.1, hus.2.trans (Prod.eta p)⟩, if_pos hus]
      · rw [if_neg (fun h => hus ⟨h.2.1, h.2.2.trans (Prod.eta p).symm⟩),
          if_neg hus]
    · rw [if_neg hp]
      refine tsum_congr (fun us => ?_) |>.trans tsum_zero
      rw [hg_apply, if_neg (fun h => hp h.1)]
  have hfsum : Summable (fun us : List (ℕ × ℕ) =>
      if firstPassIdx s us = some us.length ∧ cond us.sum
      then (us.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    apply Summable.of_nonneg_of_le _ _ (summable_firstPass_indicator s)
    · intro us
      split
      · exact holdProb_prod_nonneg us
      · exact le_rfl
    · intro us
      by_cases hus : firstPassIdx s us = some us.length ∧ cond us.sum
      · rw [if_pos hus, if_pos hus.1]
      · rw [if_neg hus]
        split
        · exact holdProb_prod_nonneg us
        · exact le_rfl
  calc (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ cond us.sum
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ ∑' q : (ℕ × ℕ) × List (ℕ × ℕ), g q := by
        refine Summable.tsum_le_tsum_of_inj
          (fun us : List (ℕ × ℕ) => (us.sum, us)) ?_ ?_ ?_ hfsum hgsum
        · intro a b h
          exact congrArg Prod.snd h
        · intro q _
          exact hgnn q
        · intro us
          by_cases hus : firstPassIdx s us = some us.length ∧
              cond us.sum
          · rw [if_pos hus]
            have : g (us.sum, us)
                = (us.map (fun v => holdProb v.1 v.2)).prod := by
              rw [hg_apply]
              exact if_pos ⟨hus.2, hus.1, rfl⟩
            rw [this]
          · rw [if_neg hus]
            exact hgnn _
    _ = ∑' p : ℕ × ℕ, if cond p then firstPassProb s p.1 p.2 else 0 := by
        rw [hgsum.tsum_prod' (fun p =>
          hgsum.comp_injective (fun a b h => by injection h))]
        exact tsum_congr hinner


lemma summable_chernoffEnv {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {n : ℝ} (hn : 1 ≤ n) (a : ℝ) :
    Summable (fun J : ℕ => chernoffEnv n (c * ((J : ℝ) - a))) := by
  have hsqrt : (1:ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hγ0 : 0 < c / (2 * Real.sqrt n) := by positivity
  apply Summable.of_nonneg_of_le (fun J => chernoffEnv_nonneg _ _)
    (fun J => chernoffEnv_le_exp_neg_abs hn hc0)
  exact (summable_exp_neg_abs hγ0 a).mul_left _

lemma firstPassProb_le_env :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ s J L : ℕ, s < L →
      firstPassProb s J L ≤
        C * Real.exp (-c * ((L : ℝ) - s)) / Real.sqrt (1 + s) *
          chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) := by
  obtain ⟨C₇, c₇, hC₇, hc₇, h₇⟩ := lemma_7_7
  refine ⟨C₇, min c₇ 1, hC₇, lt_min hc₇ one_pos, min_le_right _ _, ?_⟩
  intro s J L hsL
  have hc0 : 0 < min c₇ 1 := lt_min hc₇ one_pos
  have hcc : min c₇ 1 ≤ c₇ := min_le_left _ _
  have hL : (0:ℝ) ≤ (L : ℝ) - s := by
    have h : (s : ℝ) ≤ L := by exact_mod_cast hsL.le
    linarith
  have hexp : Real.exp (-c₇ * ((L : ℝ) - s))
      ≤ Real.exp (-(min c₇ 1) * ((L : ℝ) - s)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hcc hL]
  have henv : chernoffEnv (1 + s) (c₇ * ((J : ℝ) - s / 4))
      ≤ chernoffEnv (1 + s) ((min c₇ 1) * ((J : ℝ) - s / 4)) :=
    chernoffEnv_mono_rate (by positivity) hc0.le hcc
  calc firstPassProb s J L
      ≤ C₇ * Real.exp (-c₇ * ((L : ℝ) - s)) / Real.sqrt (1 + s) *
          chernoffEnv (1 + s) (c₇ * ((J : ℝ) - s / 4)) := h₇ s J L hsL
    _ ≤ C₇ * Real.exp (-(min c₇ 1) * ((L : ℝ) - s)) /
          Real.sqrt (1 + s) *
          chernoffEnv (1 + s) ((min c₇ 1) * ((J : ℝ) - s / 4)) := by
        exact mul_le_mul
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hC₇.le)
            (Real.sqrt_nonneg _))
          henv (chernoffEnv_nonneg _ _) (by positivity)


lemma firstPass_overshoot_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℕ, 1 ≤ s → ∀ T : ℝ, 0 ≤ T →
      (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧
            (s : ℝ) + T / 2 ≤ us.sum.2
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ C * Real.exp (-c * T) := by
  obtain ⟨C₇, c, hC₇, hc0, hc1, h₇⟩ := firstPassProb_le_env
  obtain ⟨Cenv, hCenv, henvsum⟩ := env_sum_le hc0 hc1
  refine ⟨C₇ * Cenv * 16 / c, c / 4, by positivity, by linarith, ?_⟩
  intro s hs T hT
  have hsqrt : (0:ℝ) < Real.sqrt (1 + s) := by positivity
  set F : ℕ → ℝ := fun L =>
    if (s : ℝ) + T / 2 ≤ L then Real.exp (-c * ((L : ℝ) - s)) else 0
    with hFdef
  have hF_apply : ∀ L : ℕ, F L =
      if (s : ℝ) + T / 2 ≤ L then Real.exp (-c * ((L : ℝ) - s))
      else 0 := fun L => rfl
  have hFnn : ∀ L, 0 ≤ F L := by
    intro L
    rw [hF_apply]
    split
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hFle : ∀ L, F L ≤ Real.exp (-(c / 4) * T) *
      Real.exp (-(c / 2) * |(L : ℝ) - s|) := by
    intro L
    rw [hF_apply]
    by_cases hL : (s : ℝ) + T / 2 ≤ L
    · rw [if_pos hL, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : |(L : ℝ) - s| = L - s := by
        rw [abs_of_nonneg]; linarith
      rw [h1]
      nlinarith
    · rw [if_neg hL]
      positivity
  have hFsum : Summable F := by
    have h1 : Real.exp (-(c / 4) * T) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith
    apply Summable.of_nonneg_of_le hFnn (fun L => le_trans (hFle L) ?_)
      (summable_exp_neg_abs (by linarith : (0:ℝ) < c / 2) s)
    calc Real.exp (-(c / 4) * T) *
          Real.exp (-(c / 2) * |(L : ℝ) - s|)
        ≤ 1 * Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (-(c / 2) * |(L : ℝ) - s|) := one_mul _
  have hFtsum : (∑' L : ℕ, F L) ≤ Real.exp (-(c / 4) * T) * (16 / c) := by
    calc (∑' L : ℕ, F L)
        ≤ ∑' L : ℕ, Real.exp (-(c / 4) * T) *
            Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
          Summable.tsum_le_tsum hFle hFsum
            ((summable_exp_neg_abs (by linarith : (0:ℝ) < c / 2)
              s).mul_left _)
      _ = Real.exp (-(c / 4) * T) *
            ∑' L : ℕ, Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
          tsum_mul_left
      _ ≤ Real.exp (-(c / 4) * T) * (16 / c) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          have h := tsum_exp_neg_abs_le (by linarith : (0:ℝ) < c / 2)
            (by linarith) (s : ℝ)
          have h16 : (8:ℝ) / (c / 2) = 16 / c := by field_simp; ring
          rwa [h16] at h
  have henvJsum : Summable (fun J : ℕ =>
      chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4))) :=
    summable_chernoffEnv hc0 hc1 (by have h : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith) (s / 4)
  have hpairsum : Summable (fun p : ℕ × ℕ =>
      chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) * F p.2) :=
    henvJsum.mul_of_nonneg hFsum
      (fun J => chernoffEnv_nonneg _ _) hFnn
  have hpoint : ∀ p : ℕ × ℕ,
      (if (s : ℝ) + T / 2 ≤ p.2 then firstPassProb s p.1 p.2 else 0)
      ≤ (C₇ / Real.sqrt (1 + s)) *
          (chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) * F p.2) := by
    intro p
    by_cases hp : (s : ℝ) + T / 2 ≤ p.2
    · rw [if_pos hp]
      by_cases hsL : s < p.2
      · have h := h₇ s p.1 p.2 hsL
        have hF : F p.2 = Real.exp (-c * ((p.2 : ℝ) - s)) := by
          rw [hF_apply]; exact if_pos hp
        rw [hF]
        calc firstPassProb s p.1 p.2
            ≤ C₇ * Real.exp (-c * ((p.2 : ℝ) - s)) /
                Real.sqrt (1 + s) *
                chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) := h
          _ = (C₇ / Real.sqrt (1 + s)) *
                (chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) *
                  Real.exp (-c * ((p.2 : ℝ) - s))) := by ring
      · have h0 : firstPassProb s p.1 p.2 = 0 :=
          firstPassProb_eq_zero_of_le (by omega)
        rw [h0]
        exact mul_nonneg (by positivity)
          (mul_nonneg (chernoffEnv_nonneg _ _) (hFnn p.2))
    · rw [if_neg hp]
      have hF : F p.2 = 0 := by
        rw [hF_apply]; exact if_neg hp
      rw [hF, mul_zero, mul_zero]
  calc (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧
            (s : ℝ) + T / 2 ≤ us.sum.2
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ ∑' p : ℕ × ℕ,
          if (s : ℝ) + T / 2 ≤ p.2 then firstPassProb s p.1 p.2
          else 0 :=
        firstPass_event_le s (fun p => (s : ℝ) + T / 2 ≤ p.2)
    _ ≤ ∑' p : ℕ × ℕ, (C₇ / Real.sqrt (1 + s)) *
          (chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) * F p.2) :=
        Summable.tsum_le_tsum hpoint
          (Summable.of_nonneg_of_le
            (fun p => by
              by_cases hp : (s : ℝ) + T / 2 ≤ p.2
              · rw [if_pos hp]
                unfold firstPassProb
                exact tsum_nonneg (fun w => by
                  split
                  · exact holdProb_prod_nonneg w
                  · exact le_rfl)
              · rw [if_neg hp])
            hpoint (hpairsum.mul_left _))
          (hpairsum.mul_left _)
    _ = (C₇ / Real.sqrt (1 + s)) *
          ((∑' J : ℕ, chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4))) *
            (∑' L : ℕ, F L)) := by
        rw [tsum_mul_left,
          (Summable.tsum_mul_tsum henvJsum hFsum hpairsum).symm]
    _ ≤ (C₇ / Real.sqrt (1 + s)) *
          ((Cenv * Real.sqrt (1 + s)) *
            (Real.exp (-(c / 4) * T) * (16 / c))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (henvsum (1 + s) (by have h : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith) (s / 4))
          hFtsum (tsum_nonneg hFnn)
        exact mul_nonneg hCenv.le hsqrt.le
    _ = C₇ * Cenv * 16 / c * Real.exp (-(c / 4) * T) := by
        field_simp


lemma firstPass_dev_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℕ, 1 ≤ s → ∀ D : ℝ, 0 ≤ D →
      (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧
            D / 2 ≤ |(us.sum.1 : ℝ) - s / 4|
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ C * Real.exp (-min (c * D ^ 2 / (s + 1)) (c * D)) := by
  obtain ⟨C₇, c, hC₇, hc0, hc1, h₇⟩ := firstPassProb_le_env
  obtain ⟨Cenv, hCenv, henvdev⟩ := env_sum_dev_le hc0 hc1
  refine ⟨C₇ * Cenv * 16 / c, min (c ^ 2 / 8) (c / 4), by positivity,
    lt_min (by positivity) (by linarith), ?_⟩
  intro s hs D hD0
  have hsqrt : (0:ℝ) < Real.sqrt (1 + s) := by positivity
  set E : ℕ → ℝ := fun J =>
    if D / 2 ≤ |(J : ℝ) - s / 4|
    then chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) else 0 with hEdef
  have hE_apply : ∀ J : ℕ, E J =
      if D / 2 ≤ |(J : ℝ) - s / 4|
      then chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) else 0 :=
    fun J => rfl
  set F : ℕ → ℝ := fun L =>
    if s < L then Real.exp (-c * ((L : ℝ) - s)) else 0 with hFdef
  have hF_apply : ∀ L : ℕ, F L =
      if s < L then Real.exp (-c * ((L : ℝ) - s)) else 0 :=
    fun L => rfl
  have hEnn : ∀ J, 0 ≤ E J := by
    intro J
    rw [hE_apply]
    split
    · exact chernoffEnv_nonneg _ _
    · exact le_rfl
  have hFnn : ∀ L, 0 ≤ F L := by
    intro L
    rw [hF_apply]
    split
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hFle : ∀ L, F L ≤ Real.exp (-(c / 2) * |(L : ℝ) - s|) := by
    intro L
    rw [hF_apply]
    by_cases hL : s < L
    · rw [if_pos hL]
      apply Real.exp_le_exp.mpr
      have h1 : |(L : ℝ) - s| = L - s := by
        rw [abs_of_nonneg]
        have h2 : (s : ℝ) ≤ L := by exact_mod_cast hL.le
        linarith
      rw [h1]
      have h2 : (0:ℝ) ≤ (L : ℝ) - s := by
        have h3 : (s : ℝ) ≤ L := by exact_mod_cast hL.le
        linarith
      nlinarith
    · rw [if_neg hL]
      exact Real.exp_nonneg _
  have hFsum : Summable F :=
    Summable.of_nonneg_of_le hFnn hFle
      (summable_exp_neg_abs (by linarith : (0:ℝ) < c / 2) s)
  have hFtsum : (∑' L : ℕ, F L) ≤ 16 / c := by
    calc (∑' L : ℕ, F L)
        ≤ ∑' L : ℕ, Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
          Summable.tsum_le_tsum hFle hFsum
            (summable_exp_neg_abs (by linarith : (0:ℝ) < c / 2) s)
      _ ≤ 16 / c := by
          have h := tsum_exp_neg_abs_le (by linarith : (0:ℝ) < c / 2)
            (by linarith) (s : ℝ)
          have h16 : (8:ℝ) / (c / 2) = 16 / c := by field_simp; ring
          rwa [h16] at h
  have hEsum : Summable E := by
    apply Summable.of_nonneg_of_le
      (f := fun J : ℕ =>
        chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4))) hEnn _ _
    · intro J
      rw [hE_apply]
      split
      · exact le_rfl
      · exact chernoffEnv_nonneg _ _
    · exact summable_chernoffEnv hc0 hc1
        (by have h : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith) (s / 4)
  have hEtsum : (∑' J : ℕ, E J) ≤ Cenv * Real.sqrt (1 + s) *
      Real.exp (-min (c ^ 2 * D ^ 2 / (8 * (1 + s))) (c * D / 4)) :=
    henvdev (1 + s)
      (by have h : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith)
      (s / 4) D hD0
  have hpairsum : Summable (fun p : ℕ × ℕ => E p.1 * F p.2) :=
    hEsum.mul_of_nonneg hFsum hEnn hFnn
  have hpoint : ∀ p : ℕ × ℕ,
      (if D / 2 ≤ |(p.1 : ℝ) - s / 4|
        then firstPassProb s p.1 p.2 else 0)
      ≤ (C₇ / Real.sqrt (1 + s)) * (E p.1 * F p.2) := by
    intro p
    by_cases hp : D / 2 ≤ |(p.1 : ℝ) - s / 4|
    · rw [if_pos hp]
      by_cases hsL : s < p.2
      · have h := h₇ s p.1 p.2 hsL
        have hE : E p.1 =
            chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) := by
          rw [hE_apply]; exact if_pos hp
        have hF : F p.2 = Real.exp (-c * ((p.2 : ℝ) - s)) := by
          rw [hF_apply]; exact if_pos hsL
        rw [hE, hF]
        calc firstPassProb s p.1 p.2
            ≤ C₇ * Real.exp (-c * ((p.2 : ℝ) - s)) /
                Real.sqrt (1 + s) *
                chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) := h
          _ = (C₇ / Real.sqrt (1 + s)) *
                (chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) *
                  Real.exp (-c * ((p.2 : ℝ) - s))) := by ring
      · have h0 : firstPassProb s p.1 p.2 = 0 :=
          firstPassProb_eq_zero_of_le (by omega)
        rw [h0]
        exact mul_nonneg (by positivity)
          (mul_nonneg (hEnn p.1) (hFnn p.2))
    · rw [if_neg hp]
      have hE : E p.1 = 0 := by
        rw [hE_apply]; exact if_neg hp
      rw [hE, zero_mul, mul_zero]
  have hexpmin : Real.exp (-min (c ^ 2 * D ^ 2 / (8 * (1 + s)))
        (c * D / 4))
      ≤ Real.exp (-min (min (c ^ 2 / 8) (c / 4) * D ^ 2 / (s + 1))
          (min (c ^ 2 / 8) (c / 4) * D)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply le_min
    · apply le_trans (min_le_left _ _)
      have h1 : min (c ^ 2 / 8) (c / 4) ≤ c ^ 2 / 8 := min_le_left _ _
      have h2 : (0:ℝ) < (s : ℝ) + 1 := by positivity
      calc min (c ^ 2 / 8) (c / 4) * D ^ 2 / ((s : ℝ) + 1)
          ≤ (c ^ 2 / 8) * D ^ 2 / ((s : ℝ) + 1) := by
            apply div_le_div_of_nonneg_right _ h2.le
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
        _ = c ^ 2 * D ^ 2 / (8 * (1 + s)) := by
            field_simp
            ring
    · apply le_trans (min_le_right _ _)
      have h1 : min (c ^ 2 / 8) (c / 4) ≤ c / 4 := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h1 hD0]
  calc (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧
            D / 2 ≤ |(us.sum.1 : ℝ) - s / 4|
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ ∑' p : ℕ × ℕ,
          if D / 2 ≤ |(p.1 : ℝ) - s / 4|
          then firstPassProb s p.1 p.2 else 0 :=
        firstPass_event_le s (fun p => D / 2 ≤ |(p.1 : ℝ) - s / 4|)
    _ ≤ ∑' p : ℕ × ℕ, (C₇ / Real.sqrt (1 + s)) * (E p.1 * F p.2) :=
        Summable.tsum_le_tsum hpoint
          (Summable.of_nonneg_of_le
            (fun p => by
              by_cases hp : D / 2 ≤ |(p.1 : ℝ) - s / 4|
              · rw [if_pos hp]
                unfold firstPassProb
                exact tsum_nonneg (fun w => by
                  split
                  · exact holdProb_prod_nonneg w
                  · exact le_rfl)
              · rw [if_neg hp])
            hpoint (hpairsum.mul_left _))
          (hpairsum.mul_left _)
    _ = (C₇ / Real.sqrt (1 + s)) *
          ((∑' J : ℕ, E J) * (∑' L : ℕ, F L)) := by
        rw [tsum_mul_left,
          (Summable.tsum_mul_tsum hEsum hFsum hpairsum).symm]
    _ ≤ (C₇ / Real.sqrt (1 + s)) *
          ((Cenv * Real.sqrt (1 + s) *
              Real.exp (-min (c ^ 2 * D ^ 2 / (8 * (1 + s)))
                (c * D / 4))) * (16 / c)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hEtsum hFtsum (tsum_nonneg hFnn)
          (by positivity)
    _ ≤ C₇ * Cenv * 16 / c *
          Real.exp (-min (min (c ^ 2 / 8) (c / 4) * D ^ 2 / (s + 1))
            (min (c ^ 2 / 8) (c / 4) * D)) := by
        have heq : (C₇ / Real.sqrt (1 + s)) *
            ((Cenv * Real.sqrt (1 + s) *
                Real.exp (-min (c ^ 2 * D ^ 2 / (8 * (1 + s)))
                  (c * D / 4))) * (16 / c))
            = C₇ * Cenv * 16 / c *
              Real.exp (-min (c ^ 2 * D ^ 2 / (8 * (1 + s)))
                (c * D / 4)) := by
          field_simp
        rw [heq]
        apply mul_le_mul_of_nonneg_left hexpmin (by positivity)

/-! ### Step B2 (rebuild): Hold tail + exceptional bound -/

/-- Envelope splitting: `chernoffEnv2` is dominated by the product of
one-dimensional envelopes at half rate. -/
lemma chernoffEnv2_le_env_mul {p : ℝ} (hp : 0 < p) (a x y : ℝ) :
    chernoffEnv2 p (a * x) (a * y)
      ≤ chernoffEnv p ((a / 2) * x) * chernoffEnv p ((a / 2) * y) := by
  unfold chernoffEnv2 chernoffEnv
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (a * x) ^ 2 + (a * y) ^ 2 = a ^ 2 * (x ^ 2 + y ^ 2) := by ring
  have hsqrt : Real.sqrt ((a * x) ^ 2 + (a * y) ^ 2)
      = |a| * Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [h1, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  have hmin1 : min ((a / 2 * x) ^ 2 / p) |a / 2 * x|
      ≤ (1 / 2) * min (a ^ 2 * x ^ 2 / p) (|a| * |x|) := by
    rw [show (a / 2 * x) ^ 2 / p = (1 / 4) * (a ^ 2 * x ^ 2 / p) by ring,
      show |a / 2 * x| = (1 / 2) * (|a| * |x|) by
        rw [abs_mul, abs_div]; norm_num; ring]
    have hu : 0 ≤ a ^ 2 * x ^ 2 / p := by positivity
    calc min ((1 / 4) * (a ^ 2 * x ^ 2 / p)) ((1 / 2) * (|a| * |x|))
        ≤ min ((1 / 2) * (a ^ 2 * x ^ 2 / p))
            ((1 / 2) * (|a| * |x|)) :=
          min_le_min (by linarith) le_rfl
      _ = (1 / 2) * min (a ^ 2 * x ^ 2 / p) (|a| * |x|) := by
          rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2)]
  have hmin2 : min ((a / 2 * y) ^ 2 / p) |a / 2 * y|
      ≤ (1 / 2) * min (a ^ 2 * y ^ 2 / p) (|a| * |y|) := by
    rw [show (a / 2 * y) ^ 2 / p = (1 / 4) * (a ^ 2 * y ^ 2 / p) by ring,
      show |a / 2 * y| = (1 / 2) * (|a| * |y|) by
        rw [abs_mul, abs_div]; norm_num; ring]
    have hu : 0 ≤ a ^ 2 * y ^ 2 / p := by positivity
    calc min ((1 / 4) * (a ^ 2 * y ^ 2 / p)) ((1 / 2) * (|a| * |y|))
        ≤ min ((1 / 2) * (a ^ 2 * y ^ 2 / p))
            ((1 / 2) * (|a| * |y|)) :=
          min_le_min (by linarith) le_rfl
      _ = (1 / 2) * min (a ^ 2 * y ^ 2 / p) (|a| * |y|) := by
          rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2)]
  have hsum : min ((a / 2 * x) ^ 2 / p) |a / 2 * x|
      + min ((a / 2 * y) ^ 2 / p) |a / 2 * y|
      ≤ min (((a * x) ^ 2 + (a * y) ^ 2) / p)
          (|a| * Real.sqrt (x ^ 2 + y ^ 2)) := by
    apply le_min
    · have e1 : ((a * x) ^ 2 + (a * y) ^ 2) / p
          = a ^ 2 * x ^ 2 / p + a ^ 2 * y ^ 2 / p := by ring
      rw [e1]
      have hx := min_le_left (a ^ 2 * x ^ 2 / p) (|a| * |x|)
      have hy := min_le_left (a ^ 2 * y ^ 2 / p) (|a| * |y|)
      have hux : 0 ≤ a ^ 2 * x ^ 2 / p := by positivity
      have huy : 0 ≤ a ^ 2 * y ^ 2 / p := by positivity
      linarith
    · have hx := min_le_right (a ^ 2 * x ^ 2 / p) (|a| * |x|)
      have hy := min_le_right (a ^ 2 * y ^ 2 / p) (|a| * |y|)
      have hxy : |x| + |y| ≤ 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
        have h1 : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs x]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
        have h2 : |y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs y]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
        linarith
      have ha : 0 ≤ |a| := abs_nonneg a
      nlinarith [mul_le_mul_of_nonneg_left hxy ha]
  linarith

/-- Product of a full envelope sum and a tail envelope sum at rate
`(1/10^7)/2`: `O(p)` times the tail exponential. -/
lemma env_prod_tail :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ p : ℕ, 1 ≤ p → ∀ R μ ν : ℝ, 0 ≤ R →
      (∑' J : ℕ, chernoffEnv (p : ℝ)
          (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - μ))) *
        (∑' L : ℕ, if R ≤ (L : ℝ) - ν
          then chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0)
        ≤ C * p * Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := by
  obtain ⟨Ca, hCa, hsum⟩ := env_sum_le
    (c := (1 / 10 ^ 7 : ℝ) / 2) (by norm_num) (by norm_num)
  obtain ⟨Cb, hCb, hdev⟩ := env_sum_dev_le
    (c := (1 / 10 ^ 7 : ℝ) / 2) (by norm_num) (by norm_num)
  refine ⟨Ca * Cb, (1 / 10 ^ 7 : ℝ) ^ 2 / 8, by positivity,
    by positivity, ?_⟩
  intro p hp R μ ν hR
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hsqrt : (0:ℝ) < Real.sqrt p := by positivity
  have hJ : (∑' J : ℕ, chernoffEnv (p : ℝ)
        (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - μ)))
      ≤ Ca * Real.sqrt p := hsum (p : ℝ) hpR μ
  have hLnn : ∀ L : ℕ, 0 ≤ (if R ≤ (L : ℝ) - ν
      then chernoffEnv (p : ℝ)
        (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0) := by
    intro L
    split
    · exact chernoffEnv_nonneg _ _
    · exact le_rfl
  have hLsum : Summable (fun L : ℕ => if R ≤ (L : ℝ) - ν
      then chernoffEnv (p : ℝ)
        (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0) := by
    apply Summable.of_nonneg_of_le hLnn _ (summable_chernoffEnv
      (by norm_num : (0:ℝ) < (1 / 10 ^ 7 : ℝ) / 2)
      (by norm_num) hpR ν)
    intro L
    split
    · exact le_rfl
    · exact chernoffEnv_nonneg _ _
  have hL : (∑' L : ℕ, if R ≤ (L : ℝ) - ν
        then chernoffEnv (p : ℝ)
          (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0)
      ≤ Cb * Real.sqrt p *
        Real.exp (-min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
          ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R)) := by
    have hpoint : ∀ L : ℕ, (if R ≤ (L : ℝ) - ν
          then chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0)
        ≤ if (2 * R) / 2 ≤ |(L : ℝ) - ν|
          then chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0 := by
      intro L
      by_cases hL : R ≤ (L : ℝ) - ν
      · rw [if_pos hL, if_pos (by
          have : R ≤ |(L : ℝ) - ν| := le_trans hL (le_abs_self _)
          linarith)]
      · rw [if_neg hL]
        split
        · exact chernoffEnv_nonneg _ _
        · exact le_rfl
    have hdevsum : Summable (fun L : ℕ =>
        if (2 * R) / 2 ≤ |(L : ℝ) - ν|
        then chernoffEnv (p : ℝ)
          (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0) := by
      apply Summable.of_nonneg_of_le _ _ (summable_chernoffEnv
        (by norm_num : (0:ℝ) < (1 / 10 ^ 7 : ℝ) / 2)
        (by norm_num) hpR ν)
      · intro L
        split
        · exact chernoffEnv_nonneg _ _
        · exact le_rfl
      · intro L
        split
        · exact le_rfl
        · exact chernoffEnv_nonneg _ _
    calc (∑' L : ℕ, if R ≤ (L : ℝ) - ν
          then chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0)
        ≤ ∑' L : ℕ, if (2 * R) / 2 ≤ |(L : ℝ) - ν|
            then chernoffEnv (p : ℝ)
              (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0 :=
          Summable.tsum_le_tsum hpoint hLsum hdevsum
      _ ≤ Cb * Real.sqrt p *
            Real.exp (-min (((1 / 10 ^ 7 : ℝ) / 2) ^ 2 * (2 * R) ^ 2
                / (8 * p)) (((1 / 10 ^ 7 : ℝ) / 2) * (2 * R) / 4)) :=
          hdev (p : ℝ) hpR ν (2 * R) (by linarith)
      _ ≤ Cb * Real.sqrt p *
            Real.exp (-min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
              ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have ha : (0:ℝ) < 1 / 10 ^ 7 := by norm_num
          have e1 : ((1 / 10 ^ 7 : ℝ) / 2) ^ 2 * (2 * R) ^ 2 / (8 * p)
              = (1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p := by
            have hp0 : (p : ℝ) ≠ 0 := by positivity
            field_simp
          have e2 : (1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R
              ≤ ((1 / 10 ^ 7 : ℝ) / 2) * (2 * R) / 4 := by
            have h1 : (1 / 10 ^ 7 : ℝ) ^ 2 / 8 ≤ (1 / 10 ^ 7 : ℝ) / 4 := by
              nlinarith [ha]
            nlinarith [mul_le_mul_of_nonneg_right h1 hR]
          rw [e1]
          have hmin : min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
                ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R)
              ≤ min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
                (((1 / 10 ^ 7 : ℝ) / 2) * (2 * R) / 4) :=
            min_le_min le_rfl e2
          linarith
  have hJnn : 0 ≤ ∑' J : ℕ, chernoffEnv (p : ℝ)
      (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - μ)) :=
    tsum_nonneg (fun J => chernoffEnv_nonneg _ _)
  calc (∑' J : ℕ, chernoffEnv (p : ℝ)
          (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - μ))) *
        (∑' L : ℕ, if R ≤ (L : ℝ) - ν
          then chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0)
      ≤ (Ca * Real.sqrt p) * (Cb * Real.sqrt p *
          Real.exp (-min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
            ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R))) :=
        mul_le_mul hJ hL (tsum_nonneg hLnn)
          (mul_nonneg hCa.le hsqrt.le)
    _ = Ca * Cb * p *
          Real.exp (-min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
            ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R)) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt p = p :=
          Real.mul_self_sqrt (by positivity)
        linear_combination
          (Ca * Cb * Real.exp (-min ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R ^ 2 / p)
            ((1 / 10 ^ 7 : ℝ) ^ 2 / 8 * R))) * hsq

/-- Fiber partition for length-`p` Hold paths by their sum. -/
lemma hold_event_le (p : ℕ) (cond : ℕ × ℕ → Prop) [DecidablePred cond] :
    (∑' ws : List (ℕ × ℕ),
      if ws.length = p ∧ cond ws.sum
      then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' q : ℕ × ℕ, if cond q then
        (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ ws.sum = q
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        else 0 := by
  set g : (ℕ × ℕ) × List (ℕ × ℕ) → ℝ := fun r =>
    if cond r.1 ∧ r.2.length = p ∧ r.2.sum = r.1
    then (r.2.map (fun v => holdProb v.1 v.2)).prod else 0 with hgdef
  have hg_apply : ∀ r : (ℕ × ℕ) × List (ℕ × ℕ), g r =
      if cond r.1 ∧ r.2.length = p ∧ r.2.sum = r.1
      then (r.2.map (fun v => holdProb v.1 v.2)).prod else 0 :=
    fun r => rfl
  have hgnn : ∀ r, 0 ≤ g r := by
    intro r
    rw [hg_apply]
    split
    · exact holdProb_prod_nonneg r.2
    · exact le_rfl
  have hgsum : Summable g := by
    apply Summable.of_nonneg_of_le (f := fun r : (ℕ × ℕ) × List (ℕ × ℕ) =>
      (if r.2.length = p
        then (r.2.map (fun v => holdProb v.1 v.2)).prod else 0) *
      (if r.1 = r.2.sum then (1:ℝ) else 0)) hgnn _ _
    · intro r
      rw [hg_apply]
      by_cases hr : cond r.1 ∧ r.2.length = p ∧ r.2.sum = r.1
      · rw [if_pos hr, if_pos hr.2.1, if_pos hr.2.2.symm, mul_one]
      · rw [if_neg hr]
        apply mul_nonneg
        · split
          · exact holdProb_prod_nonneg r.2
          · exact le_rfl
        · split <;> norm_num
    · have hswap : Summable (fun r : List (ℕ × ℕ) × (ℕ × ℕ) =>
          (if r.1.length = p
            then (r.1.map (fun v => holdProb v.1 v.2)).prod else 0) *
          (if r.2 = r.1.sum then (1:ℝ) else 0)) := by
        rw [summable_prod_of_nonneg]
        · constructor
          · intro ws
            apply summable_of_ne_finset_zero (s := {ws.sum})
            intro q hq
            simp only [Finset.mem_singleton] at hq
            rw [if_neg hq, mul_zero]
          · have hfun : (fun ws : List (ℕ × ℕ) =>
                ∑' q : ℕ × ℕ,
                  (if ws.length = p
                    then (ws.map (fun v => holdProb v.1 v.2)).prod
                    else 0) *
                  (if q = ws.sum then (1:ℝ) else 0))
              = (fun ws : List (ℕ × ℕ) =>
                  if ws.length = p
                  then (ws.map (fun v => holdProb v.1 v.2)).prod
                  else 0) := by
              funext ws
              rw [tsum_mul_left]
              simp [tsum_ite_eq]
            rw [hfun]
            exact holdProb_list_summable p
        · intro r
          apply mul_nonneg
          · split
            · exact holdProb_prod_nonneg r.1
            · exact le_rfl
          · split <;> norm_num
      have hequiv := (Equiv.prodComm (ℕ × ℕ) (List (ℕ × ℕ))).summable_iff
        (f := fun r : List (ℕ × ℕ) × (ℕ × ℕ) =>
          (if r.1.length = p
            then (r.1.map (fun v => holdProb v.1 v.2)).prod else 0) *
          (if r.2 = r.1.sum then (1:ℝ) else 0))
      exact (hequiv.mpr hswap).congr (fun r => by
        simp [Equiv.prodComm])
  have hinner : ∀ q : ℕ × ℕ, (∑' ws : List (ℕ × ℕ), g (q, ws))
      = if cond q then
          (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ ws.sum = q
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          else 0 := by
    intro q
    by_cases hq : cond q
    · rw [if_pos hq]
      apply tsum_congr
      intro ws
      rw [hg_apply]
      by_cases hws : ws.length = p ∧ ws.sum = q
      · rw [if_pos ⟨hq, hws.1, hws.2⟩, if_pos hws]
      · rw [if_neg (fun h => hws ⟨h.2.1, h.2.2⟩), if_neg hws]
    · rw [if_neg hq]
      refine tsum_congr (fun ws => ?_) |>.trans tsum_zero
      rw [hg_apply, if_neg (fun h => hq h.1)]
  have hfsum : Summable (fun ws : List (ℕ × ℕ) =>
      if ws.length = p ∧ cond ws.sum
      then (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    apply Summable.of_nonneg_of_le _ _ (holdProb_list_summable p)
    · intro ws
      split
      · exact holdProb_prod_nonneg ws
      · exact le_rfl
    · intro ws
      by_cases hws : ws.length = p ∧ cond ws.sum
      · rw [if_pos hws, if_pos hws.1]
      · rw [if_neg hws]
        split
        · exact holdProb_prod_nonneg ws
        · exact le_rfl
  calc (∑' ws : List (ℕ × ℕ),
        if ws.length = p ∧ cond ws.sum
        then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ ∑' r : (ℕ × ℕ) × List (ℕ × ℕ), g r := by
        refine Summable.tsum_le_tsum_of_inj
          (fun ws : List (ℕ × ℕ) => (ws.sum, ws)) ?_ ?_ ?_ hfsum hgsum
        · intro a b h
          exact congrArg Prod.snd h
        · intro r _
          exact hgnn r
        · intro ws
          by_cases hws : ws.length = p ∧ cond ws.sum
          · rw [if_pos hws]
            have : g (ws.sum, ws)
                = (ws.map (fun v => holdProb v.1 v.2)).prod := by
              rw [hg_apply]
              exact if_pos ⟨hws.2, hws.1, rfl⟩
            rw [this]
          · rw [if_neg hws]
            exact hgnn _
    _ = ∑' q : ℕ × ℕ, if cond q then
          (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ ws.sum = q
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          else 0 := by
        rw [hgsum.tsum_prod' (fun q =>
          hgsum.comp_injective (fun a b h => by injection h))]
        exact tsum_congr hinner

set_option maxHeartbeats 3200000 in
/-- Hold-sum rectangle tails (means `(4p, 16p)`): one-sided deviations
of either coordinate of the sum of `p` iid `Hold` steps. -/
lemma hold_tail_le :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ p : ℕ, 1 ≤ p → ∀ R : ℝ, 0 ≤ R →
      (∑' ws : List (ℕ × ℕ),
        if ws.length = p ∧ 16 * (p : ℝ) + R ≤ ((ws.map Prod.snd).sum : ℝ)
        then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ C * Real.exp (-min (κ * R ^ 2 / p) (κ * R)) ∧
      (∑' ws : List (ℕ × ℕ),
        if ws.length = p ∧ 4 * (p : ℝ) + R ≤ ((ws.map Prod.fst).sum : ℝ)
        then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ C * Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := by
  obtain ⟨Cprod, κ, hCprod, hκ, hprod⟩ := env_prod_tail
  refine ⟨10 ^ 11 * Cprod, κ, by positivity, hκ, ?_⟩
  intro p hp R hR
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  -- fiber bound from holdChernoff_explicit + envelope splitting
  have hfiber : ∀ q : ℕ × ℕ,
      (∑' ws : List (ℕ × ℕ),
        if ws.length = p ∧ ws.sum = q
        then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ 10 ^ 11 / (p + 1) *
        (chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p)) *
          chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))) := by
    intro q
    have h := holdChernoff_explicit p hp q.1 q.2
    have hcong : (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ ws.sum = q
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        = ∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ ws.sum = (q.1, q.2)
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
      apply tsum_congr
      intro ws
      by_cases h1 : ws.length = p ∧ ws.sum = q <;>
        by_cases h2 : ws.length = p ∧ ws.sum = (q.1, q.2) <;>
        simp_all [Prod.ext_iff]
    rw [hcong]
    calc (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ ws.sum = (q.1, q.2)
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ 10 ^ 11 * chernoffEnv2 (p : ℝ)
            ((1 / 10 ^ 7 : ℝ) * ((q.1 : ℝ) - 4 * p))
            ((1 / 10 ^ 7 : ℝ) * ((q.2 : ℝ) - 16 * p)) / (p + 1) := h
      _ ≤ 10 ^ 11 / (p + 1) *
            (chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p)) *
              chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))) := by
          have hsplit := chernoffEnv2_le_env_mul hp0
            (1 / 10 ^ 7 : ℝ) ((q.1 : ℝ) - 4 * p) ((q.2 : ℝ) - 16 * p)
          have hcoeff : (0:ℝ) ≤ 10 ^ 11 / (p + 1) := by positivity
          calc 10 ^ 11 * chernoffEnv2 (p : ℝ)
                ((1 / 10 ^ 7 : ℝ) * ((q.1 : ℝ) - 4 * p))
                ((1 / 10 ^ 7 : ℝ) * ((q.2 : ℝ) - 16 * p)) / (p + 1)
              = 10 ^ 11 / (p + 1) * chernoffEnv2 (p : ℝ)
                  ((1 / 10 ^ 7 : ℝ) * ((q.1 : ℝ) - 4 * p))
                  ((1 / 10 ^ 7 : ℝ) * ((q.2 : ℝ) - 16 * p)) := by ring
            _ ≤ 10 ^ 11 / (p + 1) *
                  (chernoffEnv (p : ℝ)
                      (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p)) *
                    chernoffEnv (p : ℝ)
                      (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))) :=
                mul_le_mul_of_nonneg_left hsplit hcoeff
  have henvsum : ∀ μ : ℝ, Summable (fun J : ℕ =>
      chernoffEnv (p : ℝ) (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - μ))) :=
    fun μ => summable_chernoffEnv (by norm_num) (by norm_num) hpR μ
  have htailnn : ∀ ν : ℝ, ∀ L : ℕ, 0 ≤ (if R ≤ (L : ℝ) - ν
      then chernoffEnv (p : ℝ)
        (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0) := by
    intro ν L
    split
    · exact chernoffEnv_nonneg _ _
    · exact le_rfl
  have htailsum : ∀ ν : ℝ, Summable (fun L : ℕ =>
      if R ≤ (L : ℝ) - ν
      then chernoffEnv (p : ℝ)
        (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - ν)) else 0) := by
    intro ν
    apply Summable.of_nonneg_of_le (htailnn ν) _ (henvsum ν)
    intro L
    split
    · exact le_rfl
    · exact chernoffEnv_nonneg _ _
  have hple : (p : ℝ) / (p + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  constructor
  · -- second-coordinate tail
    have hpoint : ∀ q : ℕ × ℕ,
        (if 16 * (p : ℝ) + R ≤ (q.2 : ℝ) then
          (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ ws.sum = q
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          else 0)
        ≤ (10 ^ 11 / (p + 1)) *
          (chernoffEnv (p : ℝ)
              (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p)) *
            (if R ≤ (q.2 : ℝ) - 16 * p
              then chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))
              else 0)) := by
      intro q
      by_cases hq : 16 * (p : ℝ) + R ≤ (q.2 : ℝ)
      · rw [if_pos hq, if_pos (by linarith : R ≤ (q.2 : ℝ) - 16 * p)]
        exact hfiber q
      · rw [if_neg hq]
        apply mul_nonneg (by positivity)
        apply mul_nonneg (chernoffEnv_nonneg _ _) (htailnn _ q.2)
    have hpairsum : Summable (fun q : ℕ × ℕ =>
        chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p)) *
          (if R ≤ (q.2 : ℝ) - 16 * p
            then chernoffEnv (p : ℝ)
              (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))
            else 0)) :=
      (henvsum (4 * p)).mul_of_nonneg (htailsum (16 * p))
        (fun J => chernoffEnv_nonneg _ _) (htailnn _)
    have hleftsum : Summable (fun q : ℕ × ℕ =>
        if 16 * (p : ℝ) + R ≤ (q.2 : ℝ) then
          (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ ws.sum = q
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          else 0) := by
      apply Summable.of_nonneg_of_le _ hpoint
        (hpairsum.mul_left _)
      intro q
      split
      · exact tsum_nonneg (fun ws => by
          split
          · exact holdProb_prod_nonneg ws
          · exact le_rfl)
      · exact le_rfl
    calc (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧
              16 * (p : ℝ) + R ≤ ((ws.map Prod.snd).sum : ℝ)
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        = ∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧
                (fun q : ℕ × ℕ => 16 * (p : ℝ) + R ≤ (q.2 : ℝ)) ws.sum
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
          apply tsum_congr
          intro ws
          by_cases h1 : ws.length = p ∧
              16 * (p : ℝ) + R ≤ ((ws.map Prod.snd).sum : ℝ)
          · rw [if_pos h1, if_pos ⟨h1.1, by
              show 16 * (p : ℝ) + R ≤ (ws.sum.2 : ℝ)
              rw [list_sum_snd]; exact h1.2⟩]
          · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, by
              have hh : 16 * (p : ℝ) + R ≤ (ws.sum.2 : ℝ) := h.2
              rw [list_sum_snd] at hh; exact hh⟩)]
      _ ≤ ∑' q : ℕ × ℕ, if 16 * (p : ℝ) + R ≤ (q.2 : ℝ) then
            (∑' ws : List (ℕ × ℕ),
              if ws.length = p ∧ ws.sum = q
              then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
            else 0 :=
          hold_event_le p (fun q : ℕ × ℕ => 16 * (p : ℝ) + R ≤ (q.2 : ℝ))
      _ ≤ ∑' q : ℕ × ℕ, (10 ^ 11 / (p + 1)) *
            (chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p)) *
              (if R ≤ (q.2 : ℝ) - 16 * p
                then chernoffEnv (p : ℝ)
                  (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))
                else 0)) :=
          Summable.tsum_le_tsum hpoint hleftsum (hpairsum.mul_left _)
      _ = (10 ^ 11 / (p + 1)) *
            ((∑' J : ℕ, chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - 4 * p))) *
              (∑' L : ℕ, if R ≤ (L : ℝ) - 16 * p
                then chernoffEnv (p : ℝ)
                  (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - 16 * p))
                else 0)) := by
          rw [tsum_mul_left,
            (Summable.tsum_mul_tsum (henvsum (4 * p))
              (htailsum (16 * p)) hpairsum).symm]
      _ ≤ (10 ^ 11 / (p + 1)) *
            (Cprod * p * Real.exp (-min (κ * R ^ 2 / p) (κ * R))) :=
          mul_le_mul_of_nonneg_left
            (hprod p hp R (4 * p) (16 * p) hR) (by positivity)
      _ ≤ 10 ^ 11 * Cprod *
            Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := by
          have hexp : (0:ℝ) ≤ Real.exp (-min (κ * R ^ 2 / p) (κ * R)) :=
            Real.exp_nonneg _
          have h1 : (10 ^ 11 / (p + 1)) *
                (Cprod * p * Real.exp (-min (κ * R ^ 2 / p) (κ * R)))
              = (10 ^ 11 * Cprod *
                  Real.exp (-min (κ * R ^ 2 / p) (κ * R))) *
                ((p : ℝ) / (p + 1)) := by
            field_simp
          rw [h1]
          have hnn : (0:ℝ) ≤ 10 ^ 11 * Cprod *
              Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := by positivity
          calc (10 ^ 11 * Cprod *
                Real.exp (-min (κ * R ^ 2 / p) (κ * R))) *
                ((p : ℝ) / (p + 1))
              ≤ (10 ^ 11 * Cprod *
                  Real.exp (-min (κ * R ^ 2 / p) (κ * R))) * 1 :=
                mul_le_mul_of_nonneg_left hple hnn
            _ = 10 ^ 11 * Cprod *
                  Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := mul_one _
  · -- first-coordinate tail
    have hpoint : ∀ q : ℕ × ℕ,
        (if 4 * (p : ℝ) + R ≤ (q.1 : ℝ) then
          (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ ws.sum = q
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          else 0)
        ≤ (10 ^ 11 / (p + 1)) *
          ((if R ≤ (q.1 : ℝ) - 4 * p
              then chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p))
              else 0) *
            chernoffEnv (p : ℝ)
              (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))) := by
      intro q
      by_cases hq : 4 * (p : ℝ) + R ≤ (q.1 : ℝ)
      · rw [if_pos hq, if_pos (by linarith : R ≤ (q.1 : ℝ) - 4 * p)]
        exact hfiber q
      · rw [if_neg hq]
        apply mul_nonneg (by positivity)
        apply mul_nonneg (htailnn _ q.1) (chernoffEnv_nonneg _ _)
    have hpairsum : Summable (fun q : ℕ × ℕ =>
        (if R ≤ (q.1 : ℝ) - 4 * p
            then chernoffEnv (p : ℝ)
              (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p))
            else 0) *
          chernoffEnv (p : ℝ)
            (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))) :=
      (htailsum (4 * p)).mul_of_nonneg (henvsum (16 * p))
        (htailnn _) (fun L => chernoffEnv_nonneg _ _)
    have hleftsum : Summable (fun q : ℕ × ℕ =>
        if 4 * (p : ℝ) + R ≤ (q.1 : ℝ) then
          (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ ws.sum = q
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          else 0) := by
      apply Summable.of_nonneg_of_le _ hpoint
        (hpairsum.mul_left _)
      intro q
      split
      · exact tsum_nonneg (fun ws => by
          split
          · exact holdProb_prod_nonneg ws
          · exact le_rfl)
      · exact le_rfl
    calc (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧
              4 * (p : ℝ) + R ≤ ((ws.map Prod.fst).sum : ℝ)
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        = ∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧
                (fun q : ℕ × ℕ => 4 * (p : ℝ) + R ≤ (q.1 : ℝ)) ws.sum
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
          apply tsum_congr
          intro ws
          by_cases h1 : ws.length = p ∧
              4 * (p : ℝ) + R ≤ ((ws.map Prod.fst).sum : ℝ)
          · rw [if_pos h1, if_pos ⟨h1.1, by
              show 4 * (p : ℝ) + R ≤ (ws.sum.1 : ℝ)
              rw [list_sum_fst]; exact h1.2⟩]
          · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, by
              have hh : 4 * (p : ℝ) + R ≤ (ws.sum.1 : ℝ) := h.2
              rw [list_sum_fst] at hh; exact hh⟩)]
      _ ≤ ∑' q : ℕ × ℕ, if 4 * (p : ℝ) + R ≤ (q.1 : ℝ) then
            (∑' ws : List (ℕ × ℕ),
              if ws.length = p ∧ ws.sum = q
              then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
            else 0 :=
          hold_event_le p (fun q : ℕ × ℕ => 4 * (p : ℝ) + R ≤ (q.1 : ℝ))
      _ ≤ ∑' q : ℕ × ℕ, (10 ^ 11 / (p + 1)) *
            ((if R ≤ (q.1 : ℝ) - 4 * p
                then chernoffEnv (p : ℝ)
                  (((1 / 10 ^ 7 : ℝ) / 2) * ((q.1 : ℝ) - 4 * p))
                else 0) *
              chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((q.2 : ℝ) - 16 * p))) :=
          Summable.tsum_le_tsum hpoint hleftsum (hpairsum.mul_left _)
      _ = (10 ^ 11 / (p + 1)) *
            ((∑' J : ℕ, if R ≤ (J : ℝ) - 4 * p
                then chernoffEnv (p : ℝ)
                  (((1 / 10 ^ 7 : ℝ) / 2) * ((J : ℝ) - 4 * p))
                else 0) *
              (∑' L : ℕ, chernoffEnv (p : ℝ)
                (((1 / 10 ^ 7 : ℝ) / 2) * ((L : ℝ) - 16 * p)))) := by
          rw [tsum_mul_left,
            (Summable.tsum_mul_tsum (htailsum (4 * p))
              (henvsum (16 * p)) hpairsum).symm]
      _ ≤ (10 ^ 11 / (p + 1)) *
            (Cprod * p * Real.exp (-min (κ * R ^ 2 / p) (κ * R))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := hprod p hp R (16 * p) (4 * p) hR
          exact (mul_comm _ _).le.trans h
      _ ≤ 10 ^ 11 * Cprod *
            Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := by
          have h1 : (10 ^ 11 / (p + 1)) *
                (Cprod * p * Real.exp (-min (κ * R ^ 2 / p) (κ * R)))
              = (10 ^ 11 * Cprod *
                  Real.exp (-min (κ * R ^ 2 / p) (κ * R))) *
                ((p : ℝ) / (p + 1)) := by
            field_simp
          rw [h1]
          have hnn : (0:ℝ) ≤ 10 ^ 11 * Cprod *
              Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := by positivity
          calc (10 ^ 11 * Cprod *
                Real.exp (-min (κ * R ^ 2 / p) (κ * R))) *
                ((p : ℝ) / (p + 1))
              ≤ (10 ^ 11 * Cprod *
                  Real.exp (-min (κ * R ^ 2 / p) (κ * R))) * 1 :=
                mul_le_mul_of_nonneg_left hple hnn
            _ = 10 ^ 11 * Cprod *
                  Real.exp (-min (κ * R ^ 2 / p) (κ * R)) := mul_one _

/-- Summability of a split-event summand over path pairs. -/
lemma summable_split_event (s p : ℕ)
    (P : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    [∀ us ws, Decidable (P us ws)] :
    Summable (fun q : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
          P q.1 q.2
      then (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod else 0) := by
  apply Summable.of_nonneg_of_le _ _
    (summable_firstPass_split_pair s p (fun _ => True))
  · intro q
    split
    · exact mul_nonneg (holdProb_prod_nonneg q.1)
        (holdProb_prod_nonneg q.2)
    · exact le_rfl
  · intro q
    by_cases hq : firstPassIdx s q.1 = some q.1.length ∧
        q.2.length = p ∧ P q.1 q.2
    · rw [if_pos hq, if_pos ⟨hq.1, hq.2.1, trivial⟩]
    · rw [if_neg hq]
      split
      · exact mul_nonneg (holdProb_prod_nonneg q.1)
          (holdProb_prod_nonneg q.2)
      · exact le_rfl

/-- Nested split tsum equals pair split tsum. -/
lemma split_tsum_eq_pair (s p : ℕ)
    (P : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    [∀ us ws, Decidable (P us ws)] :
    (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ P us ws
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    = ∑' q : List (ℕ × ℕ) × List (ℕ × ℕ),
      if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
          P q.1 q.2
      then (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 :=
  ((summable_split_event s p P).tsum_prod' (fun us =>
    (summable_split_event s p P).comp_injective
      (fun a b h => by injection h))).symm

set_option maxHeartbeats 1600000 in
/-- Union bound over the `(us, ws)` split. -/
lemma split_event_le (s p : ℕ)
    (P Q : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    [∀ us ws, Decidable (P us ws)] [∀ us ws, Decidable (Q us ws)] :
    (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧
          (P us ws ∨ Q us ws)
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧ P us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0) +
      (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧ Q us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
  rw [split_tsum_eq_pair, split_tsum_eq_pair, split_tsum_eq_pair,
    ← Summable.tsum_add (summable_split_event s p P)
      (summable_split_event s p Q)]
  refine Summable.tsum_le_tsum (fun q => ?_)
    (summable_split_event s p (fun us ws => P us ws ∨ Q us ws))
    ((summable_split_event s p P).add (summable_split_event s p Q))
  by_cases hq : firstPassIdx s q.1 = some q.1.length ∧
      q.2.length = p ∧ (P q.1 q.2 ∨ Q q.1 q.2)
  · rw [if_pos hq]
    have hnn : 0 ≤ (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod :=
      mul_nonneg (holdProb_prod_nonneg q.1) (holdProb_prod_nonneg q.2)
    rcases hq.2.2 with hP | hQ
    · rw [if_pos (show firstPassIdx s q.1 = some q.1.length ∧
            q.2.length = p ∧ P q.1 q.2 from ⟨hq.1, hq.2.1, hP⟩)]
      have h2 : 0 ≤ (if firstPassIdx s q.1 = some q.1.length ∧
            q.2.length = p ∧ Q q.1 q.2
          then (q.1.map (fun v => holdProb v.1 v.2)).prod *
            (q.2.map (fun v => holdProb v.1 v.2)).prod else 0) := by
        split
        · exact hnn
        · exact le_rfl
      linarith
    · rw [if_pos (show firstPassIdx s q.1 = some q.1.length ∧
            q.2.length = p ∧ Q q.1 q.2 from ⟨hq.1, hq.2.1, hQ⟩)]
      have h2 : 0 ≤ (if firstPassIdx s q.1 = some q.1.length ∧
            q.2.length = p ∧ P q.1 q.2
          then (q.1.map (fun v => holdProb v.1 v.2)).prod *
            (q.2.map (fun v => holdProb v.1 v.2)).prod else 0) := by
        split
        · exact hnn
        · exact le_rfl
      linarith
  · rw [if_neg hq]
    have hnn : ∀ (R : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
        [∀ us ws, Decidable (R us ws)], 0 ≤
        (if firstPassIdx s q.1 = some q.1.length ∧
            q.2.length = p ∧ R q.1 q.2
          then (q.1.map (fun v => holdProb v.1 v.2)).prod *
            (q.2.map (fun v => holdProb v.1 v.2)).prod else 0) := by
      intro R _
      split
      · exact mul_nonneg (holdProb_prod_nonneg q.1)
          (holdProb_prod_nonneg q.2)
      · exact le_rfl
    have h1 := hnn P
    have h2 := hnn Q
    linarith

/-- Monotonicity of the split tsum in the event predicate. -/
lemma split_event_mono (s p : ℕ)
    (P Q : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    [∀ us ws, Decidable (P us ws)] [∀ us ws, Decidable (Q us ws)]
    (h : ∀ us ws, P us ws → Q us ws) :
    (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ P us ws
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ Q us ws
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  rw [split_tsum_eq_pair, split_tsum_eq_pair]
  refine Summable.tsum_le_tsum (fun q => ?_)
    (summable_split_event s p P) (summable_split_event s p Q)
  by_cases hq : firstPassIdx s q.1 = some q.1.length ∧
      q.2.length = p ∧ P q.1 q.2
  · rw [if_pos hq, if_pos ⟨hq.1, hq.2.1, h q.1 q.2 hq.2.2⟩]
  · rw [if_neg hq]
    split
    · exact mul_nonneg (holdProb_prod_nonneg q.1)
        (holdProb_prod_nonneg q.2)
    · exact le_rfl

/-- Split event depending only on `us` is bounded by the `us`
marginal (the `ws` mass at length `p` is `1`). -/
lemma split_tsum_us_le (s p : ℕ) (P : List (ℕ × ℕ) → Prop)
    [DecidablePred P] :
    (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ P us
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' us : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ P us
      then (us.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  apply le_of_eq
  apply tsum_congr
  intro us
  by_cases hus : firstPassIdx s us = some us.length ∧ P us
  · rw [if_pos hus]
    have hcong : (∑' ws : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length ∧ ws.length = p ∧ P us
          then (us.map (fun v => holdProb v.1 v.2)).prod *
            (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        = (us.map (fun v => holdProb v.1 v.2)).prod *
          ∑' ws : List (ℕ × ℕ),
            if ws.length = p
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro ws
      by_cases hlen : ws.length = p
      · rw [if_pos ⟨hus.1, hlen, hus.2⟩, if_pos hlen]
      · rw [if_neg (fun hh => hlen hh.2.1), if_neg hlen, mul_zero]
    rw [hcong, (holdProb_list_mass p).2, mul_one]
  · rw [if_neg hus]
    refine tsum_congr (fun ws => ?_) |>.trans tsum_zero
    rw [if_neg (fun hh => hus ⟨hh.1, hh.2.2⟩)]

/-- Split event depending only on `ws` is bounded by the `ws`
marginal (the `us` first-passage mass is `≤ 1`). -/
lemma split_tsum_ws_le (s p : ℕ) (Q : List (ℕ × ℕ) → Prop)
    [DecidablePred Q] :
    (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ Q ws
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' ws : List (ℕ × ℕ),
      if ws.length = p ∧ Q ws
      then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  have hinner : ∀ us : List (ℕ × ℕ),
      (∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧ Q ws
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      = (if firstPassIdx s us = some us.length
          then (us.map (fun v => holdProb v.1 v.2)).prod else 0) *
        (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ Q ws
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    intro us
    by_cases hus : firstPassIdx s us = some us.length
    · rw [if_pos hus, ← tsum_mul_left]
      apply tsum_congr
      intro ws
      by_cases hws : ws.length = p ∧ Q ws
      · rw [if_pos ⟨hus, hws.1, hws.2⟩, if_pos hws]
      · rw [if_neg (fun hh => hws ⟨hh.2.1, hh.2.2⟩), if_neg hws,
          mul_zero]
    · rw [if_neg hus, zero_mul]
      refine tsum_congr (fun ws => ?_) |>.trans tsum_zero
      rw [if_neg (fun hh => hus hh.1)]
  rw [tsum_congr hinner, tsum_mul_right]
  have hmass : (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ 1 := firstPassMass_le_one s
  have hwsnn : 0 ≤ ∑' ws : List (ℕ × ℕ),
      if ws.length = p ∧ Q ws
      then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 :=
    tsum_nonneg (fun ws => by
      split
      · exact holdProb_prod_nonneg ws
      · exact le_rfl)
  calc (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0) *
        (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ Q ws
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ 1 * (∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ Q ws
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0) :=
        mul_le_mul_of_nonneg_right hmass hwsnn
    _ = ∑' ws : List (ℕ × ℕ),
          if ws.length = p ∧ Q ws
          then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 :=
        one_mul _

set_option maxHeartbeats 3200000 in
/-- Exceptional-event bound: overshoot `L ≥ s + B·A²(1+p)` or
deviation `|J − s/4| ≥ D = s/log²(s+2)` is exponentially unlikely in
the split coordinates. -/
lemma exceptional_bound :
    ∃ C₁ c₁ C₂ c₂ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < C₂ ∧ 0 < c₂ ∧
    ∀ s : ℕ, 1 ≤ s → ∀ p : ℕ, ∀ A B : ℝ, 1 ≤ A → 64 ≤ B →
      4 * (p : ℝ) ≤ ((s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2) / 4 →
      (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            ((s : ℝ) + B * A ^ 2 * (1 + p) ≤
                (us.sum.2 : ℝ) + (ws.sum.2 : ℝ) ∨
              (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2 ≤
                |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) - s / 4|)
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ C₁ * Real.exp (-c₁ * B * A ^ 2 * (1 + p)) +
        C₂ * Real.exp (-c₂ * (s : ℝ) /
          (Real.log ((s : ℝ) + 2)) ^ 4) := by
  obtain ⟨Co, co, hCo, hco, hover⟩ := firstPass_overshoot_le
  obtain ⟨Cd, cd, hCd, hcd, hdev⟩ := firstPass_dev_le
  obtain ⟨Ch, κ, hCh, hκ, hhold⟩ := hold_tail_le
  refine ⟨Co + Ch, min co (κ / 4), Cd + Ch, min (cd / 2) (κ / 4),
    by linarith, lt_min hco (by linarith), by linarith,
    lt_min (by linarith) (by linarith), ?_⟩
  intro s hs p A B hA hB hpD
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs
  set T : ℝ := B * A ^ 2 * (1 + p) with hTdef
  set D : ℝ := (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2 with hDdef
  have hlog : 1 ≤ Real.log ((s : ℝ) + 2) := by
    have h1 : (1:ℝ) < Real.log ((s : ℝ) + 2) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have h2 := Real.exp_one_lt_d9
      linarith
    linarith
  have hDpos : 0 < D := by
    rw [hDdef]
    positivity
  have hA2 : (1:ℝ) ≤ A ^ 2 := by nlinarith
  have hTge : 64 * (1 + (p : ℝ)) ≤ T := by
    rw [hTdef]
    have hBA : (64:ℝ) ≤ B * A ^ 2 := by
      calc (64:ℝ) = 64 * 1 := by ring
        _ ≤ B * A ^ 2 :=
            mul_le_mul hB hA2 (by norm_num) (by linarith)
    calc 64 * (1 + (p : ℝ)) ≤ (B * A ^ 2) * (1 + (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hBA (by positivity)
      _ = B * A ^ 2 * (1 + p) := by ring
  have hTpos : 0 < T := by
    have : (0:ℝ) < 1 + p := by positivity
    linarith
  -- overshoot bound
  have hover_bound :
      (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            (s : ℝ) + T ≤ (us.sum.2 : ℝ) + (ws.sum.2 : ℝ)
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ Co * Real.exp (-min co (κ / 4) * T) +
        Ch * Real.exp (-min co (κ / 4) * T) := by
    have hus : (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length ∧ ws.length = p ∧
              (s : ℝ) + T / 2 ≤ (us.sum.2 : ℝ)
          then (us.map (fun v => holdProb v.1 v.2)).prod *
            (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ Co * Real.exp (-min co (κ / 4) * T) := by
      calc _ ≤ ∑' us : List (ℕ × ℕ),
              if firstPassIdx s us = some us.length ∧
                  (s : ℝ) + T / 2 ≤ (us.sum.2 : ℝ)
              then (us.map (fun v => holdProb v.1 v.2)).prod else 0 :=
            split_tsum_us_le s p _
        _ ≤ Co * Real.exp (-co * T) := hover s hs T hTpos.le
        _ ≤ Co * Real.exp (-min co (κ / 4) * T) := by
            apply mul_le_mul_of_nonneg_left _ hCo.le
            apply Real.exp_le_exp.mpr
            have h1 : min co (κ / 4) ≤ co := min_le_left _ _
            nlinarith [mul_le_mul_of_nonneg_right h1 hTpos.le]
    have hws : (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length ∧ ws.length = p ∧
              16 * (p : ℝ) + T / 4 ≤ (ws.sum.2 : ℝ)
          then (us.map (fun v => holdProb v.1 v.2)).prod *
            (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ Ch * Real.exp (-min co (κ / 4) * T) := by
      have hmarg : (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ 16 * (p : ℝ) + T / 4 ≤ (ws.sum.2 : ℝ)
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          = ∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧
                16 * (p : ℝ) + T / 4 ≤ ((ws.map Prod.snd).sum : ℝ)
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
        apply tsum_congr
        intro ws
        by_cases h1 : ws.length = p ∧
            16 * (p : ℝ) + T / 4 ≤ (ws.sum.2 : ℝ)
        · rw [if_pos h1, if_pos ⟨h1.1, by
            rw [← list_sum_snd]; exact h1.2⟩]
        · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, by
            rw [list_sum_snd]; exact h.2⟩)]
      calc _ ≤ ∑' ws : List (ℕ × ℕ),
              if ws.length = p ∧ 16 * (p : ℝ) + T / 4 ≤ (ws.sum.2 : ℝ)
              then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 :=
            split_tsum_ws_le s p _
        _ = ∑' ws : List (ℕ × ℕ),
              if ws.length = p ∧
                  16 * (p : ℝ) + T / 4 ≤ ((ws.map Prod.snd).sum : ℝ)
              then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 :=
            hmarg
        _ ≤ Ch * Real.exp (-min co (κ / 4) * T) := by
            by_cases hp0 : p = 0
            · subst hp0
              have hzero : (∑' ws : List (ℕ × ℕ),
                    if ws.length = 0 ∧
                        16 * ((0 : ℕ) : ℝ) + T / 4 ≤
                          ((ws.map Prod.snd).sum : ℝ)
                    then (ws.map (fun v => holdProb v.1 v.2)).prod
                    else 0) ≤ 0 := by
                calc _ ≤ ∑' _ws : List (ℕ × ℕ), (0 : ℝ) := by
                      refine Summable.tsum_le_tsum (fun ws => ?_)
                        ?_ summable_zero
                      · by_cases hws : ws.length = 0 ∧
                            16 * ((0 : ℕ) : ℝ) + T / 4 ≤
                              ((ws.map Prod.snd).sum : ℝ)
                        · exfalso
                          have hnil : ws = [] :=
                            List.eq_nil_of_length_eq_zero hws.1
                          subst hnil
                          simp at hws
                          linarith
                        · rw [if_neg hws]
                      · apply Summable.of_nonneg_of_le _ _
                          (holdProb_list_summable 0)
                        · intro ws
                          split
                          · exact holdProb_prod_nonneg ws
                          · exact le_rfl
                        · intro ws
                          by_cases hws : ws.length = 0 ∧
                              16 * ((0 : ℕ) : ℝ) + T / 4 ≤
                                ((ws.map Prod.snd).sum : ℝ)
                          · rw [if_pos hws, if_pos hws.1]
                          · rw [if_neg hws]
                            split
                            · exact holdProb_prod_nonneg ws
                            · exact le_rfl
                  _ = 0 := tsum_zero
              refine le_trans hzero ?_
              positivity
            · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
              have h := (hhold p hp (T / 4) (by linarith)).1
              refine le_trans h ?_
              apply mul_le_mul_of_nonneg_left _ hCh.le
              apply Real.exp_le_exp.mpr
              have hmin : κ * T / 4 ≤ min (κ * (T / 4) ^ 2 / p)
                  (κ * (T / 4)) := by
                apply le_min
                · have hTp : (p : ℝ) ≤ T / 4 := by
                    have : (0:ℝ) ≤ p := Nat.cast_nonneg p
                    linarith
                  have hp0' : (0:ℝ) < p := by exact_mod_cast hp
                  rw [le_div_iff₀ hp0']
                  have hle : κ * T / 4 * (p : ℝ) ≤ κ * T / 4 * (T / 4) :=
                    mul_le_mul_of_nonneg_left hTp (by positivity)
                  nlinarith [hle]
                · linarith
              have hc1 : min co (κ / 4) ≤ κ / 4 := min_le_right _ _
              nlinarith [mul_le_mul_of_nonneg_right hc1 hTpos.le]
    calc _ ≤ (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                ((s : ℝ) + T / 2 ≤ (us.sum.2 : ℝ) ∨
                  16 * (p : ℝ) + T / 4 ≤ (ws.sum.2 : ℝ))
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
          refine split_event_mono s p _ _ (fun us ws h => ?_)
          by_contra hcon
          push_neg at hcon
          have hpnn : (0:ℝ) ≤ p := Nat.cast_nonneg p
          linarith [hTge]
      _ ≤ (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                (s : ℝ) + T / 2 ≤ (us.sum.2 : ℝ)
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) +
          (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                16 * (p : ℝ) + T / 4 ≤ (ws.sum.2 : ℝ)
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) :=
          split_event_le s p _ _
      _ ≤ Co * Real.exp (-min co (κ / 4) * T) +
            Ch * Real.exp (-min co (κ / 4) * T) :=
          add_le_add hus hws
  -- deviation bound
  have hdev_bound :
      (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            D ≤ |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) - s / 4|
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ Cd * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
            (Real.log ((s : ℝ) + 2)) ^ 4) +
        Ch * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
            (Real.log ((s : ℝ) + 2)) ^ 4) := by
    have hL2 : (1:ℝ) ≤ (Real.log ((s : ℝ) + 2)) ^ 2 := by
      nlinarith [hlog]
    have hL24 : (Real.log ((s : ℝ) + 2)) ^ 2
        ≤ (Real.log ((s : ℝ) + 2)) ^ 4 := by
      have h := pow_le_pow_right₀ hlog (by norm_num : 2 ≤ 4)
      simpa using h
    have hsL : (0:ℝ) ≤ (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 4 := by
      positivity
    have hus : (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length ∧ ws.length = p ∧
              D / 2 ≤ |(us.sum.1 : ℝ) - s / 4|
          then (us.map (fun v => holdProb v.1 v.2)).prod *
            (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ Cd * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
            (Real.log ((s : ℝ) + 2)) ^ 4) := by
      calc _ ≤ ∑' us : List (ℕ × ℕ),
              if firstPassIdx s us = some us.length ∧
                  D / 2 ≤ |(us.sum.1 : ℝ) - s / 4|
              then (us.map (fun v => holdProb v.1 v.2)).prod else 0 :=
            split_tsum_us_le s p _
        _ ≤ Cd * Real.exp (-min (cd * D ^ 2 / (s + 1)) (cd * D)) :=
            hdev s hs D hDpos.le
        _ ≤ Cd * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
              (Real.log ((s : ℝ) + 2)) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ hCd.le
            apply Real.exp_le_exp.mpr
            have hc2 : min (cd / 2) (κ / 4) ≤ cd / 2 := min_le_left _ _
            have hD2 : (s : ℝ) / (2 * (Real.log ((s : ℝ) + 2)) ^ 4)
                ≤ D ^ 2 / (s + 1) := by
              rw [hDdef, div_le_div_iff₀ (by positivity)
                (by positivity : (0:ℝ) < (s : ℝ) + 1)]
              have hLpos : (0:ℝ) < Real.log ((s : ℝ) + 2) := by linarith
              have e1 : ((s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2) ^ 2 *
                    (2 * (Real.log ((s : ℝ) + 2)) ^ 4)
                  = 2 * (s : ℝ) ^ 2 := by
                field_simp
              have hss : (s : ℝ) * ((s : ℝ) + 1) ≤ 2 * (s : ℝ) ^ 2 := by
                nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s)
                  (by linarith : (0:ℝ) ≤ (s : ℝ) - 1)]
              linarith [e1, hss]
            have hD1 : (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 4 ≤ D := by
              rw [hDdef]
              exact div_le_div_of_nonneg_left (by positivity)
                (by positivity) hL24
            have hmin : min (cd / 2) (κ / 4) * (s : ℝ) /
                  (Real.log ((s : ℝ) + 2)) ^ 4
                ≤ min (cd * D ^ 2 / (s + 1)) (cd * D) := by
              apply le_min
              · have h1 : min (cd / 2) (κ / 4) * (s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4
                    ≤ (cd / 2) * ((s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4) := by
                  rw [mul_div_assoc]
                  exact mul_le_mul_of_nonneg_right hc2 hsL
                have h2 : (cd / 2) * ((s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4)
                    ≤ cd * (D ^ 2 / (s + 1)) := by
                  have h3 : (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 4
                      ≤ 2 * (D ^ 2 / (s + 1)) := by
                    have heq : (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 4
                        = 2 * ((s : ℝ) /
                          (2 * (Real.log ((s : ℝ) + 2)) ^ 4)) := by ring
                    linarith [hD2]
                  nlinarith [mul_le_mul_of_nonneg_left h3
                    (by linarith : (0:ℝ) ≤ cd / 2)]
                have h4 : cd * (D ^ 2 / (s + 1))
                    = cd * D ^ 2 / (s + 1) := by ring
                linarith
              · have h1 : min (cd / 2) (κ / 4) * (s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4
                    ≤ (cd / 2) * ((s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4) := by
                  rw [mul_div_assoc]
                  exact mul_le_mul_of_nonneg_right hc2 hsL
                have h5 : (cd / 2) * ((s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4)
                    ≤ cd * ((s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4) :=
                  mul_le_mul_of_nonneg_right (by linarith) hsL
                linarith [h1, h5,
                  mul_le_mul_of_nonneg_left hD1 hcd.le]
            have heq : -min (cd / 2) (κ / 4) * (s : ℝ) /
                  (Real.log ((s : ℝ) + 2)) ^ 4
                = -(min (cd / 2) (κ / 4) * (s : ℝ) /
                  (Real.log ((s : ℝ) + 2)) ^ 4) := by ring
            rw [heq]
            linarith [hmin]
    have hws : (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length ∧ ws.length = p ∧
              4 * (p : ℝ) + D / 4 ≤ (ws.sum.1 : ℝ)
          then (us.map (fun v => holdProb v.1 v.2)).prod *
            (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
        ≤ Ch * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
            (Real.log ((s : ℝ) + 2)) ^ 4) := by
      have hmarg : (∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧ 4 * (p : ℝ) + D / 4 ≤ (ws.sum.1 : ℝ)
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
          = ∑' ws : List (ℕ × ℕ),
            if ws.length = p ∧
                4 * (p : ℝ) + D / 4 ≤ ((ws.map Prod.fst).sum : ℝ)
            then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
        apply tsum_congr
        intro ws
        by_cases h1 : ws.length = p ∧
            4 * (p : ℝ) + D / 4 ≤ (ws.sum.1 : ℝ)
        · rw [if_pos h1, if_pos ⟨h1.1, by
            rw [← list_sum_fst]; exact h1.2⟩]
        · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, by
            rw [list_sum_fst]; exact h.2⟩)]
      calc _ ≤ ∑' ws : List (ℕ × ℕ),
              if ws.length = p ∧ 4 * (p : ℝ) + D / 4 ≤ (ws.sum.1 : ℝ)
              then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 :=
            split_tsum_ws_le s p _
        _ = ∑' ws : List (ℕ × ℕ),
              if ws.length = p ∧
                  4 * (p : ℝ) + D / 4 ≤ ((ws.map Prod.fst).sum : ℝ)
              then (ws.map (fun v => holdProb v.1 v.2)).prod else 0 :=
            hmarg
        _ ≤ Ch * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
              (Real.log ((s : ℝ) + 2)) ^ 4) := by
            by_cases hp0 : p = 0
            · subst hp0
              have hzero : (∑' ws : List (ℕ × ℕ),
                    if ws.length = 0 ∧
                        4 * ((0 : ℕ) : ℝ) + D / 4 ≤
                          ((ws.map Prod.fst).sum : ℝ)
                    then (ws.map (fun v => holdProb v.1 v.2)).prod
                    else 0) ≤ 0 := by
                calc _ ≤ ∑' _ws : List (ℕ × ℕ), (0 : ℝ) := by
                      refine Summable.tsum_le_tsum (fun ws => ?_)
                        ?_ summable_zero
                      · by_cases hws : ws.length = 0 ∧
                            4 * ((0 : ℕ) : ℝ) + D / 4 ≤
                              ((ws.map Prod.fst).sum : ℝ)
                        · exfalso
                          have hnil : ws = [] :=
                            List.eq_nil_of_length_eq_zero hws.1
                          subst hnil
                          simp at hws
                          linarith
                        · rw [if_neg hws]
                      · apply Summable.of_nonneg_of_le _ _
                          (holdProb_list_summable 0)
                        · intro ws
                          split
                          · exact holdProb_prod_nonneg ws
                          · exact le_rfl
                        · intro ws
                          by_cases hws : ws.length = 0 ∧
                              4 * ((0 : ℕ) : ℝ) + D / 4 ≤
                                ((ws.map Prod.fst).sum : ℝ)
                          · rw [if_pos hws, if_pos hws.1]
                          · rw [if_neg hws]
                            split
                            · exact holdProb_prod_nonneg ws
                            · exact le_rfl
                  _ = 0 := tsum_zero
              refine le_trans hzero ?_
              positivity
            · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
              have h := (hhold p hp (D / 4) (by linarith)).2
              refine le_trans h ?_
              apply mul_le_mul_of_nonneg_left _ hCh.le
              apply Real.exp_le_exp.mpr
              have hpD' : 4 * (p : ℝ) ≤ D / 4 := hpD
              have hmin : κ * D / 4 ≤ min (κ * (D / 4) ^ 2 / p)
                  (κ * (D / 4)) := by
                apply le_min
                · have hp0' : (0:ℝ) < p := by exact_mod_cast hp
                  rw [le_div_iff₀ hp0']
                  have hle : κ * D / 4 * (p : ℝ)
                      ≤ κ * D / 4 * (D / 16) :=
                    mul_le_mul_of_nonneg_left (by linarith)
                      (by positivity)
                  nlinarith [hle, hκ.le, hDpos.le, sq_nonneg D]
                · linarith
              have hc2 : min (cd / 2) (κ / 4) ≤ κ / 4 := min_le_right _ _
              have hκD : min (cd / 2) (κ / 4) * (s : ℝ) /
                    (Real.log ((s : ℝ) + 2)) ^ 4
                  ≤ κ * D / 4 := by
                have h1 : min (cd / 2) (κ / 4) * (s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4
                    ≤ (κ / 4) * ((s : ℝ) /
                      (Real.log ((s : ℝ) + 2)) ^ 4) := by
                  rw [mul_div_assoc]
                  exact mul_le_mul_of_nonneg_right hc2 hsL
                have h2 : (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 4 ≤ D := by
                  rw [hDdef]
                  exact div_le_div_of_nonneg_left (by positivity)
                    (by positivity) hL24
                have h3 := mul_le_mul_of_nonneg_left h2
                  (by linarith : (0:ℝ) ≤ κ / 4)
                linarith [h1, h3]
              have heq : -min (cd / 2) (κ / 4) * (s : ℝ) /
                    (Real.log ((s : ℝ) + 2)) ^ 4
                  = -(min (cd / 2) (κ / 4) * (s : ℝ) /
                    (Real.log ((s : ℝ) + 2)) ^ 4) := by ring
              rw [heq]
              linarith [hmin, hκD]
    calc _ ≤ (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                (D / 2 ≤ |(us.sum.1 : ℝ) - s / 4| ∨
                  4 * (p : ℝ) + D / 4 ≤ (ws.sum.1 : ℝ))
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
          refine split_event_mono s p _ _ (fun us ws h => ?_)
          by_contra hcon
          push_neg at hcon
          have h1 : |(us.sum.1 : ℝ) - s / 4| < D / 2 := hcon.1
          have h2 : (ws.sum.1 : ℝ) < 4 * (p : ℝ) + D / 4 := hcon.2
          have h3 : (ws.sum.1 : ℝ) ≥ 0 := by positivity
          rw [abs_lt] at h1
          have habs : |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) - s / 4| < D := by
            rw [abs_lt]
            constructor <;> linarith [hpD]
          linarith
      _ ≤ (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                D / 2 ≤ |(us.sum.1 : ℝ) - s / 4|
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) +
          (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                4 * (p : ℝ) + D / 4 ≤ (ws.sum.1 : ℝ)
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) :=
          split_event_le s p _ _
      _ ≤ Cd * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
              (Real.log ((s : ℝ) + 2)) ^ 4) +
            Ch * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
              (Real.log ((s : ℝ) + 2)) ^ 4) :=
          add_le_add hus hws
  calc (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            ((s : ℝ) + T ≤ (us.sum.2 : ℝ) + (ws.sum.2 : ℝ) ∨
              D ≤ |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) - s / 4|)
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                (s : ℝ) + T ≤ (us.sum.2 : ℝ) + (ws.sum.2 : ℝ)
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) +
          (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx s us = some us.length ∧ ws.length = p ∧
                D ≤ |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) - s / 4|
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0) :=
        split_event_le s p _ _
    _ ≤ (Co * Real.exp (-min co (κ / 4) * T) +
            Ch * Real.exp (-min co (κ / 4) * T)) +
          (Cd * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
              (Real.log ((s : ℝ) + 2)) ^ 4) +
            Ch * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
              (Real.log ((s : ℝ) + 2)) ^ 4)) :=
        add_le_add hover_bound hdev_bound
    _ = (Co + Ch) * Real.exp (-min co (κ / 4) * B * A ^ 2 * (1 + p)) +
          (Cd + Ch) * Real.exp (-min (cd / 2) (κ / 4) * (s : ℝ) /
            (Real.log ((s : ℝ) + 2)) ^ 4) := by
        rw [hTdef]
        ring

/-! ### Step C1 (rebuild): glue + separated envelope sum -/

lemma dev_le_of_large {s : ℝ} (hs : 1000 ≤ s) :
    s / (Real.log (s + 2)) ^ 2 ≤ s / 36 ∧
      s / (Real.log (s + 2)) ^ 2 < 0.065 * s := by
  have hexp : Real.exp 6 < s + 2 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlt : (Real.exp 1) ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ h1 hpos.le (by norm_num)
    rw [h6]
    norm_num at hlt ⊢
    linarith
  have hlog : 6 < Real.log (s + 2) := by
    have h := Real.log_lt_log (Real.exp_pos 6) hexp
    rwa [Real.log_exp] at h
  have hs0 : 0 < s := by linarith
  have hden : (36 : ℝ) ≤ (Real.log (s + 2)) ^ 2 := by nlinarith
  constructor
  · exact div_le_div_of_nonneg_left hs0.le (by norm_num) hden
  · have h := div_le_div_of_nonneg_left hs0.le (by norm_num) hden
    linarith

/-- Glue for Claim A: a point at the typical first-passage horizontal
position lies in `Δ`'s top row, with room `T` to its right.  The
hypotheses `D ≤ s/20` and `T ≤ s/8` are what assembly discharges from
`dev_le_of_large` and the trivial-regime complement. -/
lemma glue_top_row {Δ : ℕ × ℤ × ℝ} {j x : ℕ} {l : ℤ} {s T D : ℝ}
    (hmem : (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2)
    (hs : s = (Δ.2.1 : ℝ) - l) (hs0 : 0 ≤ s)
    (hD : D ≤ s / 20) (hT : T ≤ s / 8)
    (hx : |(x : ℝ) - ((j : ℝ) + s / 4)| < D) :
    (x, Δ.2.1) ∈ triangle Δ.1 Δ.2.1 Δ.2.2 ∧
      (Δ.1 : ℝ) + T ≤ x := by
  obtain ⟨hj1, hl1, htri⟩ := hmem
  have h2 := log_two_bounds
  have h9 := log_nine_bounds
  have hxlo : (j : ℝ) + s / 4 - D < x := by
    have := neg_lt_of_abs_lt hx
    linarith
  have hxhi : (x : ℝ) < j + s / 4 + D := by
    have := lt_of_abs_lt hx
    linarith
  have hxj : (j : ℝ) ≤ x := by linarith
  have hxΔ : Δ.1 ≤ x := le_trans hj1 (by exact_mod_cast hxj)
  refine ⟨⟨hxΔ, le_rfl, ?_⟩, ?_⟩
  · simp only [Prod.fst, Prod.snd]
    push_cast
    have hmain : ((x : ℝ) - j) * Real.log 9 ≤ s * Real.log 2 := by
      have h1 : (x : ℝ) - j < 0.30 * s := by linarith
      have hlog9 : 0 < Real.log 9 := by linarith
      calc ((x : ℝ) - j) * Real.log 9
          ≤ (0.30 * s) * Real.log 9 :=
            mul_le_mul_of_nonneg_right h1.le hlog9.le
        _ ≤ s * Real.log 2 := by nlinarith [hs0, h2.1, h9.2]
    push_cast at htri
    rw [← hs] at htri
    have hexpand : ((x : ℝ) - Δ.1) * Real.log 9 =
        ((j : ℝ) - Δ.1) * Real.log 9 + ((x : ℝ) - j) * Real.log 9 := by
      ring
    rw [hexpand]
    have hzero : ((Δ.2.1 : ℝ) - Δ.2.1) * Real.log 2 = 0 := by ring
    rw [hzero, add_zero]
    linarith
  · have hjΔ : (Δ.1 : ℝ) ≤ j := by exact_mod_cast hj1
    linarith

/-- Summing Lemma 7.7 over the overshoot coordinate `L`: the total
first-passage mass at horizontal position `J` is envelope-shaped. -/
lemma firstPassProb_sum_L_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ s J : ℕ,
      (∑' L : ℕ, if s < L then firstPassProb s J L else 0) ≤
        C / Real.sqrt (1 + s) *
          chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) := by
  obtain ⟨C₇, c, hC₇, hc0, hc1, h₇⟩ := firstPassProb_le_env
  refine ⟨16 * C₇ / c, c, by positivity, hc0, hc1, ?_⟩
  intro s J
  set A : ℝ := C₇ / Real.sqrt (1 + s) *
    chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) with hAdef
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg (div_nonneg hC₇.le (Real.sqrt_nonneg _))
      (chernoffEnv_nonneg _ _)
  have hpoint : ∀ L : ℕ,
      (if s < L then firstPassProb s J L else 0) ≤
        A * Real.exp (-(c / 2) * |(L : ℝ) - s|) := by
    intro L
    by_cases hL : s < L
    · rw [if_pos hL]
      have hdiff : (0:ℝ) ≤ (L : ℝ) - s := by
        have h : (s : ℝ) ≤ L := by exact_mod_cast hL.le
        linarith
      have hexp : Real.exp (-c * ((L : ℝ) - s)) ≤
          Real.exp (-(c / 2) * |(L : ℝ) - s|) := by
        apply Real.exp_le_exp.mpr
        rw [abs_of_nonneg hdiff]
        nlinarith
      calc firstPassProb s J L
          ≤ C₇ * Real.exp (-c * ((L : ℝ) - s)) / Real.sqrt (1 + s) *
              chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) := h₇ s J L hL
        _ = A * Real.exp (-c * ((L : ℝ) - s)) := by
            rw [hAdef]; ring
        _ ≤ A * Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
            mul_le_mul_of_nonneg_left hexp hA
    · rw [if_neg hL]
      positivity
  have hsumg : Summable
      (fun L : ℕ => A * Real.exp (-(c / 2) * |(L : ℝ) - s|)) :=
    (summable_exp_neg_abs (by linarith) (s : ℝ)).mul_left A
  have hsumf : Summable
      (fun L : ℕ => if s < L then firstPassProb s J L else 0) := by
    apply Summable.of_nonneg_of_le _ hpoint hsumg
    intro L
    by_cases hL : s < L
    · rw [if_pos hL]
      apply tsum_nonneg
      intro w
      split_ifs
      · exact holdProb_prod_nonneg w
      · exact le_rfl
    · rw [if_neg hL]
  calc (∑' L : ℕ, if s < L then firstPassProb s J L else 0)
      ≤ ∑' L : ℕ, A * Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
        Summable.tsum_le_tsum hpoint hsumf hsumg
    _ = A * ∑' L : ℕ, Real.exp (-(c / 2) * |(L : ℝ) - s|) :=
        tsum_mul_left
    _ ≤ A * (8 / (c / 2)) :=
        mul_le_mul_of_nonneg_left
          (tsum_exp_neg_abs_le (by linarith) (by linarith) (s : ℝ)) hA
    _ = 16 * C₇ / c / Real.sqrt (1 + s) *
          chernoffEnv (1 + s) (c * ((J : ℝ) - s / 4)) := by
        rw [hAdef]; field_simp; ring

/-- Named envelope summand (avoids lambda-heavy `tsum` elaboration). -/
noncomputable def envTerm (n c a : ℝ) (x : ℕ) : ℝ :=
  chernoffEnv n (c * ((x : ℝ) - a))

/-- Named exponential block summand for the separated sum. -/
noncomputable def expBlockTerm (K δ b : ℝ) (m : ℕ) : ℝ :=
  K * Real.exp (-δ * |(m : ℝ) - b|)

lemma envTerm_nonneg (n c a : ℝ) (x : ℕ) : 0 ≤ envTerm n c a x :=
  chernoffEnv_nonneg _ _

lemma expBlockTerm_nonneg {K : ℝ} (hK : 0 ≤ K) (δ b : ℝ) (m : ℕ) :
    0 ≤ expBlockTerm K δ b m :=
  mul_nonneg hK (Real.exp_nonneg _)

lemma envTerm_summable_subtype {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {n : ℝ} (hn : 1 ≤ n) (a : ℝ) (S : Set ℕ) :
    Summable (fun r : S => envTerm n c a r) :=
  (summable_chernoffEnv hc0 hc1 hn a).comp_injective
    Subtype.coe_injective

lemma expBlockTerm_summable {K δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    Summable (expBlockTerm K δ b) :=
  (summable_exp_neg_abs hδ b).mul_left K

/-- Separated points lie in distinct blocks of width `sep`. -/
lemma separated_floor_injective {S : Set ℕ} {sep : ℝ} (hsep : 0 < sep)
    (hS : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → sep ≤ |(r : ℝ) - r'|) :
    Function.Injective (fun r : S => ⌊(r : ℝ) / sep⌋₊) := by
  intro r r' hfloor
  by_contra hne
  have hne' : (r : ℕ) ≠ r' := fun h => hne (Subtype.ext h)
  have hdist := hS r r.2 r' r'.2 hne'
  have hr0 : (0:ℝ) ≤ (r : ℝ) / sep := by positivity
  have hr'0 : (0:ℝ) ≤ (r' : ℝ) / sep := by positivity
  have h1 : (⌊(r : ℝ) / sep⌋₊ : ℝ) ≤ (r : ℝ) / sep :=
    Nat.floor_le hr0
  have h2 : (r : ℝ) / sep < ⌊(r : ℝ) / sep⌋₊ + 1 :=
    Nat.lt_floor_add_one _
  have h3 : (⌊(r' : ℝ) / sep⌋₊ : ℝ) ≤ (r' : ℝ) / sep :=
    Nat.floor_le hr'0
  have h4 : (r' : ℝ) / sep < ⌊(r' : ℝ) / sep⌋₊ + 1 :=
    Nat.lt_floor_add_one _
  dsimp only at hfloor
  rw [hfloor] at h1 h2
  have hlt : |(r : ℝ) / sep - (r' : ℝ) / sep| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hlt2 : |(r : ℝ) - r'| < sep := by
    rw [abs_lt] at hlt ⊢
    constructor
    · have h := mul_lt_mul_of_pos_right hlt.1 hsep
      rw [neg_one_mul, div_sub_div_same,
        div_mul_cancel₀ _ (ne_of_gt hsep)] at h
      linarith
    · have h := mul_lt_mul_of_pos_right hlt.2 hsep
      rw [one_mul, div_sub_div_same,
        div_mul_cancel₀ _ (ne_of_gt hsep)] at h
      linarith
  linarith

/-- Pointwise comparison of an envelope term with its block term. -/
lemma envTerm_le_expBlock {c n a sep : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hn : 1 ≤ n) (hsep : 0 < sep) (hsep_le : sep ≤ Real.sqrt n)
    (r : ℕ) :
    envTerm n c a r ≤
      expBlockTerm (Real.exp (9 / 16)) (c / (2 * Real.sqrt n) * sep)
        (a / sep) ⌊(r : ℝ) / sep⌋₊ := by
  set γ : ℝ := c / (2 * Real.sqrt n) with hγdef
  have hsqrt0 : 0 < Real.sqrt n := by
    rw [Real.sqrt_pos]; linarith
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hδ : γ * sep ≤ 1 / 2 := by
    rw [hγdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc1 hsep_le hsep.le (by norm_num : (0:ℝ) ≤ 1)]
  have hfloor_le : (⌊(r : ℝ) / sep⌋₊ : ℝ) ≤ (r : ℝ) / sep :=
    Nat.floor_le (by positivity)
  have hfloor_gt : (r : ℝ) / sep < ⌊(r : ℝ) / sep⌋₊ + 1 :=
    Nat.lt_floor_add_one _
  have habs : |(⌊(r : ℝ) / sep⌋₊ : ℝ) - a / sep| ≤
      |(r : ℝ) - a| / sep + 1 := by
    have hsplit : (⌊(r : ℝ) / sep⌋₊ : ℝ) - a / sep =
        ((⌊(r : ℝ) / sep⌋₊ : ℝ) - (r : ℝ) / sep) +
          ((r : ℝ) / sep - a / sep) := by ring
    calc |(⌊(r : ℝ) / sep⌋₊ : ℝ) - a / sep|
        ≤ |(⌊(r : ℝ) / sep⌋₊ : ℝ) - (r : ℝ) / sep| +
            |(r : ℝ) / sep - a / sep| := by
          rw [hsplit]; exact abs_add_le _ _
      _ ≤ 1 + |(r : ℝ) - a| / sep := by
          have h1 : |(⌊(r : ℝ) / sep⌋₊ : ℝ) - (r : ℝ) / sep| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          have h2 : |(r : ℝ) / sep - a / sep| = |(r : ℝ) - a| / sep := by
            rw [← sub_div, abs_div, abs_of_pos hsep]
          rw [h2]; linarith
      _ = |(r : ℝ) - a| / sep + 1 := by ring
  have hexp : Real.exp (-γ * |(r : ℝ) - a|) ≤
      Real.exp (1 / 2) *
        Real.exp (-(γ * sep) * |(⌊(r : ℝ) / sep⌋₊ : ℝ) - a / sep|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left habs
      (mul_nonneg hγ0.le hsep.le)
    have hγsep : γ * sep * (|(r : ℝ) - a| / sep + 1) =
        γ * |(r : ℝ) - a| + γ * sep := by field_simp
    rw [hγsep] at hmul
    linarith
  calc envTerm n c a r
      ≤ Real.exp (1 / 16) * Real.exp (-γ * |(r : ℝ) - a|) :=
        chernoffEnv_le_exp_neg_abs hn hc0
    _ ≤ Real.exp (1 / 16) * (Real.exp (1 / 2) *
          Real.exp (-(γ * sep) *
            |(⌊(r : ℝ) / sep⌋₊ : ℝ) - a / sep|)) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
    _ = (Real.exp (1 / 16) * Real.exp (1 / 2)) *
          Real.exp (-(γ * sep) *
            |(⌊(r : ℝ) / sep⌋₊ : ℝ) - a / sep|) := by ring
    _ = expBlockTerm (Real.exp (9 / 16)) (γ * sep) (a / sep)
          ⌊(r : ℝ) / sep⌋₊ := by
        unfold expBlockTerm
        rw [← Real.exp_add]
        norm_num

/-- Separated envelope point sum (plan Lemma E4, block-injection
route): separation `sep ≤ √(1+s)` buys a factor `1/sep`. -/
lemma env_separated_point_sum {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a sep : ℝ) (S : Set ℕ),
      1 ≤ n → 1 ≤ sep → sep ≤ Real.sqrt n →
      (∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → sep ≤ |(r : ℝ) - r'|) →
      (∑' r : S, envTerm n c a r) ≤ C * Real.sqrt n / sep := by
  refine ⟨16 * Real.exp (9 / 16) / c, by positivity, ?_⟩
  intro n a sep S hn hsep1 hsep_le hS
  have hsep : 0 < sep := by linarith
  have hsqrt0 : 0 < Real.sqrt n := by
    rw [Real.sqrt_pos]; linarith
  set δ : ℝ := c / (2 * Real.sqrt n) * sep with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc1 hsep_le hsep.le (by norm_num : (0:ℝ) ≤ 1)]
  have hf : Summable (fun r : S => envTerm n c a r) :=
    envTerm_summable_subtype hc0 hc1 hn a S
  have hg : Summable (expBlockTerm (Real.exp (9 / 16)) δ (a / sep)) :=
    expBlockTerm_summable hδ0 _
  calc (∑' r : S, envTerm n c a r)
      ≤ ∑' m : ℕ, expBlockTerm (Real.exp (9 / 16)) δ (a / sep) m := by
        refine Summable.tsum_le_tsum_of_inj
          (fun r : S => ⌊(r : ℝ) / sep⌋₊)
          (separated_floor_injective hsep hS) ?_ ?_ hf hg
        · intro m _
          exact expBlockTerm_nonneg (Real.exp_nonneg _) _ _ _
        · intro r
          exact envTerm_le_expBlock hc0 hc1 hn hsep hsep_le r
    _ = Real.exp (9 / 16) *
          ∑' m : ℕ, Real.exp (-δ * |(m : ℝ) - a / sep|) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m => rfl
    _ ≤ Real.exp (9 / 16) * (8 / δ) :=
        mul_le_mul_of_nonneg_left
          (tsum_exp_neg_abs_le hδ0 hδ1 (a / sep)) (Real.exp_nonneg _)
    _ = 16 * Real.exp (9 / 16) / c * Real.sqrt n / sep := by
        rw [hδdef]
        field_simp
        ring

lemma sum_Icc_shift (f : ℕ → ℝ) (r k : ℕ) :
    (∑ x ∈ Finset.Icc r (r + k), f x) =
      ∑ t ∈ Finset.range (k + 1), f (r + t) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show r + (k + 1) = (r + k) + 1 by ring,
        Finset.sum_Icc_succ_top (by omega) f, ih,
        Finset.sum_range_succ (fun t => f (r + t)) (k + 1)]
      congr 2

/-- Separated envelope interval sum: intervals of length `W` over
`sep`-separated starting points.  With `sep = s'/10`, `W = T/3` this
is the main-term bound `≪ (T+1)/s' · √(1+s)`. -/
lemma env_separated_sum {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a sep W : ℝ) (S : Set ℕ),
      1 ≤ n → 1 ≤ sep → sep ≤ Real.sqrt n → 0 ≤ W →
      (∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → sep ≤ |(r : ℝ) - r'|) →
      (∑' r : S, ∑ x ∈ Finset.Icc (r : ℕ) ((r : ℕ) + ⌊W⌋₊),
          envTerm n c a x) ≤
        C * (W + 1) / sep * Real.sqrt n := by
  obtain ⟨C, hC, hpoint⟩ := env_separated_point_sum hc0 hc1
  refine ⟨C, hC, ?_⟩
  intro n a sep W S hn hsep1 hsep_le hW hS
  have hsep : 0 < sep := by linarith
  have hbound_nonneg : 0 ≤ C * Real.sqrt n / sep := by positivity
  calc (∑' r : S, ∑ x ∈ Finset.Icc (r : ℕ) ((r : ℕ) + ⌊W⌋₊),
          envTerm n c a x)
      = ∑' r : S, ∑ t ∈ Finset.range (⌊W⌋₊ + 1),
          envTerm n c a ((r : ℕ) + t) :=
        tsum_congr fun r => sum_Icc_shift (envTerm n c a) r ⌊W⌋₊
    _ = ∑ t ∈ Finset.range (⌊W⌋₊ + 1),
          ∑' r : S, envTerm n c a ((r : ℕ) + t) := by
        refine Summable.tsum_finsetSum (s := Finset.range (⌊W⌋₊ + 1))
          (f := fun t (r : S) => envTerm n c a ((r : ℕ) + t)) ?_
        intro t _
        refine (envTerm_summable_subtype hc0 hc1 hn (a - t) S).congr ?_
        intro r
        unfold envTerm
        congr 2
        push_cast
        ring
    _ ≤ ∑ _t ∈ Finset.range (⌊W⌋₊ + 1), C * Real.sqrt n / sep := by
        refine Finset.sum_le_sum fun t _ => ?_
        have h := hpoint n (a - t) sep S hn hsep1 hsep_le hS
        refine h.trans_eq' ?_
        exact tsum_congr fun r => by
          unfold envTerm
          congr 2
          push_cast
          ring
    _ = (⌊W⌋₊ + 1 : ℝ) * (C * Real.sqrt n / sep) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ C * (W + 1) / sep * Real.sqrt n := by
        have hfloor : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hW
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith : (⌊W⌋₊ : ℝ) + 1 ≤ W + 1) hbound_nonneg
        refine hmul.trans_eq ?_
        field_simp

/-! ### Step C2 (rebuild): candidate bound + main term -/

/-- Candidate big triangles for the main term: cornerSet triangles of
size `≥ s'` whose pinned height `l' − σ'/log 2` lies in
`[l_Δ, l_Δ + T]`.  Note `Δ ∉ Cand` is automatic in applications:
`q ∈ triangle Δ` forces `q.2 ≤ l_Δ`, while the main-term event has
`q.2 > l_Δ`. -/
def Cand (n : ℕ) (ξ : ZMod (3 ^ n)) (Δ : ℕ × ℤ × ℝ) (s' T : ℝ) :
    Set (ℕ × ℤ × ℝ) :=
  {Δ' | Δ' ∈ cornerSet n ξ ∧ s' ≤ Δ'.2.2 ∧
    (Δ.2.1 : ℝ) ≤ Δ'.2.1 - Δ'.2.2 / Real.log 2 ∧
    Δ'.2.1 - Δ'.2.2 / Real.log 2 ≤ Δ.2.1 + T}

/-- Pointwise candidate bound: a point `q = (x, y)` just above `Δ`'s
top row, at the typical horizontal position, lying in a big triangle
`Δ'`, forces `Δ' ∈ Cand` and `Δ'.1 ≤ x ≤ Δ'.1 + T/3`. -/
lemma mem_cand_of_mem_triangle {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {Δ Δ' : ℕ × ℤ × ℝ} {j x : ℕ} {l : ℤ}
    {y : ℤ} {s T D s' : ℝ}
    (hΔ : Δ ∈ cornerSet n ξ) (hΔ' : Δ' ∈ cornerSet n ξ)
    (hmem : (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2)
    (hs : s = (Δ.2.1 : ℝ) - l) (hs0 : 0 ≤ s)
    (hD : D ≤ s / 20) (hT : T ≤ s / 8)
    (hx : |(x : ℝ) - ((j : ℝ) + s / 4)| < D)
    (hq : (x, y) ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2)
    (hσ' : s' ≤ Δ'.2.2)
    (hy1 : Δ.2.1 < y) (hy2 : (y : ℝ) < Δ.2.1 + T) :
    Δ' ∈ Cand n ξ Δ s' T ∧ Δ'.1 ≤ x ∧ (x : ℝ) - Δ'.1 ≤ T / 3 := by
  obtain ⟨hxΔ, hroom⟩ := glue_top_row hmem hs hs0 hD hT hx
  have hne : Δ ≠ Δ' := by
    intro h
    subst h
    exact absurd hq.2.1 (not_le.mpr hy1)
  obtain ⟨hlow, hhigh⟩ :=
    corner_height_pinning hξ hΔ hΔ' hne hxΔ hroom hq hy1 hy2
  obtain ⟨h1, h2⟩ := corner_horizontal_pinning hq hlow hy1 hy2
  exact ⟨⟨hΔ', hσ', hlow, hhigh⟩, h1, h2⟩

/-- Candidate first coordinates are `s'/10`-separated. -/
lemma cand_separation {n : ℕ} {ξ : ZMod (3 ^ n)}
    (hξ : ξ.val % 3 ≠ 0) {Δ : ℕ × ℤ × ℝ} {s' T : ℝ}
    (hs' : 10 ≤ s') (hT : T ≤ s' / 100)
    {Δ₁ Δ₂ : ℕ × ℤ × ℝ}
    (h₁ : Δ₁ ∈ Cand n ξ Δ s' T) (h₂ : Δ₂ ∈ Cand n ξ Δ s' T)
    (hne : Δ₁ ≠ Δ₂) :
    s' / 10 ≤ |(Δ₁.1 : ℝ) - Δ₂.1| :=
  corner_separation hξ h₁.1 h₂.1 hne hs' hT h₁.2.1 h₂.2.1
    ⟨h₁.2.2.1, h₁.2.2.2⟩ ⟨h₂.2.2.1, h₂.2.2.2⟩

/-- Main-term event in split coordinates: total point
`q = (j + J₀ + J₁, l + L₀ + L₁)` lies in a big cornerSet triangle,
with `L₀ + L₁ < s + T` (not overshoot-exceptional) and
`|J₀ + J₁ − s/4| < D` (not deviation-exceptional).  Here
`(s : ℝ) = l_Δ − l` in applications, so `q.2 ∈ (l_Δ, l_Δ + T)`
using `L₀ > s` from first passage. -/
def mainEvent (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (s : ℕ) (s' T D : ℝ) (us ws : List (ℕ × ℕ)) : Prop :=
  ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
    (j + us.sum.1 + ws.sum.1,
      l + ((us.sum.2 + ws.sum.2 : ℕ) : ℤ)) ∈
        triangle Δ'.1 Δ'.2.1 Δ'.2.2 ∧
    (us.sum.2 : ℝ) + ws.sum.2 < s + T ∧
    |(us.sum.1 : ℝ) + ws.sum.1 - s / 4| < D

lemma firstPassProb_nonneg (s J L : ℕ) : 0 ≤ firstPassProb s J L := by
  unfold firstPassProb
  apply tsum_nonneg
  intro w
  split
  · exact holdProb_prod_nonneg w
  · exact le_rfl

set_option maxHeartbeats 1600000 in
/-- `firstPassProb` is summable over locations (envelope domination). -/
lemma summable_firstPassProb_pair (s : ℕ) :
    Summable (fun p : ℕ × ℕ => firstPassProb s p.1 p.2) := by
  obtain ⟨C, c, hC, hc0, hc1, hle⟩ := firstPassProb_le_env
  have h1s : (1 : ℝ) ≤ 1 + s := by
    have h : (0 : ℝ) ≤ s := by positivity
    linarith
  have hgsum : Summable (fun p : ℕ × ℕ =>
      (C / Real.sqrt (1 + s) *
        chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4))) *
      Real.exp (-c * |(p.2 : ℝ) - s|)) :=
    ((summable_chernoffEnv hc0 hc1 h1s (s / 4)).mul_left
      (C / Real.sqrt (1 + s))).mul_of_nonneg
      (summable_exp_neg_abs hc0 (s : ℝ))
      (fun J => mul_nonneg (by positivity) (chernoffEnv_nonneg _ _))
      (fun L => Real.exp_nonneg _)
  refine Summable.of_nonneg_of_le
    (fun p => firstPassProb_nonneg s p.1 p.2) ?_ hgsum
  intro p
  by_cases hL : s < p.2
  · calc firstPassProb s p.1 p.2
        ≤ C * Real.exp (-c * ((p.2 : ℝ) - s)) /
            Real.sqrt (1 + s) *
            chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4)) :=
          hle s p.1 p.2 hL
      _ = (C / Real.sqrt (1 + s) *
            chernoffEnv (1 + s) (c * ((p.1 : ℝ) - s / 4))) *
          Real.exp (-c * |(p.2 : ℝ) - s|) := by
          have hdiff : (0 : ℝ) ≤ (p.2 : ℝ) - s := by
            have h : (s : ℝ) ≤ p.2 := by exact_mod_cast hL.le
            linarith
          rw [abs_of_nonneg hdiff]
          ring
  · rw [firstPassProb_eq_zero_of_le (by omega)]
    exact mul_nonneg (mul_nonneg (by positivity)
      (chernoffEnv_nonneg _ _)) (Real.exp_nonneg _)

lemma summable_sum_finset_range {α : Type*} {f : ℕ → α → ℝ}
    (hf : ∀ t, Summable (f t)) (K : ℕ) :
    Summable (fun a => ∑ t ∈ Finset.range K, f t a) := by
  induction K with
  | zero => simpa using summable_zero
  | succ K ih =>
      simpa [Finset.sum_range_succ] using ih.add (hf K)

/-- Fixed-`ws` main-term bound: conditioning on the `p` extra steps,
the first-passage location must land in a candidate interval, and
the separated envelope sum bounds the total by `≪ (T+1)/s'`. -/
lemma main_fixed_ws_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
      (Δ : ℕ × ℤ × ℝ) (s : ℕ) (s' T : ℝ) (ws : List (ℕ × ℕ)),
      ξ.val % 3 ≠ 0 → Δ ∈ cornerSet n ξ →
      (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2 →
      (s : ℝ) = (Δ.2.1 : ℝ) - l → 1000 ≤ s →
      10 ≤ s' → T ≤ s' / 100 → T ≤ s / 8 → 0 ≤ T →
      s' / 10 ≤ Real.sqrt (1 + s) →
      (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧
            mainEvent n ξ j l s s' T
              ((s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2) us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ C₃ * (T + 1) / s' := by
  obtain ⟨C, c, hC, hc0, hc1, hsumL⟩ := firstPassProb_sum_L_le
  obtain ⟨Csep, hCsep, hsep_sum⟩ := env_separated_sum hc0 hc1
  refine ⟨10 * C * Csep, by positivity, ?_⟩
  intro n ξ j l Δ s s' T ws hξ hΔ hmem hs_eq hs1000 hs' hT100 hTs
    hT0 hsep_sqrt
  set D : ℝ := (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2 with hDdef
  set J₁ : ℕ := ws.sum.1 with hJ₁def
  set L₁ : ℕ := ws.sum.2 with hL₁def
  -- condition on us.sum
  set cond : ℕ × ℕ → Prop := fun p =>
    ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
      (j + p.1 + J₁, l + ((p.2 + L₁ : ℕ) : ℤ)) ∈
        triangle Δ'.1 Δ'.2.1 Δ'.2.2 ∧
      (p.2 : ℝ) + L₁ < s + T ∧
      |(p.1 : ℝ) + J₁ - s / 4| < D with hconddef
  have hcond_apply : ∀ p, cond p ↔
      ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
        (j + p.1 + J₁, l + ((p.2 + L₁ : ℕ) : ℤ)) ∈
          triangle Δ'.1 Δ'.2.1 Δ'.2.2 ∧
        (p.2 : ℝ) + L₁ < s + T ∧
        |(p.1 : ℝ) + J₁ - s / 4| < D := fun p => Iff.rfl
  have hmain_iff : ∀ us : List (ℕ × ℕ),
      mainEvent n ξ j l s s' T D us ws ↔ cond us.sum := by
    intro us
    unfold mainEvent
    rw [hcond_apply]
  -- candidate first-coordinate set
  set S : Set ℕ := {r | ∃ Δ' ∈ Cand n ξ Δ s' T, Δ'.1 = r} with hSdef
  have hSsep : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' →
      s' / 10 ≤ |(r : ℝ) - r'| := by
    intro r hr r' hr' hne
    obtain ⟨Δ₁, h₁, rfl⟩ := hr
    obtain ⟨Δ₂, h₂, rfl⟩ := hr'
    exact cand_separation hξ hs' hT100 h₁ h₂
      (fun h => hne (by rw [h]))
  -- good J₀: lands in a candidate interval
  set good : ℕ → Prop := fun J₀ =>
    ∃ Δ' ∈ Cand n ξ Δ s' T,
      Δ'.1 ≤ j + J₀ + J₁ ∧ (j + J₀ + J₁ : ℝ) - Δ'.1 ≤ T / 3
    with hgooddef
  have hcond_good : ∀ p : ℕ × ℕ, cond p → s < p.2 → good p.1 := by
    intro p hp hpL
    obtain ⟨Δ', hΔ', hσ', hq, hL, hdev⟩ := (hcond_apply p).mp hp
    have hsR : (1000 : ℝ) ≤ s := by exact_mod_cast hs1000
    have hDle : D ≤ (s : ℝ) / 20 := by
      have h := (dev_le_of_large hsR).1
      rw [hDdef]
      linarith
    have hx : |(j + p.1 + J₁ : ℕ) - ((j : ℝ) + s / 4)| < D := by
      have e : ((j + p.1 + J₁ : ℕ) : ℝ) - ((j : ℝ) + s / 4) =
          ((p.1 : ℝ) + J₁ - s / 4) := by push_cast; ring
      rw [e]; exact hdev
    have hy1 : Δ.2.1 < l + ((p.2 + L₁ : ℕ) : ℤ) := by
      have h1 : (s : ℝ) < p.2 + L₁ := by
        have h2 : (s : ℝ) < p.2 := by exact_mod_cast hpL
        have h3 : (0 : ℝ) ≤ L₁ := by positivity
        linarith
      have h4 : ((Δ.2.1 : ℝ)) < l + ((p.2 + L₁ : ℕ) : ℝ) := by
        push_cast
        linarith [hs_eq, h1]
      exact_mod_cast h4
    have hy2 : (((l + ((p.2 + L₁ : ℕ) : ℤ)) : ℤ) : ℝ) < Δ.2.1 + T := by
      have e : (((l + ((p.2 + L₁ : ℕ) : ℤ)) : ℤ) : ℝ) =
          (l : ℝ) + p.2 + L₁ := by push_cast; ring
      rw [e]
      linarith [hs_eq, hL]
    obtain ⟨hcand, h1, h2⟩ := mem_cand_of_mem_triangle hξ hΔ hΔ'
      hmem hs_eq (by positivity) hDle hTs hx hq
      hσ' hy1 hy2
    refine ⟨Δ', hcand, h1, ?_⟩
    push_cast
    push_cast at h2
    linarith [h2]
  classical
  have h1s : (1 : ℝ) ≤ 1 + s := by
    have h : (0 : ℝ) ≤ s := by positivity
    linarith
  have hsqrt : (0 : ℝ) < Real.sqrt (1 + s) := by
    rw [Real.sqrt_pos]; positivity
  -- summability of cond-indicator over locations
  have hfcond_sum : Summable (fun p : ℕ × ℕ =>
      if cond p then firstPassProb s p.1 p.2 else 0) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      (summable_firstPassProb_pair s)
    · split_ifs
      · exact firstPassProb_nonneg _ _ _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact firstPassProb_nonneg _ _ _
  -- inner L₀ bound for each J₀
  have hinner : ∀ J₀ : ℕ,
      (∑' L₀ : ℕ, if cond (J₀, L₀) then firstPassProb s J₀ L₀ else 0)
      ≤ if good J₀ then
          C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀
        else 0 := by
    intro J₀
    by_cases hg : good J₀
    · rw [if_pos hg]
      calc (∑' L₀ : ℕ,
            if cond (J₀, L₀) then firstPassProb s J₀ L₀ else 0)
          ≤ ∑' L₀ : ℕ,
              if s < L₀ then firstPassProb s J₀ L₀ else 0 := by
            refine Summable.tsum_le_tsum (fun L₀ => ?_)
              (hfcond_sum.comp_injective
                (i := fun L₀ : ℕ => (J₀, L₀))
                (fun a b h => by simpa using congrArg Prod.snd h))
              ?_
            · by_cases hc : cond (J₀, L₀)
              · rw [if_pos hc]
                by_cases hL : s < L₀
                · rw [if_pos hL]
                · rw [if_neg hL,
                    firstPassProb_eq_zero_of_le (by omega)]
              · rw [if_neg hc]
                split_ifs
                · exact firstPassProb_nonneg _ _ _
                · exact le_rfl
            · refine Summable.of_nonneg_of_le (fun L₀ => ?_)
                (fun L₀ => ?_) ((summable_firstPassProb_pair s).comp_injective
                  (i := fun L₀ : ℕ => (J₀, L₀))
                  (fun a b h => by simpa using congrArg Prod.snd h))
              · split_ifs
                · exact firstPassProb_nonneg _ _ _
                · exact le_rfl
              · split_ifs
                · exact le_rfl
                · exact firstPassProb_nonneg _ _ _
        _ ≤ C / Real.sqrt (1 + s) *
              chernoffEnv (1 + s) (c * ((J₀ : ℝ) - s / 4)) :=
            hsumL s J₀
        _ = C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀ := rfl
    · rw [if_neg hg]
      refine le_of_eq ?_
      refine tsum_congr (fun L₀ => ?_) |>.trans tsum_zero
      by_cases hc : cond (J₀, L₀)
      · rw [if_pos hc]
        by_cases hL : s < L₀
        · exact absurd (hcond_good (J₀, L₀) hc hL) hg
        · exact firstPassProb_eq_zero_of_le (by omega)
      · rw [if_neg hc]
  -- separated target summability and bound
  set a' : ℝ := (j : ℝ) + J₁ + s / 4 with ha'def
  have htarget_sum : Summable (fun q : S × ℕ =>
      if q.2 ≤ ⌊T / 3⌋₊ then envTerm (1 + s) c a' (q.1.1 + q.2)
      else 0) := by
    rw [summable_prod_of_nonneg (fun q => by
      split_ifs
      · exact envTerm_nonneg _ _ _ _
      · exact le_rfl)]
    constructor
    · intro r
      refine summable_of_ne_finset_zero
        (s := Finset.range (⌊T / 3⌋₊ + 1)) ?_
      intro t ht
      simp only [Finset.mem_range, not_lt] at ht
      rw [if_neg (by omega)]
    · have houter : ∀ t : ℕ, Summable (fun r : S =>
          envTerm (1 + s) c (a' - t) r) :=
        fun t => envTerm_summable_subtype hc0 hc1 h1s (a' - t) S
      have heq : (fun r : S => ∑' t : ℕ,
            if t ≤ ⌊T / 3⌋₊ then envTerm (1 + s) c a' (r.1 + t)
            else 0)
          = fun r : S => ∑ t ∈ Finset.range (⌊T / 3⌋₊ + 1),
              envTerm (1 + s) c (a' - t) r := by
        funext r
        rw [tsum_eq_sum (s := Finset.range (⌊T / 3⌋₊ + 1))
          (fun t ht => by
            rw [Finset.mem_range, not_lt] at ht
            exact if_neg (not_le.mpr ht))]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        simp only [Finset.mem_range] at ht
        rw [if_pos (by omega)]
        unfold envTerm
        congr 2
        push_cast
        ring
      rw [heq]
      exact summable_sum_finset_range (fun t => houter t) _
  have htarget_le : (∑' q : S × ℕ,
        if q.2 ≤ ⌊T / 3⌋₊ then envTerm (1 + s) c a' (q.1.1 + q.2)
        else 0)
      ≤ Csep * (T / 3 + 1) / (s' / 10) * Real.sqrt (1 + s) := by
    calc (∑' q : S × ℕ,
          if q.2 ≤ ⌊T / 3⌋₊ then envTerm (1 + s) c a' (q.1.1 + q.2)
          else 0)
        = ∑' r : S, ∑' t : ℕ,
            if t ≤ ⌊T / 3⌋₊ then envTerm (1 + s) c a' (r.1 + t)
            else 0 :=
          htarget_sum.tsum_prod' (fun r =>
            htarget_sum.comp_injective (fun a b h => by injection h))
      _ = ∑' r : S, ∑ x ∈ Finset.Icc (r : ℕ) ((r : ℕ) + ⌊T / 3⌋₊),
            envTerm (1 + s) c a' x := by
          refine tsum_congr (fun r => ?_)
          rw [sum_Icc_shift (envTerm (1 + s) c a') r ⌊T / 3⌋₊,
            tsum_eq_sum (s := Finset.range (⌊T / 3⌋₊ + 1))
              (fun t ht => by
                rw [Finset.mem_range, not_lt] at ht
                exact if_neg (not_le.mpr ht))]
          refine Finset.sum_congr rfl (fun t ht => ?_)
          simp only [Finset.mem_range] at ht
          rw [if_pos (by omega)]
      _ ≤ Csep * (T / 3 + 1) / (s' / 10) * Real.sqrt (1 + s) :=
          hsep_sum (1 + s) a' (s' / 10) (T / 3) S h1s
            (by linarith) hsep_sqrt (by linarith) hSsep
  -- J₀-sum bound via candidate intervals
  have hgJ_sum : Summable (fun J₀ : ℕ =>
      if good J₀ then
        C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀
      else 0) := by
    refine Summable.of_nonneg_of_le (fun J₀ => ?_) (fun J₀ => ?_)
      ((summable_chernoffEnv hc0 hc1 h1s (s / 4)).mul_left
        (C / Real.sqrt (1 + s)))
    · split_ifs
      · exact mul_nonneg (by positivity) (envTerm_nonneg _ _ _ _)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (envTerm_nonneg _ _ _ _)
  have hJ_le : (∑' J₀ : ℕ,
        if good J₀ then
          C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀
        else 0)
      ≤ C / Real.sqrt (1 + s) *
          (Csep * (T / 3 + 1) / (s' / 10) * Real.sqrt (1 + s)) := by
    have hsub : (∑' J₀ : ℕ,
          if good J₀ then
            C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀
          else 0)
        = C / Real.sqrt (1 + s) *
            ∑' J₀ : {J₀ : ℕ // good J₀},
              envTerm (1 + s) c (s / 4) J₀ := by
      rw [← tsum_mul_left]
      refine Eq.trans (tsum_subtype_eq_of_support_subset
        (s := {J₀ : ℕ | good J₀})
        (f := fun J₀ : ℕ => if good J₀ then
          C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀
          else 0) ?_).symm ?_
      · intro J₀ hJ₀
        by_contra hg
        exact hJ₀ (if_neg hg)
      · exact tsum_congr (fun x => if_pos x.2)
    rw [hsub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ htarget_le
    -- injection into candidate intervals
    set φ : {J₀ : ℕ // good J₀} → S × ℕ := fun J₀ =>
      (⟨(Classical.choose J₀.2).1,
        ⟨Classical.choose J₀.2,
          (Classical.choose_spec J₀.2).1, rfl⟩⟩,
       (j + J₀.1 + J₁) - (Classical.choose J₀.2).1) with hφdef
    have hφ_spec : ∀ J₀ : {J₀ : ℕ // good J₀},
        (Classical.choose J₀.2) ∈ Cand n ξ Δ s' T ∧
        (Classical.choose J₀.2).1 ≤ j + J₀.1 + J₁ ∧
        ((j + J₀.1 + J₁ : ℕ) : ℝ) - (Classical.choose J₀.2).1
          ≤ T / 3 := by
      intro J₀
      obtain ⟨hcand, h1, h2⟩ := Classical.choose_spec J₀.2
      refine ⟨hcand, h1, ?_⟩
      push_cast
      push_cast at h2
      linarith [h2]
    refine Summable.tsum_le_tsum_of_inj φ ?_ ?_ ?_ ?_ htarget_sum
    · intro a b h
      obtain ⟨-, ha1, -⟩ := hφ_spec a
      obtain ⟨-, hb1, -⟩ := hφ_spec b
      have hrt : (φ a).1.1 + (φ a).2 = (φ b).1.1 + (φ b).2 := by
        rw [h]
      simp only [hφdef] at hrt
      have ea : (Classical.choose a.2).1 +
          ((j + a.1 + J₁) - (Classical.choose a.2).1)
          = j + a.1 + J₁ := Nat.add_sub_cancel' ha1
      have eb : (Classical.choose b.2).1 +
          ((j + b.1 + J₁) - (Classical.choose b.2).1)
          = j + b.1 + J₁ := Nat.add_sub_cancel' hb1
      rw [ea, eb] at hrt
      exact Subtype.ext (by omega)
    · intro q _
      split_ifs
      · exact envTerm_nonneg _ _ _ _
      · exact le_rfl
    · intro J₀
      obtain ⟨-, h1, h2⟩ := hφ_spec J₀
      have ht : (j + J₀.1 + J₁) - (Classical.choose J₀.2).1
          ≤ ⌊T / 3⌋₊ := by
        apply Nat.le_floor
        have e : (((j + J₀.1 + J₁) -
            (Classical.choose J₀.2).1 : ℕ) : ℝ)
            = ((j + J₀.1 + J₁ : ℕ) : ℝ) -
              (Classical.choose J₀.2).1 := by
          rw [Nat.cast_sub h1]
        rw [e]
        exact h2
      show envTerm (1 + s) c (s / 4) J₀.1 ≤
        if (φ J₀).2 ≤ ⌊T / 3⌋₊ then
          envTerm (1 + s) c a' ((φ J₀).1.1 + (φ J₀).2) else 0
      simp only [hφdef]
      rw [if_pos ht]
      unfold envTerm
      congr 2
      have ea : (Classical.choose J₀.2).1 +
          ((j + J₀.1 + J₁) - (Classical.choose J₀.2).1)
          = j + J₀.1 + J₁ := Nat.add_sub_cancel' h1
      rw [ea]
      have e : c * ((j + J₀.1 + J₁ : ℕ) - a') =
          c * ((J₀.1 : ℝ) - s / 4) := by
        rw [ha'def]
        push_cast
        ring
      rw [e]
    · exact (envTerm_summable_subtype hc0 hc1 h1s (s / 4)
        {J₀ : ℕ | good J₀})
  -- assemble
  calc (∑' us : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧
            mainEvent n ξ j l s s' T D us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod else 0)
      = ∑' us : List (ℕ × ℕ),
          if firstPassIdx s us = some us.length ∧ cond us.sum
          then (us.map (fun v => holdProb v.1 v.2)).prod else 0 :=
        tsum_congr (fun us => by rw [hmain_iff us])
    _ ≤ ∑' p : ℕ × ℕ,
          if cond p then firstPassProb s p.1 p.2 else 0 :=
        firstPass_event_le s cond
    _ = ∑' J₀ : ℕ, ∑' L₀ : ℕ,
          if cond (J₀, L₀) then firstPassProb s J₀ L₀ else 0 :=
        hfcond_sum.tsum_prod' (fun J₀ =>
          hfcond_sum.comp_injective
            (i := fun L₀ : ℕ => (J₀, L₀))
            (fun a b h => by simpa using congrArg Prod.snd h))
    _ ≤ ∑' J₀ : ℕ,
          if good J₀ then
            C / Real.sqrt (1 + s) * envTerm (1 + s) c (s / 4) J₀
          else 0 :=
        Summable.tsum_le_tsum hinner
          (hfcond_sum.hasSum.prod_fiberwise
            (fun J₀ => (hfcond_sum.prod_factor J₀).hasSum)).summable
          hgJ_sum
    _ ≤ C / Real.sqrt (1 + s) *
          (Csep * (T / 3 + 1) / (s' / 10) * Real.sqrt (1 + s)) :=
        hJ_le
    _ = 10 * C * Csep * (T / 3 + 1) / s' := by
        field_simp
    _ ≤ 10 * C * Csep * (T + 1) / s' := by
        have hs'0 : (0 : ℝ) < s' := by linarith
        have hCC : (0 : ℝ) ≤ 10 * C * Csep := by positivity
        have hmul := mul_le_mul_of_nonneg_left
          (show T / 3 + 1 ≤ T + 1 by linarith) hCC
        exact div_le_div_of_nonneg_right hmul hs'0.le

/-- Main-term bound: split-tsum of the main event is `≪ (T+1)/s'`,
uniformly in `p` (condition on `ws`, apply `main_fixed_ws_le`,
`ws` mass at length `p` is `1`). -/
lemma main_term_bound :
    ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
      (Δ : ℕ × ℤ × ℝ) (s p : ℕ) (s' T : ℝ),
      ξ.val % 3 ≠ 0 → Δ ∈ cornerSet n ξ →
      (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2 →
      (s : ℝ) = (Δ.2.1 : ℝ) - l → 1000 ≤ s →
      10 ≤ s' → T ≤ s' / 100 → T ≤ s / 8 → 0 ≤ T →
      s' / 10 ≤ Real.sqrt (1 + s) →
      (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            mainEvent n ξ j l s s' T
              ((s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2) us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      ≤ C₃ * (T + 1) / s' := by
  obtain ⟨C₃, hC₃, hfixed⟩ := main_fixed_ws_le
  refine ⟨C₃, hC₃, ?_⟩
  intro n ξ j l Δ s p s' T hξ hΔ hmem hs_eq hs1000 hs' hT100 hTs
    hT0 hsep_sqrt
  classical
  set D : ℝ := (s : ℝ) / (Real.log ((s : ℝ) + 2)) ^ 2 with hDdef
  set f : List (ℕ × ℕ) × List (ℕ × ℕ) → ℝ := fun q =>
    if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
        mainEvent n ξ j l s s' T D q.1 q.2
    then (q.1.map (fun v => holdProb v.1 v.2)).prod *
      (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 with hfdef
  have hf_apply : ∀ q, f q =
      if firstPassIdx s q.1 = some q.1.length ∧ q.2.length = p ∧
          mainEvent n ξ j l s s' T D q.1 q.2
      then (q.1.map (fun v => holdProb v.1 v.2)).prod *
        (q.2.map (fun v => holdProb v.1 v.2)).prod else 0 :=
    fun q => rfl
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_)
      (summable_firstPass_split_pair s p (fun _ => True))
    · rw [hf_apply]
      split_ifs
      · exact mul_nonneg (holdProb_prod_nonneg _)
          (holdProb_prod_nonneg _)
      · exact le_rfl
    · rw [hf_apply]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.1, trivial⟩ h2
      · exact mul_nonneg (holdProb_prod_nonneg _)
          (holdProb_prod_nonneg _)
      · exact le_rfl
  have hswap : (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        f (us, ws))
      = ∑' ws : List (ℕ × ℕ), ∑' us : List (ℕ × ℕ), f (us, ws) := by
    calc (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ), f (us, ws))
        = ∑' q : List (ℕ × ℕ) × List (ℕ × ℕ), f q :=
          (hf_sum.tsum_prod' (fun us =>
            hf_sum.comp_injective
              (i := fun ws : List (ℕ × ℕ) => (us, ws))
              (fun a b h => by simpa using congrArg Prod.snd h))).symm
      _ = ∑' q : List (ℕ × ℕ) × List (ℕ × ℕ), f q.swap :=
          ((Equiv.prodComm _ _).tsum_eq f).symm
      _ = ∑' ws : List (ℕ × ℕ), ∑' us : List (ℕ × ℕ), f (us, ws) :=
          (hf_sum.comp_injective
            (i := fun q : List (ℕ × ℕ) × List (ℕ × ℕ) => q.swap)
            (fun a b h => by
              have := congrArg Prod.swap h
              simpa using this)).tsum_prod' (fun ws =>
            (hf_sum.comp_injective
              (i := fun q : List (ℕ × ℕ) × List (ℕ × ℕ) => q.swap)
              (fun a b h => by
                have := congrArg Prod.swap h
                simpa using this)).comp_injective
              (i := fun us : List (ℕ × ℕ) => (ws, us))
              (fun a b h => by simpa using congrArg Prod.snd h))
  have hinner : ∀ ws : List (ℕ × ℕ),
      (∑' us : List (ℕ × ℕ), f (us, ws))
      ≤ C₃ * (T + 1) / s' *
          (if ws.length = p
           then (ws.map (fun v => holdProb v.1 v.2)).prod else 0) := by
    intro ws
    by_cases hlen : ws.length = p
    · rw [if_pos hlen]
      have heq : (∑' us : List (ℕ × ℕ), f (us, ws))
          = (ws.map (fun v => holdProb v.1 v.2)).prod *
            ∑' us : List (ℕ × ℕ),
              if firstPassIdx s us = some us.length ∧
                  mainEvent n ξ j l s s' T D us ws
              then (us.map (fun v => holdProb v.1 v.2)).prod
              else 0 := by
        rw [← tsum_mul_left]
        refine tsum_congr (fun us => ?_)
        rw [hf_apply]
        by_cases h : firstPassIdx s us = some us.length ∧
            mainEvent n ξ j l s s' T D us ws
        · rw [if_pos ⟨h.1, hlen, h.2⟩, if_pos h]
          ring
        · rw [if_neg (fun hh => h ⟨hh.1, hh.2.2⟩), if_neg h,
            mul_zero]
      rw [heq]
      have hle := mul_le_mul_of_nonneg_left
        (hfixed n ξ j l Δ s s' T ws hξ hΔ hmem hs_eq hs1000
          hs' hT100 hTs hT0 hsep_sqrt)
        (holdProb_prod_nonneg ws)
      refine hle.trans_eq ?_
      ring
    · rw [if_neg hlen, mul_zero]
      refine le_of_eq ?_
      refine tsum_congr (fun us => ?_) |>.trans tsum_zero
      rw [hf_apply, if_neg (fun h => hlen h.2.1)]
  calc (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            mainEvent n ξ j l s s' T D us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      = ∑' ws : List (ℕ × ℕ), ∑' us : List (ℕ × ℕ), f (us, ws) :=
        hswap
    _ ≤ ∑' ws : List (ℕ × ℕ), C₃ * (T + 1) / s' *
          (if ws.length = p
           then (ws.map (fun v => holdProb v.1 v.2)).prod else 0) :=
        Summable.tsum_le_tsum hinner
          (by
            have hswap_sum : Summable (f ∘ Prod.swap) :=
              hf_sum.comp_injective
                (i := fun q : List (ℕ × ℕ) × List (ℕ × ℕ) => q.swap)
                (fun a b h => by
                  have := congrArg Prod.swap h
                  simpa using this)
            have hfib := (hswap_sum.hasSum.prod_fiberwise
              (fun ws => (hswap_sum.prod_factor ws).hasSum)).summable
            exact hfib.congr (fun ws => rfl))
          ((holdProb_list_mass p).1.mul_left _)
    _ = C₃ * (T + 1) / s' := by
        rw [tsum_mul_left, (holdProb_list_mass p).2, mul_one]

/-- A positive power of `m` eventually exceeds any fixed constant. -/
lemma exists_nat_rpow_ge (K : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → K ≤ (m : ℝ) ^ y := by
  obtain ⟨M₀, hM₀⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop) K
  exact ⟨M₀, fun m hm => hM₀ m hm⟩

/-- Crude logarithmic bound at exponent `1/10`. -/
lemma log_le_ten_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 10 * x ^ ((1 : ℝ) / 10) := by
  have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 10 by norm_num)
  calc Real.log x ≤ x ^ ((1 : ℝ) / 10) / (1 / 10) := h
    _ = 10 * x ^ ((1 : ℝ) / 10) := by ring

/-- Crude logarithmic bound at exponent `1/8`. -/
lemma log_le_eight_rpow {x : ℝ} (hx : 0 ≤ x) :
    Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
  have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 8 by norm_num)
  calc Real.log x ≤ x ^ ((1 : ℝ) / 8) / (1 / 8) := h
    _ = 8 * x ^ ((1 : ℝ) / 8) := by ring

/-- From `s > x / log²x` and `x` large, extract the polynomial
lower bounds used in the assembly regime. -/
lemma assembly_s_bounds {x s : ℝ} (hx0 : 0 ≤ x)
    (hx45 : (10 : ℝ) ^ 11 ≤ x ^ ((4 : ℝ) / 5))
    (hx15 : (100 : ℝ) ≤ x ^ ((1 : ℝ) / 5))
    (hs : x / (Real.log x) ^ 2 < s) :
    x ^ ((4 : ℝ) / 5) / 100 < s ∧ (10 : ℝ) ^ 9 < s ∧
      x ^ ((2 : ℝ) / 5) / 10 < Real.sqrt s := by
  have hx : 0 < x := by
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h] at hx45
      simp at hx45
      norm_num at hx45
    · exact h
  have hx1 : (1 : ℝ) < x := by
    by_contra h
    push_neg at h
    have hle : x ^ ((1 : ℝ) / 5) ≤ 1 :=
      Real.rpow_le_one hx0 h (by norm_num)
    linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hlog2 : (Real.log x) ^ 2 ≤ 100 * x ^ ((1 : ℝ) / 5) := by
    have h := log_le_ten_rpow hx0
    have hsq : (Real.log x) ^ 2 ≤
        (10 * x ^ ((1 : ℝ) / 10)) ^ 2 :=
      pow_le_pow_left₀ hlog.le h 2
    have hpow : (x ^ ((1 : ℝ) / 10)) ^ 2 = x ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      norm_num
    calc (Real.log x) ^ 2 ≤ (10 * x ^ ((1 : ℝ) / 10)) ^ 2 := hsq
      _ = 100 * x ^ ((1 : ℝ) / 5) := by rw [mul_pow, hpow]; norm_num
  have hmain : x ^ ((4 : ℝ) / 5) / 100 < s := by
    have hdiv : x ^ ((4 : ℝ) / 5) / 100 ≤
        x / (Real.log x) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsplit : x = x ^ ((1 : ℝ) / 5) * x ^ ((4 : ℝ) / 5) := by
        rw [← Real.rpow_add hx]
        norm_num
      calc x ^ ((4 : ℝ) / 5) * (Real.log x) ^ 2
          ≤ x ^ ((4 : ℝ) / 5) * (100 * x ^ ((1 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = x * 100 := by
            conv_rhs => rw [hsplit]
            ac_rfl
    exact lt_of_le_of_lt hdiv hs
  refine ⟨hmain, by linarith, ?_⟩
  have hsqrt : Real.sqrt (x ^ ((4 : ℝ) / 5) / 100) =
      x ^ ((2 : ℝ) / 5) / 10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have hpow : (x ^ ((2 : ℝ) / 5)) ^ 2 = x ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      norm_num
    calc x ^ ((4 : ℝ) / 5) / 100
        = (x ^ ((2 : ℝ) / 5)) ^ 2 / 10 ^ 2 := by rw [hpow]; norm_num
      _ = (x ^ ((2 : ℝ) / 5) / 10) * (x ^ ((2 : ℝ) / 5) / 10) := by
          ring
  rw [← hsqrt]
  exact Real.sqrt_lt_sqrt (by positivity) hmain

/-- For large `s`, both `s/log²(s+2)` and `s/log⁴(s+2)` are at
least a constant multiple of `√s`. -/
lemma assembly_DK_bounds {s : ℝ} (hs : (10 : ℝ) ^ 9 ≤ s) :
    Real.sqrt s ≤ s / (Real.log (s + 2)) ^ 2 ∧
      Real.sqrt s / 8192 ≤ s / (Real.log (s + 2)) ^ 4 := by
  have hspos : 0 < s := by positivity
  have hlogpos : 0 < Real.log (s + 2) :=
    Real.log_pos (by linarith)
  have hlog := log_le_eight_rpow (show (0:ℝ) ≤ s + 2 by linarith)
  have hlog2 : (Real.log (s + 2)) ^ 2 ≤
      64 * (s + 2) ^ ((1 : ℝ) / 4) := by
    have h := pow_le_pow_left₀ hlogpos.le hlog 2
    have hpow : ((s + 2) ^ ((1 : ℝ) / 8)) ^ 2 =
        (s + 2) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc (Real.log (s + 2)) ^ 2
        ≤ (8 * (s + 2) ^ ((1 : ℝ) / 8)) ^ 2 := h
      _ = 64 * (s + 2) ^ ((1 : ℝ) / 4) := by
          rw [mul_pow, hpow]; norm_num
  have hquarter : (s + 2) ^ ((1 : ℝ) / 4) ≤
      2 * s ^ ((1 : ℝ) / 4) := by
    calc (s + 2) ^ ((1 : ℝ) / 4) ≤ (16 * s) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 * s ^ ((1 : ℝ) / 4) := by
          rw [Real.mul_rpow (by norm_num) hspos.le]
          congr 1
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsquarter : (128 : ℝ) ≤ s ^ ((1 : ℝ) / 4) := by
    calc (128 : ℝ) = ((128 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ s ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity)
            (by norm_num; linarith) (by norm_num)
  have hlog2sqrt : (Real.log (s + 2)) ^ 2 ≤ Real.sqrt s := by
    calc (Real.log (s + 2)) ^ 2 ≤ 64 * (s + 2) ^ ((1 : ℝ) / 4) :=
          hlog2
      _ ≤ 128 * s ^ ((1 : ℝ) / 4) := by linarith
      _ ≤ s ^ ((1 : ℝ) / 4) * s ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hsquarter (by positivity)
      _ = Real.sqrt s := by
          rw [← Real.rpow_add hspos, Real.sqrt_eq_rpow]; norm_num
  have hlog4 : (Real.log (s + 2)) ^ 4 ≤ 8192 * Real.sqrt s := by
    have hsqrt2 : Real.sqrt (s + 2) ≤ 2 * Real.sqrt s := by
      calc Real.sqrt (s + 2) ≤ Real.sqrt (4 * s) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt s := by
            rw [Real.sqrt_mul (by norm_num)]
            norm_num [Real.sqrt_eq_cases]
    calc (Real.log (s + 2)) ^ 4 = ((Real.log (s + 2)) ^ 2) ^ 2 := by
          ring
      _ ≤ (64 * (s + 2) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlog2 2
      _ = 4096 * Real.sqrt (s + 2) := by
          have hpow : ((s + 2) ^ ((1 : ℝ) / 4)) ^ 2 =
              Real.sqrt (s + 2) := by
            rw [← Real.rpow_natCast,
              ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
            norm_num
          rw [mul_pow, hpow]; norm_num
      _ ≤ 8192 * Real.sqrt s := by linarith
  constructor
  · calc Real.sqrt s = s / Real.sqrt s := Real.div_sqrt.symm
      _ ≤ s / (Real.log (s + 2)) ^ 2 :=
          div_le_div_of_nonneg_left hspos.le (by positivity)
            hlog2sqrt
  · calc Real.sqrt s / 8192 = s / (8192 * Real.sqrt s) := by
          rw [div_eq_div_iff (by norm_num) (by positivity)]
          nlinarith [Real.mul_self_sqrt hspos.le]
      _ ≤ s / (Real.log (s + 2)) ^ 4 :=
          div_le_div_of_nonneg_left hspos.le (by positivity) hlog4

/-- Split-tsum monotonicity where the implication may use the
first-passage and length conditions. -/
lemma split_event_mono_of (s p : ℕ)
    (P Q : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
    [∀ us ws, Decidable (P us ws)] [∀ us ws, Decidable (Q us ws)]
    (h : ∀ us ws, firstPassIdx s us = some us.length →
      ws.length = p → P us ws → Q us ws) :
    (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ P us ws
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
    ≤ ∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
      if firstPassIdx s us = some us.length ∧ ws.length = p ∧ Q us ws
      then (us.map (fun v => holdProb v.1 v.2)).prod *
        (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
  have hmono := split_event_mono s p
    (fun us ws => firstPassIdx s us = some us.length ∧
      ws.length = p ∧ P us ws)
    (fun us ws => firstPassIdx s us = some us.length ∧
      ws.length = p ∧ Q us ws)
    (fun us ws hus => ⟨hus.1, hus.2.1, h us ws hus.1 hus.2.1 hus.2.2⟩)
  have heq : ∀ (R : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop)
      [∀ us ws, Decidable (R us ws)],
      (∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧
            (firstPassIdx s us = some us.length ∧ ws.length = p ∧
              R us ws)
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0)
      = ∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
        if firstPassIdx s us = some us.length ∧ ws.length = p ∧ R us ws
        then (us.map (fun v => holdProb v.1 v.2)).prod *
          (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
    intro R _instR
    refine tsum_congr fun us => tsum_congr fun ws => ?_
    by_cases hcond : firstPassIdx s us = some us.length ∧
        ws.length = p ∧ R us ws
    · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2.1, hcond⟩]
    · rw [if_neg hcond, if_neg]
      rintro ⟨-, -, hR⟩
      exact hcond hR
  rwa [heq P, heq Q] at hmono

/-- Exponential decay dominates the reciprocal. -/
lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 1 / y := by
  have h : y ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  calc Real.exp (-y) = 1 / Real.exp y := by
        rw [Real.exp_neg, one_div]
    _ ≤ 1 / y := one_div_le_one_div_of_le hy h

set_option maxHeartbeats 3200000 in
/-- Lemma 7.10 (large triangles are rarely encountered shortly after
a lengthy crossing): starting deep inside `Δ ∈ cornerSet`
(`s = l_Δ - l > m/log²m`, `m = n/2 - j`), after the first-passage
time `k` for `s`, the probability that the point after `k + p` steps
lies in a triangle of size `≥ s'` is `≪_A (1+p)/s' + exp(-c_A(1+p))`,
uniformly in `n, ξ`. Paths end exactly at `k + p` (genuine
probability, no free tails). -/
theorem lemma_7_10 :
    ∀ A : ℝ, 1 ≤ A →
    ∃ C c : ℝ, ∃ M₀ : ℕ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
      (Δ : ℕ × ℤ × ℝ) (p : ℕ) (s' : ℝ),
      ξ.val % 3 ≠ 0 →
      Δ ∈ cornerSet n ξ →
      (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2 →
      let m : ℕ := n / 2 - j
      let s : ℤ := Δ.2.1 - l
      M₀ ≤ m →
      (m : ℝ) / (Real.log m) ^ 2 < (s : ℝ) →
      1 ≤ s' → s' ≤ (m : ℝ) ^ (0.4 : ℝ) →
      (∑' vs : List (ℕ × ℕ),
        if ∃ k, firstPassIdx s.toNat vs = some k ∧ vs.length = k + p ∧
            ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
            ∃ q, (pathPoints j l vs)[k + p - 1]? = some q ∧
              q ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
        then ((vs.map (fun v => holdProb v.1 v.2)).prod)
        else 0)
        ≤ C * (1 + p) / s' + Real.exp (-c * (1 + p)) := by
  intro A hA
  obtain ⟨C₁, c₁, C₂, c₂, hC₁, hc₁, hC₂, hc₂, hexc⟩ :=
    exceptional_bound
  obtain ⟨C₃, hC₃, hmain⟩ := main_term_bound
  obtain ⟨M₁, hM₁⟩ := exists_nat_rpow_ge ((10 : ℝ) ^ 11)
    (y := (4 : ℝ) / 5) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := exists_nat_rpow_ge (100 : ℝ)
    (y := (1 : ℝ) / 5) (by norm_num)
  set B : ℝ := max 64 (2 * |Real.log C₁| / c₁ + 1) with hBdef
  have hB64 : (64 : ℝ) ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hA2 : (1 : ℝ) ≤ A ^ 2 := by nlinarith
  set c : ℝ := c₁ * B * A ^ 2 / 2 with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]; positivity
  have hclog : Real.log C₁ ≤ c := by
    have hBge : 2 * Real.log C₁ / c₁ ≤ B := by
      calc 2 * Real.log C₁ / c₁
          ≤ 2 * |Real.log C₁| / c₁ := by
            gcongr
            exact le_abs_self _
        _ ≤ 2 * |Real.log C₁| / c₁ + 1 := by linarith
        _ ≤ B := le_max_right _ _
    rw [hcdef]
    have h1 : Real.log C₁ ≤ c₁ * B / 2 := by
      rw [div_le_iff₀ hc₁] at hBge
      linarith
    calc Real.log C₁ ≤ c₁ * B / 2 := h1
      _ ≤ c₁ * B * A ^ 2 / 2 := by
          have h := mul_le_mul_of_nonneg_left hA2
            (show (0:ℝ) ≤ c₁ * B / 2 by positivity)
          calc c₁ * B / 2 = (c₁ * B / 2) * 1 := by ring
            _ ≤ (c₁ * B / 2) * A ^ 2 := h
            _ = c₁ * B * A ^ 2 / 2 := by ring
  set Cdev : ℝ := 81920 * C₂ / c₂ with hCdevdef
  have hCdevpos : 0 < Cdev := by rw [hCdevdef]; positivity
  set C : ℝ := 100 * B * A ^ 2 + C₃ * (B * A ^ 2 + 1) + Cdev with hCdef
  have hCpos : 0 < C := by
    rw [hCdef]
    positivity
  refine ⟨C, c, max (max M₁ M₂) 2, hCpos, hcpos, ?_⟩
  intro n ξ j l Δ p s' hξ hΔ hmem m s hm hs hs'1 hs'le
  have hm1 : (10 : ℝ) ^ 11 ≤ (m : ℝ) ^ ((4 : ℝ) / 5) :=
    hM₁ m (le_trans (le_trans (le_max_left M₁ M₂)
      (le_max_left _ _)) hm)
  have hm2 : (100 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) :=
    hM₂ m (le_trans (le_trans (le_max_right M₁ M₂)
      (le_max_left _ _)) hm)
  have hmge2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  set sNat : ℕ := s.toNat with hsNatdef
  have hsposR : 0 < (s : ℝ) := by
    have hnonneg : (0:ℝ) ≤ (m : ℝ) / (Real.log m) ^ 2 :=
      div_nonneg (by positivity) (by positivity)
    linarith
  have hspos : 0 < s := by exact_mod_cast hsposR
  have hsNatR : (sNat : ℝ) = (s : ℝ) := by
    rw [hsNatdef]
    exact_mod_cast Int.toNat_of_nonneg hspos.le
  have hsNat_eq : (sNat : ℝ) = (Δ.2.1 : ℝ) - l := by
    have hsdef : s = Δ.2.1 - l := rfl
    rw [hsNatR, hsdef]
    push_cast
    ring
  obtain ⟨hs_pow, hs_big, hs_sqrt⟩ := assembly_s_bounds
    (x := (m : ℝ)) (s := (sNat : ℝ)) (by positivity) hm1 hm2
    (by rw [hsNatR]; exact hs)
  rw [show (0.4 : ℝ) = 2 / 5 by norm_num] at hs'le
  have hs'pos : 0 < s' := by linarith
  set q : ℝ := 1 + (p : ℝ) with hqdef
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef]
    have : (0:ℝ) ≤ p := by positivity
    linarith
  have hqpos : 0 < q := by linarith
  set P : List (ℕ × ℕ) → Prop := fun vs =>
    ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
      ∃ q0, (pathPoints j l vs)[vs.length - 1]? = some q0 ∧
        q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2 with hPdef
  have hLHS_eq :
      (∑' vs : List (ℕ × ℕ),
        if ∃ k, firstPassIdx sNat vs = some k ∧ vs.length = k + p ∧
            ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
            ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
              q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
        then ((vs.map (fun v => holdProb v.1 v.2)).prod)
        else 0)
      = ∑' vs : List (ℕ × ℕ),
        if ∃ k, firstPassIdx sNat vs = some k ∧ vs.length = k + p ∧
            P vs
        then ((vs.map (fun v => holdProb v.1 v.2)).prod)
        else 0 := by
    refine tsum_congr fun vs => ?_
    by_cases hcond : ∃ k, firstPassIdx sNat vs = some k ∧
        vs.length = k + p ∧
        ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
          ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
            q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
    · rw [if_pos hcond, if_pos]
      obtain ⟨k, hk, hlen, Δ', hΔ', hσ, q0, hq0, hqmem⟩ := hcond
      refine ⟨k, hk, hlen, ?_⟩
      rw [hPdef]
      exact ⟨Δ', hΔ', hσ, q0, by rw [hlen]; exact hq0, hqmem⟩
    · rw [if_neg hcond, if_neg]
      rintro ⟨k, hk, hlen, hP⟩
      apply hcond
      rw [hPdef] at hP
      obtain ⟨Δ', hΔ', hσ, q0, hq0, hqmem⟩ := hP
      exact ⟨k, hk, hlen, Δ', hΔ', hσ, q0,
        by rw [← hlen]; exact hq0, hqmem⟩
  have hLHS_le_one :
      (∑' vs : List (ℕ × ℕ),
        if ∃ k, firstPassIdx sNat vs = some k ∧ vs.length = k + p ∧
            ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
            ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
              q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
        then ((vs.map (fun v => holdProb v.1 v.2)).prod)
        else 0) ≤ 1 := by
    rw [hLHS_eq]
    exact firstPass_tsum_le_one sNat p P
  by_cases htriv : s' ≤ 100 * B * A ^ 2 * q
  · have hCge : 100 * B * A ^ 2 ≤ C := by
      rw [hCdef]
      nlinarith [hC₃, hCdevpos, hBpos,
        show (0:ℝ) < A ^ 2 by positivity]
    have h1le : (1 : ℝ) ≤ C * q / s' := by
      rw [le_div_iff₀ hs'pos]
      calc 1 * s' = s' := by ring
        _ ≤ 100 * B * A ^ 2 * q := htriv
        _ ≤ C * q := by
            have h := mul_le_mul_of_nonneg_right hCge hqpos.le
            calc 100 * B * A ^ 2 * q
                = (100 * B * A ^ 2) * q := by ring
              _ ≤ C * q := h
    calc (∑' vs : List (ℕ × ℕ),
          if ∃ k, firstPassIdx sNat vs = some k ∧ vs.length = k + p ∧
              ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
              ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
                q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
          then ((vs.map (fun v => holdProb v.1 v.2)).prod)
          else 0) ≤ 1 := hLHS_le_one
      _ ≤ C * q / s' := h1le
      _ ≤ C * q / s' + Real.exp (-c * q) :=
          le_add_of_nonneg_right (Real.exp_pos _).le
  · push_neg at htriv
    set T : ℝ := B * A ^ 2 * q with hTdef
    have hBA64 : (64 : ℝ) ≤ B * A ^ 2 := by
      calc (64 : ℝ) = 64 * 1 := by ring
        _ ≤ B * A ^ 2 :=
            mul_le_mul hB64 hA2 (by norm_num) (by linarith)
    have hT100 : T ≤ s' / 100 := by
      rw [hTdef]
      linarith
    have hs'10 : (10 : ℝ) ≤ s' := by
      have hprod : (64 : ℝ) * 1 ≤ (B * A ^ 2) * q :=
        mul_le_mul hBA64 hq1 (by norm_num) (by linarith)
      linarith
    have hsNat1000 : 1000 ≤ sNat := by
      have h : (1000 : ℝ) ≤ sNat := by
        have h9 : (1000 : ℝ) ≤ (10 : ℝ) ^ 9 := by norm_num
        linarith
      exact_mod_cast h
    have hm25 : (10000 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ ((m : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hm2 2
        _ = (m : ℝ) ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hTs : T ≤ (sNat : ℝ) / 8 := by
      have hTle : T ≤ (m : ℝ) ^ ((2 : ℝ) / 5) / 100 := by
        linarith [hT100, hs'le]
      have hm45eq : (m : ℝ) ^ ((4 : ℝ) / 5) =
          (m : ℝ) ^ ((2 : ℝ) / 5) * (m : ℝ) ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < m))]
        norm_num
      have hprod : 10000 * (m : ℝ) ^ ((2 : ℝ) / 5) ≤
          (m : ℝ) ^ ((2 : ℝ) / 5) * (m : ℝ) ^ ((2 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right hm25 (by positivity)
      linarith [hs_pow, hTle, hprod, hm45eq]
    have hsep : s' / 10 ≤ Real.sqrt (1 + (sNat : ℝ)) := by
      refine le_of_lt ?_
      calc s' / 10 ≤ (m : ℝ) ^ ((2 : ℝ) / 5) / 10 := by
            linarith [hs'le]
        _ < Real.sqrt (sNat : ℝ) := hs_sqrt
        _ ≤ Real.sqrt (1 + (sNat : ℝ)) :=
            Real.sqrt_le_sqrt (by
              have : (0:ℝ) ≤ sNat := by positivity
              linarith)
    obtain ⟨hDsqrt, hKsqrt⟩ := assembly_DK_bounds
      (s := (sNat : ℝ)) hs_big.le
    have hqle : 6400 * q ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
      have hprod : 64 * q ≤ (B * A ^ 2) * q :=
        mul_le_mul_of_nonneg_right hBA64 hqpos.le
      linarith [htriv, hs'le, hprod]
    have hpD : 4 * (p : ℝ) ≤
        ((sNat : ℝ) / (Real.log ((sNat : ℝ) + 2)) ^ 2) / 4 := by
      have hpq : (p : ℝ) ≤ q := by
        rw [hqdef]
        have : (0:ℝ) ≤ (1:ℝ) := by norm_num
        linarith
      linarith [hDsqrt, hs_sqrt, hqle, hpq]
    have hmain_bound := hmain n ξ j l Δ sNat p s' T hξ hΔ hmem
      hsNat_eq hsNat1000 hs'10 hT100 hTs (by rw [hTdef]; positivity)
      hsep
    have hexc_bound := hexc sNat (by omega) p A B hA hB64 hpD
    classical
    have hsplit_bound :
        (∑' vs : List (ℕ × ℕ),
          if ∃ k, firstPassIdx sNat vs = some k ∧ vs.length = k + p ∧
              ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
              ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
                q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
          then ((vs.map (fun v => holdProb v.1 v.2)).prod)
          else 0)
        ≤ C₃ * (T + 1) / s' +
          (C₁ * Real.exp (-c₁ * B * A ^ 2 * (1 + (p : ℝ))) +
            C₂ * Real.exp (-c₂ * (sNat : ℝ) /
              (Real.log ((sNat : ℝ) + 2)) ^ 4)) := by
      have h1 :
          (∑' vs : List (ℕ × ℕ),
            if ∃ k, firstPassIdx sNat vs = some k ∧
                vs.length = k + p ∧
                ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
                ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
                  q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
            then ((vs.map (fun v => holdProb v.1 v.2)).prod)
            else 0)
          ≤ ∑' us : List (ℕ × ℕ), ∑' ws : List (ℕ × ℕ),
            if firstPassIdx sNat us = some us.length ∧
                ws.length = p ∧
                (mainEvent n ξ j l sNat s' T
                    ((sNat : ℝ) /
                      (Real.log ((sNat : ℝ) + 2)) ^ 2) us ws ∨
                  ((sNat : ℝ) + B * A ^ 2 * (1 + (p : ℝ)) ≤
                      (us.sum.2 : ℝ) + (ws.sum.2 : ℝ) ∨
                    (sNat : ℝ) /
                        (Real.log ((sNat : ℝ) + 2)) ^ 2 ≤
                      |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) -
                        (sNat : ℝ) / 4|))
            then (us.map (fun v => holdProb v.1 v.2)).prod *
              (ws.map (fun v => holdProb v.1 v.2)).prod else 0 := by
        rw [hLHS_eq, firstPass_tsum_split]
        refine split_event_mono_of sNat p
          (fun us ws => P (us ++ ws))
          (fun us ws => mainEvent n ξ j l sNat s' T
              ((sNat : ℝ) / (Real.log ((sNat : ℝ) + 2)) ^ 2)
              us ws ∨
            ((sNat : ℝ) + B * A ^ 2 * (1 + (p : ℝ)) ≤
                (us.sum.2 : ℝ) + (ws.sum.2 : ℝ) ∨
              (sNat : ℝ) / (Real.log ((sNat : ℝ) + 2)) ^ 2 ≤
                |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) -
                  (sNat : ℝ) / 4|)) ?_
        intro us ws hus hws hP
        rw [hPdef] at hP
        obtain ⟨Δ', hΔ', hσ, q0, hq0, hqmem⟩ := hP
        have hlen : (us ++ ws).length = us.length + p := by
          simp [hws]
        have hpos : 1 ≤ us.length + p := by
          by_contra hlt
          push_neg at hlt
          have husnil : us = [] := by
            cases us with
            | nil => rfl
            | cons _ _ => simp at hlt
          subst husnil
          rw [firstPassIdx_eq_some_iff] at hus
          obtain ⟨-, hgt, -⟩ := hus
          simp at hgt
        have hloc := pathPoints_append_getElem?_last j l
          (us := us) (ws := ws) (k := us.length) (p := p)
          rfl hws hpos
        rw [hlen, hloc] at hq0
        have hqeq : q0 =
            (j + (us.map Prod.fst).sum + (ws.map Prod.fst).sum,
              l + (((us.map Prod.snd).sum +
                (ws.map Prod.snd).sum : ℕ) : ℤ)) :=
          (Option.some.inj hq0).symm
        by_cases hexcev :
            (sNat : ℝ) + B * A ^ 2 * (1 + (p : ℝ)) ≤
                (us.sum.2 : ℝ) + (ws.sum.2 : ℝ) ∨
              (sNat : ℝ) / (Real.log ((sNat : ℝ) + 2)) ^ 2 ≤
                |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) -
                  (sNat : ℝ) / 4|
        · exact Or.inr hexcev
        · left
          push_neg at hexcev
          obtain ⟨hL, hJ⟩ := hexcev
          have hTeq : T = B * A ^ 2 * (1 + (p : ℝ)) := by
            rw [hTdef, hqdef]
          refine ⟨Δ', hΔ', hσ, ?_, ?_, hJ⟩
          · rw [hqeq] at hqmem
            rw [list_sum_fst us, list_sum_fst ws,
              list_sum_snd us, list_sum_snd ws]
            exact hqmem
          · rw [hTeq]
            exact hL
      have h2 := split_event_le sNat p
        (fun us ws => mainEvent n ξ j l sNat s' T
          ((sNat : ℝ) / (Real.log ((sNat : ℝ) + 2)) ^ 2) us ws)
        (fun us ws =>
          (sNat : ℝ) + B * A ^ 2 * (1 + (p : ℝ)) ≤
              (us.sum.2 : ℝ) + (ws.sum.2 : ℝ) ∨
            (sNat : ℝ) / (Real.log ((sNat : ℝ) + 2)) ^ 2 ≤
              |(us.sum.1 : ℝ) + (ws.sum.1 : ℝ) - (sNat : ℝ) / 4|)
      exact le_trans h1 (le_trans h2
        (add_le_add hmain_bound hexc_bound))
    have hmain_le : C₃ * (T + 1) / s' ≤
        C₃ * (B * A ^ 2 + 1) * q / s' := by
      have hT1 : T + 1 ≤ (B * A ^ 2 + 1) * q := by
        rw [hTdef]
        have h : B * A ^ 2 * q + 1 ≤ B * A ^ 2 * q + q := by
          linarith only [hq1]
        calc B * A ^ 2 * q + 1 ≤ B * A ^ 2 * q + q := h
          _ = (B * A ^ 2 + 1) * q := by ring
      calc C₃ * (T + 1) / s'
          ≤ C₃ * ((B * A ^ 2 + 1) * q) / s' :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT1 hC₃.le) hs'pos.le
        _ = C₃ * (B * A ^ 2 + 1) * q / s' := by ring
    have hdev_le : C₂ * Real.exp (-c₂ * (sNat : ℝ) /
          (Real.log ((sNat : ℝ) + 2)) ^ 4) ≤ Cdev * q / s' := by
      set K : ℝ := (sNat : ℝ) /
        (Real.log ((sNat : ℝ) + 2)) ^ 4 with hKdef
      have hKge : s' / 81920 ≤ K := by
        linarith [hKsqrt, hs_sqrt, hs'le]
      have hKpos : 0 < K := by
        have : 0 < s' / 81920 := by positivity
        linarith
      calc C₂ * Real.exp (-c₂ * (sNat : ℝ) /
              (Real.log ((sNat : ℝ) + 2)) ^ 4)
          = C₂ * Real.exp (-(c₂ * K)) := by
            rw [hKdef]
            congr 1
            congr 1
            ring
        _ ≤ C₂ * (1 / (c₂ * K)) :=
            mul_le_mul_of_nonneg_left
              (exp_neg_le_inv (mul_pos hc₂ hKpos)) hC₂.le
        _ ≤ Cdev / s' := by
            have hden : c₂ * (s' / 81920) ≤ c₂ * K :=
              mul_le_mul_of_nonneg_left hKge hc₂.le
            calc C₂ * (1 / (c₂ * K))
                ≤ C₂ * (1 / (c₂ * (s' / 81920))) :=
                  mul_le_mul_of_nonneg_left
                    (one_div_le_one_div_of_le (by positivity) hden)
                    hC₂.le
              _ = Cdev / s' := by
                  rw [hCdevdef]
                  field_simp
        _ ≤ Cdev * q / s' := by
            refine div_le_div_of_nonneg_right ?_ hs'pos.le
            calc Cdev = Cdev * 1 := by ring
              _ ≤ Cdev * q :=
                  mul_le_mul_of_nonneg_left hq1 hCdevpos.le
    have hover_le : C₁ * Real.exp (-c₁ * B * A ^ 2 *
          (1 + (p : ℝ))) ≤ Real.exp (-c * q) := by
      calc C₁ * Real.exp (-c₁ * B * A ^ 2 * (1 + (p : ℝ)))
          = Real.exp (Real.log C₁) * Real.exp (-(2 * c * q)) := by
            rw [Real.exp_log hC₁]
            congr 1
            rw [hcdef, hqdef]
            ring
        _ = Real.exp (Real.log C₁ - 2 * c * q) := by
            rw [← Real.exp_add]
            congr 1
        _ ≤ Real.exp (-c * q) :=
            Real.exp_le_exp.mpr (by nlinarith [hclog, hq1, hcpos])
    calc (∑' vs : List (ℕ × ℕ),
          if ∃ k, firstPassIdx sNat vs = some k ∧ vs.length = k + p ∧
              ∃ Δ' ∈ cornerSet n ξ, s' ≤ Δ'.2.2 ∧
              ∃ q0, (pathPoints j l vs)[k + p - 1]? = some q0 ∧
                q0 ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2
          then ((vs.map (fun v => holdProb v.1 v.2)).prod)
          else 0)
        ≤ C₃ * (T + 1) / s' +
          (C₁ * Real.exp (-c₁ * B * A ^ 2 * (1 + (p : ℝ))) +
            C₂ * Real.exp (-c₂ * (sNat : ℝ) /
              (Real.log ((sNat : ℝ) + 2)) ^ 4)) := hsplit_bound
      _ ≤ C * q / s' + Real.exp (-c * q) := by
          have hCsplit : C * q / s' =
              (100 * B * A ^ 2) * q / s' +
                C₃ * (B * A ^ 2 + 1) * q / s' + Cdev * q / s' := by
            rw [hCdef]
            ring
          have hnonneg : (0:ℝ) ≤ (100 * B * A ^ 2) * q / s' := by
            positivity
          linarith only [hmain_le, hdev_le, hover_le, hCsplit,
            hnonneg]


/-- Proposition 7.3 (renewal process encounters many white points, (7.10),
in the `Q` form (7.36)): the expected white-gain product, started from a
fresh `Hold` draw, decays faster than any power of `n`. (The paper's
(7.10) is this via the renewal identification (7.27)/(7.28).) -/
theorem prop_7_3 (n : ℕ) (ξ : ZMod (3 ^ n)) :
    ξ.val % 3 ≠ 0 →
    ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      (∑' v : ℕ × ℕ, holdProb v.1 v.2 * Q n ξ v.1 (v.2 : ℤ))
        ≤ C * (n : ℝ) ^ (-A) := by
  sorry

/-- Proposition 7.1 (key Fourier decay estimate, §7 — Slice 3 target).
Statement byte-identical to the one formerly in `Collatz.TaoMixing`. -/
theorem prop_7_1 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n),
      ξ.val % 3 ≠ 0 → ‖syracChar n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.17 (decay of the characteristic function).
Statement byte-identical to the one formerly in `Collatz.TaoMixing`. -/
theorem prop_1_17 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n),
      ξ.val % 3 ≠ 0 → ‖fourierCoeff n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.14 in the regime `0.9n ≤ m ≤ n` (6.1).
Statement byte-identical to the one formerly in `Collatz.TaoMixing`. -/
theorem prop_1_14_narrow :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → 9 * n ≤ 10 * m → m ≤ n →
      osc m n (syracProb n) ≤ C * (m : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.14 (fine-scale mixing of `n`-Syracuse offsets).
Statement byte-identical to the one formerly in `Collatz.TaoMixing`. -/
theorem prop_1_14 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      osc m n (syracProb n) ≤ C * (m : ℝ) ^ (-A) := by
  sorry

#print axioms prop_1_14

end Collatz.TaoFourier

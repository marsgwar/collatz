import Collatz.TaoMixing
import Collatz.TaoChernoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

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

/-- The white-point gain at a single point: `exp(-ε³)` if white, `1` if
black. -/
noncomputable def whiteGain (n : ℕ) (ξ : ZMod (3 ^ n)) (p : ℕ × ℤ) : ℝ :=
  if isWhite n ξ p.1 p.2 then Real.exp (-(fourierEps ^ 3)) else 1

/-- The renewal expectation of a path functional `F`: the `∑'` over
exit-truncated Hold paths, weighted by `∏ holdProb`. -/
noncomputable def renewalExp (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (F : List (ℕ × ℕ) → ℝ) : ℝ :=
  ∑' vs : List (ℕ × ℕ),
    if exitsAtEnd n j vs
    then ((vs.map (fun v => holdProb v.1 v.2)).prod) * F vs
    else 0

/-- The functional `Q(j, l)` (7.34): the expected white-gain product along
the renewal process starting at `(j, l)`. -/
noncomputable def Q (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) : ℝ :=
  renewalExp n ξ j l (fun vs => ((pathPoints j l vs).map (whiteGain n ξ)).prod)

/-- The two-dimensional Chernoff envelope for `Hold` sums (the Lemma 2.2
instance for `Hold`, via Lemma 7.6): `exp(-min((x²+y²)/n, √(x²+y²)))`. -/
noncomputable def chernoffEnv2 (n : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-min ((x ^ 2 + y ^ 2) / n) (Real.sqrt (x ^ 2 + y ^ 2)))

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
  sorry

/-- Lemma 7.6 (basic properties of the holding time): total mass 1, mean
`(4, 16)`, and an exponential tail. (The non-degeneracy — not supported in
any coset of a proper subgroup of `ℤ²` — is the remaining hypothesis of
Lemma 2.2; it is consumed only by `holdChernoff`.) -/
theorem lemma_7_6 :
    (∑' v : ℕ × ℕ, holdProb v.1 v.2) = 1 ∧
    (∑' v : ℕ × ℕ, holdProb v.1 v.2 * v.1) = 4 ∧
    (∑' v : ℕ × ℕ, holdProb v.1 v.2 * v.2) = 16 ∧
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
      (∑' v : ℕ × ℕ,
        if (v.1 : ℝ) + (v.2 : ℝ) ≥ lam then holdProb v.1 v.2 else 0)
        ≤ Real.exp (-c₀ * lam) := by
  sorry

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

/-- Lemma 7.4 (structure of the black set): the black points in the strip
`[n/2] × ℤ` form a disjoint union of triangles, each contained in
`[n/2 - 10·log(1/ε)] × ℤ`, any two separated by at least
`(1/10)·log(1/ε)` (Euclidean distance). -/
theorem lemma_7_4 (n : ℕ) (ξ : ZMod (3 ^ n)) :
    ξ.val % 3 ≠ 0 →
    ∃ T : Finset (ℕ × ℤ × ℝ),
      (∀ Δ ∈ T, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2, p.1 ≤ n / 2) ∧
      (∀ Δ ∈ T, ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2,
        (p.1 : ℝ) ≤ (n / 2 : ℝ) - 10 * Real.log (1 / fourierEps)) ∧
      (∀ Δ ∈ T, ∀ Δ' ∈ T, Δ ≠ Δ' →
        ∀ p ∈ triangle Δ.1 Δ.2.1 Δ.2.2, ∀ p' ∈ triangle Δ'.1 Δ'.2.1 Δ'.2.2,
          (1 / 10 : ℝ) * Real.log (1 / fourierEps) ≤
            Real.sqrt (((p.1 : ℝ) - p'.1) ^ 2 + ((p.2 : ℝ) - p'.2) ^ 2)) ∧
      (∀ Δ ∈ T, ∀ Δ' ∈ T, Δ ≠ Δ' →
        Disjoint (triangle Δ.1 Δ.2.1 Δ.2.2) (triangle Δ'.1 Δ'.2.1 Δ'.2.2)) ∧
      (∀ j : ℕ, ∀ l : ℤ, j ≤ n / 2 → isBlack n ξ j l →
        ∃ Δ ∈ T, (j, l) ∈ triangle Δ.1 Δ.2.1 Δ.2.2) := by
  sorry

/-- The first-passage index: the least `k` such that the second coordinate
of the `k`-th partial sum of `vs` exceeds `s` (`none` if it never does). -/
noncomputable def firstPassIdx (s : ℕ) (vs : List (ℕ × ℕ)) : Option ℕ :=
  (List.range (vs.length + 1)).find?
    (fun k => s < (vs.take k).sum.2) |>.map id

/-- The first-passage location: the partial sum at `firstPassIdx`. -/
noncomputable def firstPassLoc (s : ℕ) (vs : List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  firstPassIdx s vs |>.map (fun k => (vs.take k).sum)

/-- The first-passage location distribution: the probability (as a path
`∑'`) that the first-passage location for level `s` is exactly `(j, l)`. -/
noncomputable def firstPassProb (s : ℕ) (j l : ℕ) : ℝ :=
  ∑' vs : List (ℕ × ℕ),
    if firstPassLoc s vs = some (j, l)
    then ((vs.map (fun v => holdProb v.1 v.2)).prod)
    else 0

/-- Lemma 7.7 (distribution of first passage location): the first-passage
location is roughly uniform in a `(1+s)^{1/2}`-wide band around
`(s/4, s)`, with an exponential tail in `l - s`. (7.31) -/
theorem lemma_7_7 :
    ∃ C : ℝ, ∃ c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℕ, ∀ j l : ℕ, s < l →
      firstPassProb s j l ≤
        C * Real.exp (-c * ((l : ℝ) - s)) / Real.sqrt (1 + s) *
          chernoffEnv (1 + s) (c * ((j : ℝ) - s / 4)) := by
  sorry

/-- (7.35): the recursion for `Q`. -/
theorem Q_recursion (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ) :
    Q n ξ j l =
      (if isWhite n ξ j l then Real.exp (-(fourierEps ^ 3)) else 1) *
        (∑' v : ℕ × ℕ, holdProb v.1 v.2 *
          Q n ξ (j + v.1) (l + (v.2 : ℤ))) := by
  sorry

/-- The maximal functional `Q_m` (7.38): the supremum of
`max(⌊n/2⌋ - j, 1)^A · Q(j, l)` over `j ≥ ⌊n/2⌋ - m`. -/
noncomputable def Qm (n : ℕ) (ξ : ZMod (3 ^ n)) (A : ℝ) (m : ℕ) : ℝ :=
  ⨆ (j : ℕ) (l : ℤ),
    if n / 2 - m ≤ j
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
    ∃ C : ℝ, ∀ j : ℕ, ∀ l : ℤ,
      Q n ξ j l ≤ C * (max (((n / 2 : ℕ) : ℝ) - j) 1) ^ (-A) := by
  sorry

/-- The number of *distinct* triangles of `T` hit by a path starting at
`(j, l)`: the paper's `r` (the stopping times `t_1, …, t_r` enter a new
triangle each time, and every triangle hit is entered at some `t_i`). -/
noncomputable def triCount (T : Finset (ℕ × ℤ × ℝ)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) : ℕ :=
  (T.filter (fun Δ => ∃ p ∈ pathPoints j l vs,
    p ∈ triangle Δ.1 Δ.2.1 Δ.2.2)).card

/-- The number of white points among the first `K` points of a path
starting at `(j, l)`. -/
noncomputable def whiteCountUpTo (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (vs : List (ℕ × ℕ)) (K : ℕ) : ℕ :=
  ((pathPoints j l vs).take K).countP (fun p => isWhite n ξ p.1 p.2)

/-- Lemma 7.9 (many triangles usually imply many white points, (7.57)):
when the renewal process passes through at least `R` distinct triangles,
it usually also visits many white points among its first `min(r, R)`
renewal points. (Stated with the point-count proxies `triCount` /
`whiteCountUpTo` for the paper's stopping-time counts; the two agree
because each stopping time enters a new triangle.) -/
theorem lemma_7_9 (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (T : Finset (ℕ × ℤ × ℝ)) (R : ℕ) :
    renewalExp n ξ j l (fun vs =>
      if R ≤ triCount T j l vs
      then Real.exp (-(whiteCountUpTo n ξ j l vs
              (min (triCount T j l vs) R) : ℝ) +
            fourierEps * min (triCount T j l vs) R)
      else 0)
      ≤ Real.exp fourierEps := by
  sorry

/-- Whether the `(k+p)`-th point of a path (where `k` is the first-passage
index for level `s`) lies in a triangle of `T` of size at least `s'`. -/
def inBigTriangleAfter (T : Finset (ℕ × ℤ × ℝ)) (s : ℕ) (p : ℕ) (s' : ℝ)
    (j : ℕ) (l : ℤ) (vs : List (ℕ × ℕ)) : Prop :=
  ∃ k, firstPassIdx s vs = some k ∧
    ∃ Δ ∈ T, s' ≤ Δ.2.2 ∧
      ∃ q, (pathPoints j l vs)[k + p]? = some q ∧
        q ∈ triangle Δ.1 Δ.2.1 Δ.2.2

/-- Lemma 7.10 (large triangles are rarely encountered shortly after a
lengthy crossing): after the first-passage time `k` for a deep `s`, the
probability of landing in a triangle of size `≥ s'` within `p` further
steps is at most `C·(1+p)/s'` plus an exponential tail in `p`. -/
theorem lemma_7_10 (n : ℕ) (ξ : ZMod (3 ^ n)) (j : ℕ) (l : ℤ)
    (T : Finset (ℕ × ℤ × ℝ)) (s : ℕ) (p : ℕ) (s' : ℝ) :
    ∃ C : ℝ, ∃ c : ℝ, 0 < C ∧ 0 < c ∧
      (∑' vs : List (ℕ × ℕ),
        if inBigTriangleAfter T s p s' j l vs
        then ((vs.map (fun v => holdProb v.1 v.2)).prod)
        else 0)
        ≤ C * (1 + p) / s' + Real.exp (-c * (1 + p)) := by
  sorry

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

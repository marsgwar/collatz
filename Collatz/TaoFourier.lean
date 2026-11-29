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

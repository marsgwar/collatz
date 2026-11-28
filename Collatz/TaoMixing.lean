import Collatz.TaoSyracuse
import Collatz.TaoChernoff
import Mathlib.Analysis.Fourier.ZMod

open Classical
open Collatz.TaoSyracuse
open scoped BigOperators

/-!
# Tao 2019, slice 2: fine-scale mixing of Syracuse offsets (§6)

All theorems proved (0 sorries). Check with
`lake env lean Collatz/TaoMixing.lean` — 0 errors, 0 sorry warnings.

## What this is

The second slice of Tao's "Almost all orbits of the Collatz map attain almost
bounded values" (arXiv:1909.03562): the Syracuse random variable
`Syrac(Z/3^nZ)` — the offset `F_n` of `n` iid geometrics, mod `3^n` — is
near-uniform at fine `3`-adic scales. This is the second input (with
Proposition 1.9) to the first-passage stabilisation, Proposition 1.11.

## Paper references (arXiv v7)

- (1.22): `Syrac(Z/3^nZ) ≡ F_n(Geom(2)^n) mod 3^n`.
- (1.23): projection compatibility `Syrac(Z/3^nZ) mod 3^k ≡ Syrac(Z/3^kZ)`.
- (1.25), (1.29): `Syrac ≡ 2^-a_1 + 3·2^-a_[1,2] + … + 3^(n-1)·2^-a_[1,n]`
  (the offset of the *reversed* tuple).
- Lemma 1.12: recursive formula for the Syrac distribution.
- (1.26)/(1.27): Proposition 1.14 and the oscillation `Osc_{m,n}`.
- (1.28): Proposition 1.17, Fourier decay `|E e^{-2πiξ·Syrac/3^n}| ≪ n^-A`.
- §6: Proposition 1.14 from Proposition 1.17 — good event `E` (6.2),
  stopping time `k ≈ n·log3/(2log2)`, the split of `X_n` at `k+1`,
  Plancherel (6.10), Lemma 6.2 (injectivity of `F_n`), Corollary 6.3
  (3-adic separation), collision bound.
- §7: Proposition 7.1, `S_χ(n) ≪ n^-A` — the proof of Proposition 1.17.

## Design choices

- Everything is in the repo's counting style: the Syrac distribution is a
  `∑'` over positive `List ℕ` tuples of the geometric weight, never a
  `PMF` / measure object. `syracVal a n` is the residue of `F_n(a.reverse)`
  mod `3^n`, computed from the integer numerator `offsetNum` and the explicit
  inverse of 2 mod `3^n`, `(3^n+1)/2`.
- The oscillation (1.27) uses `Y'.val % 3^m = Y.val % 3^m` for the
  `mod 3^m` classes (avoids carrying a divisibility hypothesis in the def).
- Fourier coefficients are `ZMod.dft` of the Syrac PMF, which is exactly the
  paper's `E e^{-2πiξ·Syrac/3^n}` (note `dft` already carries the minus sign).
- Decay rates are `∀ A > 0, ∃ C, … ≤ C * m^-A` (the Lean rendering of
  `≪_A`), and "n sufficiently large" is `∃ N₀, ∀ n ≥ N₀, …`.
- The `3`-adic separation (Corollary 6.3) and the collision bound carry the
  paper's `0.99` constant from (6.8); the size estimate it feeds on is the
  paper's own computation (`log²2 / (4 log(4/3)) ≈ 0.42 < 0.99·log 2`).

## What is provable now, and what is not

- Provable in this slice (no new analysis): `two_mul_invTwo`,
  `syracProb_nonneg`, `syracProb_sum`, `syracVal_proj`, `osc_le_two`,
  `syrOffset_injective` (Lemma 6.2), `syracVal_split`, `plancherel_osc`
  (finite Plancherel from `ZMod.dft` orthogonality — not found ready-made
  in Mathlib), `syracVal_prefix_injective` (Corollary 6.3),
  `collision_bound`, `fourierCoeff_eq_syracChar`.
- Blocked on Lemma 2.2 (§2, Chernoff-type local bound — not yet built):
  `good_event_compl`.
- Blocked on §7 (Slice 3): `prop_1_17` and `prop_7_1` (the Fourier decay
  itself), hence `prop_1_14_narrow` and `prop_1_14` (whose §6 assembly
  consumes Proposition 1.17).

## Not in this slice

- §7 (Proposition 7.1: white-point cancellation, black triangles, renewal
  process) — Slice 3, the hard core.
- §5 (Proposition 1.11, first passage) and §3 (Theorem 3.1) — later slices,
  conditional on Propositions 1.9 and 1.14.
-/

namespace Collatz.TaoMixing

/-- `NeZero (3 ^ n)` for the `ZMod` Fourier API (`ZMod.dft`, `ZMod.stdAddChar`). -/
instance {n : ℕ} : NeZero (3 ^ n) :=
  ⟨pow_ne_zero n (by norm_num)⟩

/-- The inverse of `2` mod `3^n`, explicitly `(3^n + 1) / 2`. -/
def invTwo (n : ℕ) : ZMod (3 ^ n) :=
  (((3 ^ n + 1) / 2 : ℕ) : ZMod (3 ^ n))

/-- The Syracuse offset of the tuple `a`, mod `3^n`: the residue of
`F_n(a.reverse)` (paper (1.29)). Uses `offsetNum a.reverse / 2^|a|`. -/
def syracVal (a : List ℕ) (n : ℕ) : ZMod (3 ^ n) :=
  (offsetNum a.reverse : ZMod (3 ^ n)) * (invTwo n) ^ a.sum

/-- The distribution of `Syrac(Z/3^nZ)` (1.22): the pushforward of
`Geom(2)^n` under the offset map, as a `∑'` over positive tuples. -/
noncomputable def syracProb (n : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  ∑' a : List ℕ,
    if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum
    else 0

/-- The oscillation (1.27): `L¹` distance of a tuple from its averages over
`mod 3^m` classes. -/
noncomputable def osc (m n : ℕ) (c : ZMod (3 ^ n) → ℝ) : ℝ :=
  ∑ Y : ZMod (3 ^ n),
    |c Y - (1 / 3 : ℝ) ^ (n - m) *
      ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'|

/-- The geometric weight of a positive length-`n` tuple. -/
noncomputable def tupleProb (n : ℕ) (a : List ℕ) : ℝ :=
  if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then (1 / 2 : ℝ) ^ a.sum else 0

/-- The interval sum `a_[i,j] = a_i + … + a_j` (1-indexed). -/
def intervalSum (a : List ℕ) (i j : ℕ) : ℕ :=
  ((a.drop (i - 1)).take (j - i + 1)).sum

/-- The good event `E` (6.2): every interval sum stays within
`C * (√((j-i) * log n) + log n)` of its mean `2 * (j - i)`. -/
noncomputable def goodTuple (C : ℝ) (n : ℕ) (a : List ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ n →
    |(intervalSum a i j : ℝ) - 2 * ((j : ℝ) - (i : ℝ))|
      ≤ C * (Real.sqrt (((j : ℝ) - (i : ℝ)) * Real.log n) + Real.log n)

/-- The good bounds (6.12) on intervals inside the prefix `a_1, …, a_{k+1}`. -/
noncomputable def goodPrefix (C : ℝ) (n k : ℕ) (a : List ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k + 1 →
    |(intervalSum a (i + 1) j : ℝ) - 2 * ((j : ℝ) - (i : ℝ))|
      ≤ C * (Real.sqrt (((j : ℝ) - (i : ℝ)) * Real.log n) + Real.log n)

/-- The low-part conditions `E_k ∧ B_k ∧ C_{k,l}` (up to the `l`-range,
which is a hypothesis in the theorems that use this): good prefix bounds
plus `a_[1,k+1] = l`. -/
noncomputable def lowCond (C : ℝ) (n k l : ℕ) (a : List ℕ) : Prop :=
  goodPrefix C n k a ∧ (a.take (k + 1)).sum = l

/-- The joint probability that the low part `F_{k+1}(a_{k+1}, …, a_1)` equals
`Y mod 3^n` and the low conditions hold. -/
noncomputable def lowProb (n k l : ℕ) (C : ℝ) (Y : ZMod (3 ^ n)) : ℝ :=
  ∑' a : List ℕ,
    if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ lowCond C n k l a ∧
        syracVal (a.take (k + 1)) n = Y
    then (1 / 2 : ℝ) ^ a.sum else 0

/-- The Fourier coefficient `E e^{-2πiξ·Syrac/3^n}` (1.28), as `ZMod.dft`
of the Syrac PMF. -/
noncomputable def fourierCoeff (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  ZMod.dft (fun Y => (syracProb n Y : ℂ)) ξ

/-- The §7 quantity `S_χ(n)` (7.2): the expected character of the Syracuse
sum, as a `∑'` over positive tuples. -/
noncomputable def syracChar (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  ∑' a : List ℕ,
    if a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
    then ((1 / 2 : ℂ) ^ a.sum) * ZMod.stdAddChar (-(ξ * syracVal a n))
    else 0

theorem two_mul_invTwo (n : ℕ) : (2 : ZMod (3 ^ n)) * invTwo n = 1 := by
  have h2 : (2 : ℕ) * ((3 ^ n + 1) / 2) = 3 ^ n + 1 := by
    have hmod : (3 ^ n) % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    omega
  have hcast : ((3 ^ n + 1 : ℕ) : ZMod (3 ^ n)) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  have h3 : (2 : ZMod (3 ^ n)) * (((3 ^ n + 1) / 2 : ℕ) : ZMod (3 ^ n))
      = (((2 * ((3 ^ n + 1) / 2) : ℕ)) : ZMod (3 ^ n)) := by
    norm_cast
  unfold invTwo
  rw [h3, h2]
  exact hcast

theorem syracProb_nonneg (n : ℕ) (Y : ZMod (3 ^ n)) : 0 ≤ syracProb n Y := by
  unfold syracProb
  apply tsum_nonneg
  intro a
  split_ifs <;> positivity

theorem syracProb_sum (n : ℕ) : ∑ Y : ZMod (3 ^ n), syracProb n Y = 1 := by
  have hQ : ∀ k : ℕ, Summable (fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) ∧
        (∑' b : List ℕ, (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)) = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · apply summable_of_ne_finset_zero (s := {[]})
        intro b hb
        simp only [Finset.mem_singleton] at hb
        by_cases hbl : b.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hbl) hb
        · simp [hbl]
      · rw [tsum_eq_single []]
        · simp
        · intro b hb
          by_cases hbl : b.length = 0
          · exact absurd (List.length_eq_zero_iff.mp hbl) hb
          · simp [hbl]
    | succ k ih =>
      have hsumG : Summable (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
          (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) := by
        apply summable_mul_of_summable_norm
          (f := fun x : ℕ => (1 / 2 : ℝ) ^ x)
          (g := fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)
        · have heq : (fun x : ℕ => ‖(1 / 2 : ℝ) ^ x‖) = (fun x : ℕ => (1 / 2 : ℝ) ^ x) := by
            funext x
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [heq]
          exact summable_geometric_two
        · have heq : (fun b : List ℕ => ‖if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0‖)
              = (fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) := by
            funext b
            by_cases hb : b.length = k
            · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · rw [ite_eq_right hb, norm_zero]
          rw [heq]
          exact ih.1
      have hi : Function.Injective
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro ⟨p, hp⟩ ⟨q, hq⟩ h
        dsimp only at h
        injection h with h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
      have hf : Function.support (fun a : List ℕ => if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) ⊆
          Set.range (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro a ha
        have hne : (if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
        by_cases hlen : a.length = k + 1
        · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
            cases a with
            | nil => simp at hlen
            | cons x b => exact ⟨x, b, rfl⟩
          have hb : b.length = k := by
            have h2 : (x :: b).length = k + 1 := hlen
            simpa using h2
          have hGne : (1 / 2 : ℝ) ^ x *
              (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) ≠ 0 := by
            rw [ite_eq_left hb]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
          exact ⟨⟨(x, b), hGne⟩, rfl⟩
        · exact absurd (ite_eq_right hlen) hne
      have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)),
          (if ((fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).length = k + 1
            then (1 / 2 : ℝ) ^ ((fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).sum else 0)
          = (1 / 2 : ℝ) ^ x.1.1 *
            (if x.1.2.length = k then (1 / 2 : ℝ) ^ x.1.2.sum else 0) := by
        intro ⟨p, hp⟩
        have hpne : (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0) ≠ 0 := hp
        have hplen : p.2.length = k := by
          by_contra hcon
          apply hpne
          rw [ite_eq_right hcon, mul_zero]
        show (if (p.1 :: p.2).length = k + 1 then (1 / 2 : ℝ) ^ (p.1 :: p.2).sum else 0) =
          (1 / 2 : ℝ) ^ p.1 * (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)
        rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.sum_cons, pow_add]
      have hval : (∑' a : List ℕ, (if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0))
          = ∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) :=
        tsum_eq_tsum_of_ne_zero_bij
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg
      have hsumF : Summable (fun a : List ℕ => if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) := by
        obtain ⟨s, hs⟩ := hsumG
        exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
      have hprod : (∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0))) = 2 * 2 ^ k := by
        have htsum : (∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
              (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)))
            = (∑' x : ℕ, (1 / 2 : ℝ) ^ x) *
              (∑' b : List ℕ, (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)) :=
          (Summable.tsum_mul_tsum summable_geometric_two ih.1 hsumG).symm
        rw [htsum, tsum_geometric_two, ih.2]
      refine ⟨hsumF, ?_⟩
      rw [hval, hprod, pow_succ]
      ring

  have hsum_map : ∀ b : List ℕ, (b.map (·+1)).sum = b.sum + b.length := by
    intro b
    induction b with
    | nil => simp
    | cons x b ih =>
      show (x + 1) + (b.map (·+1)).sum = (x + b.sum) + (b.length + 1)
      rw [ih]
      omega
  have hmap_inv : ∀ b : List ℕ, (b.map (·+1)).map (·-1) = b := by
    intro b
    induction b with
    | nil => rfl
    | cons x b ih => simp only [List.map_cons, Nat.add_sub_cancel, ih]
  have hmap_pos : ∀ a : List ℕ, (∀ x ∈ a, 1 ≤ x) → (a.map (·-1)).map (·+1) = a := by
    intro a
    induction a with
    | nil => intro _; rfl
    | cons x a ih =>
      intro ha
      have hx : 1 ≤ x := ha x (by simp)
      have ha' : ∀ y ∈ a, 1 ≤ y := fun y hy => ha y (by simp [hy])
      simp only [List.map_cons, Nat.sub_add_cancel hx, ih ha']
  have hP : Summable (fun a : List ℕ => if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) ∧
      (∑' a : List ℕ, (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0)) = 1 := by
    have hsumG : Summable (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) := by
      apply Summable.mul_left
      exact (hQ n).1
    have hvalG : (∑' b : List ℕ, ((1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0))) = 1 := by
      rw [tsum_mul_left, (hQ n).2, ← mul_pow]
      norm_num
    have hi : Function.Injective (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) := by
      intro ⟨b, hb⟩ ⟨c, hc⟩ h
      dsimp only at h
      have hbc : b = c := by
        have h1 := congrArg (List.map (·-1)) h
        rwa [hmap_inv, hmap_inv] at h1
      exact Subtype.ext hbc
    have hf : Function.support (fun a : List ℕ => if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) ⊆
        Set.range (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) := by
      intro a ha
      have hne : (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
      by_cases hPc : a.length = n ∧ ∀ x ∈ a, 1 ≤ x
      · refine ⟨⟨a.map (·-1), ?_⟩, ?_⟩
        · show (1 / 2 : ℝ) ^ n * (if (a.map (·-1)).length = n then (1 / 2 : ℝ) ^ (a.map (·-1)).sum else 0) ≠ 0
          have hlen : (a.map (·-1)).length = n := by
            rw [List.length_map]; exact hPc.1
          rw [ite_eq_left hlen]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
        · exact hmap_pos a hPc.2
      · exact absurd (ite_eq_right hPc) hne
    have hfg : ∀ x : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)),
        (if ((fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) x).length = n ∧
            ∀ y ∈ ((fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) x), 1 ≤ y
          then (1 / 2 : ℝ) ^ ((fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) x).sum else 0)
        = (1 / 2 : ℝ) ^ n * (if x.1.length = n then (1 / 2 : ℝ) ^ x.1.sum else 0) := by
      intro ⟨b, hb⟩
      show (if (b.map (·+1)).length = n ∧ ∀ y ∈ b.map (·+1), 1 ≤ y then (1 / 2 : ℝ) ^ (b.map (·+1)).sum else 0) =
        (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)
      by_cases hlen : b.length = n
      · have hcond : (b.map (·+1)).length = n ∧ ∀ y ∈ b.map (·+1), 1 ≤ y := by
          constructor
          · rw [List.length_map]; exact hlen
          · intro y hy
            rw [List.mem_map] at hy
            obtain ⟨z, _, hz⟩ := hy
            rw [← hz]; exact Nat.le_add_left 1 z
        rw [ite_eq_left hcond, ite_eq_left hlen, hsum_map, hlen, pow_add, mul_comm]
      · have hcond : ¬ ((b.map (·+1)).length = n ∧ ∀ y ∈ b.map (·+1), 1 ≤ y) := by
          intro h
          apply hlen
          rw [List.length_map] at h
          exact h.1
        rw [ite_eq_right hcond, ite_eq_right hlen, mul_zero]
    have hval : (∑' a : List ℕ, (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0))
        = ∑' b : List ℕ, ((1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) :=
      tsum_eq_tsum_of_ne_zero_bij
        (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) hi hf hfg
    have hsumF : Summable (fun a : List ℕ => if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) := by
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ n * (if b.length = n then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) hi hf hfg).mpr hs⟩
    exact ⟨hsumF, by rw [hval, hvalG]⟩
  have hfib : ∀ Y : ZMod (3 ^ n), Summable (fun a : List ℕ =>
      if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0) := by
    intro Y
    apply Summable.of_nonneg_of_le (f := fun a : List ℕ => if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0)
    · intro a; split_ifs <;> positivity
    · intro a
      by_cases h : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
      · rw [ite_eq_right h]; split_ifs <;> positivity
    · exact hP.1
  have hinner : ∀ a : List ℕ, (∑' Y : ZMod (3 ^ n), (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0))
      = (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) := by
    intro a
    rw [tsum_eq_sum (s := Finset.univ) (by simp)]
    by_cases hPc : a.length = n ∧ ∀ x ∈ a, 1 ≤ x
    · have hcond : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = syracVal a n := ⟨hPc.1, hPc.2, rfl⟩
      rw [Finset.sum_eq_single (syracVal a n), ite_eq_left hcond, ite_eq_left hPc]
      · intro b _ hb
        exact ite_eq_right (fun h => hb h.2.2.symm)
      · intro hcon
        exact (hcon (Finset.mem_univ _)).elim
    · rw [ite_eq_right hPc]
      apply Finset.sum_eq_zero
      intro Y _
      exact ite_eq_right (fun h => hPc ⟨h.1, h.2.1⟩)
  have hU : Summable (Function.uncurry (fun Y : ZMod (3 ^ n) => fun a : List ℕ =>
      if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0)) := by
    apply Summable.of_nonneg_of_le (f := fun p : ZMod (3 ^ n) × List ℕ =>
      (if p.2.length = n ∧ ∀ x ∈ p.2, 1 ≤ x then (1 / 2 : ℝ) ^ p.2.sum else 0))
    · intro p
      show 0 ≤ (if p.2.length = n ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ syracVal p.2 n = p.1 then (1 / 2 : ℝ) ^ p.2.sum else 0)
      split_ifs <;> positivity
    · intro p
      show (if p.2.length = n ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ syracVal p.2 n = p.1 then (1 / 2 : ℝ) ^ p.2.sum else 0) ≤
        (if p.2.length = n ∧ ∀ x ∈ p.2, 1 ≤ x then (1 / 2 : ℝ) ^ p.2.sum else 0)
      by_cases h : p.2.length = n ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ syracVal p.2 n = p.1
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
      · rw [ite_eq_right h]; split_ifs <;> positivity
    · have hprod : Summable (fun p : ZMod (3 ^ n) × List ℕ =>
          (if p.2.length = n ∧ ∀ x ∈ p.2, 1 ≤ x then (1 / 2 : ℝ) ^ p.2.sum else 0)) := by
        have h := summable_mul_of_summable_norm
          (f := fun _ : ZMod (3 ^ n) => (1 : ℝ))
          (g := fun a : List ℕ => if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0)
          (by
            show Summable (fun _ : ZMod (3 ^ n) => ‖(1 : ℝ)‖)
            have heq : (fun _ : ZMod (3 ^ n) => ‖(1 : ℝ)‖) = fun _ : ZMod (3 ^ n) => (1 : ℝ) := by
              funext x; exact norm_one
            rw [heq]
            apply summable_of_ne_finset_zero (s := Finset.univ)
            intro x hx
            exact absurd hx (by simp))
          (by
            show Summable (fun a : List ℕ => ‖if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0‖)
            have heq : (fun a : List ℕ => ‖if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0‖)
                = (fun a : List ℕ => if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) := by
              funext a
              by_cases ha : a.length = n ∧ ∀ x ∈ a, 1 ≤ x
              · rw [ite_eq_left ha, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              · rw [ite_eq_right ha, norm_zero]
            rw [heq]; exact hP.1)
        simpa using h
      exact hprod
  calc ∑ Y : ZMod (3 ^ n), syracProb n Y
      = ∑' Y : ZMod (3 ^ n), syracProb n Y :=
        (tsum_eq_sum (s := Finset.univ) (f := fun Y : ZMod (3 ^ n) => syracProb n Y) (by simp)).symm
    _ = ∑' Y : ZMod (3 ^ n), ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0) := by
        simp only [syracProb]
    _ = ∑' a : List ℕ, ∑' Y : ZMod (3 ^ n), (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0) :=
        (Summable.tsum_comm' hU hfib (fun a => by
          apply summable_of_ne_finset_zero (s := Finset.univ)
          intro Y hY
          exact absurd hY (by simp))).symm
    _ = ∑' a : List ℕ, (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) := by
        congr 1
        ext a
        exact hinner a
    _ = 1 := hP.2


/-- Projection compatibility (1.23). -/
theorem syracVal_proj {m n : ℕ} (a : List ℕ) (hmn : m ≤ n) :
    ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (syracVal a n)
      = syracVal a m := by
  have hinv : ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (invTwo n) = invTwo m := by
    have h1 : (2 : ZMod (3 ^ m)) *
        ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (invTwo n) = 1 := by
      rw [← map_ofNat (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m))) 2,
        ← map_mul, two_mul_invTwo, map_one]
    have h2 : (2 : ZMod (3 ^ m)) * invTwo m = 1 := two_mul_invTwo m
    calc ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (invTwo n)
        = 1 * ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (invTwo n) := (one_mul _).symm
      _ = ((2 : ZMod (3 ^ m)) * invTwo m) *
            ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (invTwo n) := by rw [h2]
      _ = ((2 : ZMod (3 ^ m)) *
            ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (invTwo n)) * invTwo m := by ring
      _ = 1 * invTwo m := by rw [h1]
      _ = invTwo m := one_mul _
  unfold syracVal
  rw [map_mul, map_pow, hinv, map_natCast]

theorem osc_le_two {m n : ℕ} (c : ZMod (3 ^ n) → ℝ) (hnn : ∀ Y, 0 ≤ c Y)
    (hsum : ∑ Y, c Y = 1) : osc m n c ≤ 2 := by
  have hcard : ∀ r : ℕ, r < 3 ^ m → r < 3 ^ n →
      ((Finset.univ : Finset (ZMod (3 ^ n))).filter
        (fun Y => r = Y.val % 3 ^ m)).card = 3 ^ (n - m) := by
    intro r hrm hrn
    have hbound : ∀ k : ℕ, k < 3 ^ (n - m) → r + k * 3 ^ m < 3 ^ n := by
      intro k hk
      by_cases hmn : m ≤ n
      · have hsplit : (3 : ℕ) ^ n = 3 ^ m * 3 ^ (n - m) := by
          rw [← pow_add]; congr 1; omega
        have hA : (0 : ℕ) < 3 ^ m := by positivity
        have hB : (0 : ℕ) < 3 ^ (n - m) := by positivity
        have hk1 : k ≤ 3 ^ (n - m) - 1 := by omega
        have hr1 : r ≤ 3 ^ m - 1 := by omega
        calc r + k * 3 ^ m ≤ (3 ^ m - 1) + (3 ^ (n - m) - 1) * 3 ^ m := by
              apply Nat.add_le_add hr1
              exact Nat.mul_le_mul_right _ hk1
          _ = 3 ^ m * 3 ^ (n - m) - 1 := by
              have hX : 3 ^ m ≤ 3 ^ m * 3 ^ (n - m) :=
                Nat.le_mul_of_pos_right _ hB
              rw [Nat.sub_mul, one_mul, mul_comm (3 ^ (n - m)) (3 ^ m)]
              omega
          _ < 3 ^ m * 3 ^ (n - m) := by omega
          _ = 3 ^ n := hsplit.symm
      · have hnm : n - m = 0 := by omega
        rw [hnm] at hk
        simp only [pow_zero] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        simpa using hrn
    rw [show (3 : ℕ) ^ (n - m) = (Finset.range (3 ^ (n - m))).card from
      (Finset.card_range _).symm]
    apply Finset.card_nbij (fun Y : ZMod (3 ^ n) => Y.val / 3 ^ m)
    · intro Y hY
      rw [Finset.mem_coe, Finset.mem_filter] at hY
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt : Y.val < 3 ^ n := ZMod.val_lt Y
      by_cases hmn : m ≤ n
      · have hsplit : (3 : ℕ) ^ n = 3 ^ m * 3 ^ (n - m) := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (by positivity : (0 : ℕ) < 3 ^ m)]
        rw [mul_comm, ← hsplit]
        exact hlt
      · have hnm : n - m = 0 := by omega
        rw [hnm, pow_zero]
        show Y.val / 3 ^ m < 1
        rw [Nat.div_eq_of_lt]
        · exact one_pos
        · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ m))
    · intro Y₁ hY₁ Y₂ hY₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hY₁ hY₂
      simp only at h
      have hval : Y₁.val = Y₂.val := by
        have e1 := Nat.div_add_mod Y₁.val (3 ^ m)
        have e2 := Nat.div_add_mod Y₂.val (3 ^ m)
        rw [← hY₁.2] at e1
        rw [← hY₂.2] at e2
        rw [h] at e1
        omega
      exact (ZMod.val_injective (3 ^ n)) hval
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨((r + k * 3 ^ m : ℕ) : ZMod (3 ^ n)), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt := hbound k hk
        rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hrm]
      · have hlt := hbound k hk
        simp only
        rw [ZMod.val_natCast_of_lt hlt,
          Nat.add_mul_div_right _ _ (by positivity : (0 : ℕ) < 3 ^ m),
          Nat.div_eq_of_lt hrm, zero_add]
  have hswap : ∑ Y : ZMod (3 ^ n),
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'
      = (3 : ℝ) ^ (n - m) * ∑ Y' : ZMod (3 ^ n), c Y' := by
    have step3 : ∀ Y' : ZMod (3 ^ n),
        ∑ Y : ZMod (3 ^ n), (if Y'.val % 3 ^ m = Y.val % 3 ^ m then c Y' else 0)
        = (3 : ℝ) ^ (n - m) * c Y' := by
      intro Y'
      rw [← Finset.sum_filter, Finset.sum_const,
        hcard (Y'.val % 3 ^ m) (Nat.mod_lt _ (by positivity))
          (lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt Y'))]
      simp [nsmul_eq_mul]
    calc ∑ Y : ZMod (3 ^ n),
          ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'
        = ∑ Y : ZMod (3 ^ n), ∑ Y' : ZMod (3 ^ n),
            (if Y'.val % 3 ^ m = Y.val % 3 ^ m then c Y' else 0) := by
          apply Finset.sum_congr rfl
          intro Y _
          rw [Finset.sum_filter]
      _ = ∑ Y' : ZMod (3 ^ n), ∑ Y : ZMod (3 ^ n),
            (if Y'.val % 3 ^ m = Y.val % 3 ^ m then c Y' else 0) :=
          Finset.sum_comm
      _ = ∑ Y' : ZMod (3 ^ n), (3 : ℝ) ^ (n - m) * c Y' :=
          Finset.sum_congr rfl (fun Y' _ => step3 Y')
      _ = (3 : ℝ) ^ (n - m) * ∑ Y' : ZMod (3 ^ n), c Y' := by
          rw [Finset.mul_sum]
  have havg : ∑ Y : ZMod (3 ^ n),
      (1 / 3 : ℝ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'
      = 1 := by
    rw [← Finset.mul_sum, hswap, hsum, mul_one, ← mul_pow]
    norm_num
  unfold osc
  calc ∑ Y : ZMod (3 ^ n),
        |c Y - (1 / 3 : ℝ) ^ (n - m) *
          ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'|
      ≤ ∑ Y : ZMod (3 ^ n),
        (c Y + (1 / 3 : ℝ) ^ (n - m) *
          ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y') := by
        apply Finset.sum_le_sum
        intro Y _
        have h1 : 0 ≤ c Y := hnn Y
        have h2 : 0 ≤ (1 / 3 : ℝ) ^ (n - m) *
            ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y' := by
          apply mul_nonneg (by positivity)
          apply Finset.sum_nonneg
          intro Y' _
          exact hnn Y'
        calc |c Y - (1 / 3 : ℝ) ^ (n - m) *
              ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'|
            ≤ |c Y| + |(1 / 3 : ℝ) ^ (n - m) *
              ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'| :=
              abs_sub _ _
          _ = c Y + (1 / 3 : ℝ) ^ (n - m) *
              ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y' := by
              rw [abs_of_nonneg h1, abs_of_nonneg h2]
    _ = ∑ Y : ZMod (3 ^ n), c Y +
          ∑ Y : ZMod (3 ^ n), (1 / 3 : ℝ) ^ (n - m) *
            ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y' := by
        rw [Finset.sum_add_distrib]
    _ = 1 + 1 := by rw [hsum, havg]
    _ = 2 := by norm_num

/-- Lemma 6.2: the `n`-Syracuse offset map is injective on positive tuples. -/
theorem syrOffset_injective {n : ℕ} (a b : List ℕ) (ha : a.length = n)
    (hb : b.length = n) (hposa : ∀ x ∈ a, 1 ≤ x) (hposb : ∀ x ∈ b, 1 ≤ x)
    (h : syrOffset a = syrOffset b) : a = b := by
  have hcons : ∀ (x : ℕ) (rest : List ℕ),
      offsetNum (x :: rest) = 3 ^ rest.length + 2 ^ x * offsetNum rest := by
    intro x rest
    unfold offsetNum
    have hlen : (x :: rest).length = rest.length + 1 := rfl
    rw [hlen, Finset.sum_range_succ']
    have hf0 : 3 ^ (rest.length + 1 - 1 - 0) * 2 ^ ((x :: rest).sum - ((x :: rest).drop 0).sum)
        = 3 ^ rest.length := by
      simp
    rw [hf0]
    have htail : (∑ i ∈ Finset.range rest.length,
        3 ^ (rest.length + 1 - 1 - (i + 1)) * 2 ^ ((x :: rest).sum - ((x :: rest).drop (i + 1)).sum))
        = 2 ^ x * (∑ i ∈ Finset.range rest.length,
          3 ^ (rest.length - 1 - i) * 2 ^ (rest.sum - (rest.drop i).sum)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < rest.length := Finset.mem_range.mp hi
      have hdrop : (x :: rest).drop (i + 1) = rest.drop i := rfl
      have hle : (rest.drop i).sum ≤ rest.sum := sum_drop_le rest i
      have hexp1 : rest.length + 1 - 1 - (i + 1) = rest.length - 1 - i := by omega
      have hexp2 : (x :: rest).sum - ((x :: rest).drop (i + 1)).sum
          = x + (rest.sum - (rest.drop i).sum) := by
        rw [hdrop]
        simp only [List.sum_cons]
        omega
      rw [hexp1, hexp2, pow_add]
      ring
    rw [htail]
    exact add_comm _ _
  have h2 : ∀ l : List ℕ, (2 : ℚ) ^ l.sum * syrOffset l = (offsetNum l : ℚ) := by
    intro l
    have hh := affVal_eq l 0
    rw [show affVal l 0 = syrOffset l from by unfold affVal; simp] at hh
    simpa using hh
  have hsum : a.sum = b.sum := by
    by_cases hn0 : n = 0
    · have ha0 : a = [] := List.length_eq_zero_iff.mp (by rw [ha]; exact hn0)
      have hb0 : b = [] := List.length_eq_zero_iff.mp (by rw [hb]; exact hn0)
      rw [ha0, hb0]
    · have hlena : 1 ≤ a.length := by rw [ha]; omega
      have hlenb : 1 ≤ b.length := by rw [hb]; omega
      have hoddA : Odd (offsetNum a) := offsetNum_odd a hposa hlena
      have hoddB : Odd (offsetNum b) := offsetNum_odd b hposb hlenb
      have hA : (offsetNum a : ℚ) = (2 : ℚ) ^ a.sum * syrOffset a := (h2 a).symm
      have hB : (offsetNum b : ℚ) = (2 : ℚ) ^ b.sum * syrOffset b := (h2 b).symm
      have hcross : (2 : ℕ) ^ a.sum * offsetNum b = (2 : ℕ) ^ b.sum * offsetNum a := by
        have hq : (2 : ℚ) ^ a.sum * (offsetNum b : ℚ) = (2 : ℚ) ^ b.sum * (offsetNum a : ℚ) := by
          rw [hA, hB, h]
          ring
        exact_mod_cast hq
      have hfacA : Nat.factorization ((2 : ℕ) ^ a.sum * offsetNum b) 2 = a.sum := by
        have h2a : Nat.factorization ((2 : ℕ) ^ a.sum) 2 = a.sum := by
          rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
          exact Finsupp.single_eq_same
        have h0b : Nat.factorization (offsetNum b) 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
            (Nat.not_even_iff_odd.mpr hoddB) (even_iff_two_dvd.mpr hdvd))
        rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ a.sum ≠ 0) (by
          intro hz
          obtain ⟨k, hk⟩ := hoddB
          omega), Finsupp.add_apply, h2a, h0b, add_zero]
      have hfacB : Nat.factorization ((2 : ℕ) ^ b.sum * offsetNum a) 2 = b.sum := by
        have h2b : Nat.factorization ((2 : ℕ) ^ b.sum) 2 = b.sum := by
          rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
          exact Finsupp.single_eq_same
        have h0a : Nat.factorization (offsetNum a) 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
            (Nat.not_even_iff_odd.mpr hoddA) (even_iff_two_dvd.mpr hdvd))
        rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ b.sum ≠ 0) (by
          intro hz
          obtain ⟨k, hk⟩ := hoddA
          omega), Finsupp.add_apply, h2b, h0a, add_zero]
      rw [hcross] at hfacA
      rw [hfacB] at hfacA
      exact hfacA.symm
  have hoff : offsetNum a = offsetNum b := by
    have hA : (offsetNum a : ℚ) = (2 : ℚ) ^ a.sum * syrOffset a := (h2 a).symm
    have hB : (offsetNum b : ℚ) = (2 : ℚ) ^ b.sum * syrOffset b := (h2 b).symm
    have hh : (offsetNum a : ℚ) = (offsetNum b : ℚ) := by rw [hA, hB, hsum, h]
    exact_mod_cast hh
  have key : ∀ (m : ℕ) (a b : List ℕ), a.length = m → b.length = m →
      (∀ x ∈ a, 1 ≤ x) → (∀ x ∈ b, 1 ≤ x) → a.sum = b.sum → offsetNum a = offsetNum b →
      a = b := by
    intro m
    induction m with
    | zero =>
      intro a b ha hb _ _ _ _
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      have hb0 : b = [] := List.length_eq_zero_iff.mp hb
      rw [ha0, hb0]
    | succ m ih =>
      intro a b ha hb hposa hposb hsum hoff
      obtain ⟨x, a', rfl⟩ : ∃ x a', a = x :: a' := by
        cases a with
        | nil => simp at ha
        | cons x a' => exact ⟨x, a', rfl⟩
      obtain ⟨y, b', rfl⟩ : ∃ y b', b = y :: b' := by
        cases b with
        | nil => simp at hb
        | cons y b' => exact ⟨y, b', rfl⟩
      have ha' : a'.length = m := by
        have h1 : (x :: a').length = m + 1 := ha
        simp only [List.length_cons] at h1
        omega
      have hb' : b'.length = m := by
        have h1 : (y :: b').length = m + 1 := hb
        simp only [List.length_cons] at h1
        omega
      have hposa' : ∀ z ∈ a', 1 ≤ z := fun z hz => hposa z (List.mem_cons_of_mem x hz)
      have hposb' : ∀ z ∈ b', 1 ≤ z := fun z hz => hposb z (List.mem_cons_of_mem y hz)
      have hpeel : 3 ^ m + 2 ^ x * offsetNum a' = 3 ^ m + 2 ^ y * offsetNum b' := by
        have e1 := hcons x a'
        have e2 := hcons y b'
        rw [ha'] at e1
        rw [hb'] at e2
        rw [e1, e2] at hoff
        exact hoff
      have hcancel : 2 ^ x * offsetNum a' = 2 ^ y * offsetNum b' := Nat.add_left_cancel hpeel
      by_cases hm0 : m = 0
      · subst hm0
        have ha0 : a' = [] := List.length_eq_zero_iff.mp ha'
        have hb0 : b' = [] := List.length_eq_zero_iff.mp hb'
        rw [ha0, hb0] at hsum
        rw [ha0, hb0]
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [hsum]
      · have hoddA' : Odd (offsetNum a') := offsetNum_odd a' hposa' (by omega : 1 ≤ a'.length)
        have hoddB' : Odd (offsetNum b') := offsetNum_odd b' hposb' (by omega : 1 ≤ b'.length)
        have hxy : x = y := by
          have hfx : Nat.factorization (2 ^ x * offsetNum a') 2 = x := by
            have h2x : Nat.factorization ((2 : ℕ) ^ x) 2 = x := by
              rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
              exact Finsupp.single_eq_same
            have h0a : Nat.factorization (offsetNum a') 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
                (Nat.not_even_iff_odd.mpr hoddA') (even_iff_two_dvd.mpr hdvd))
            rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ x ≠ 0) (by
              intro hz
              obtain ⟨k, hk⟩ := hoddA'
              omega), Finsupp.add_apply, h2x, h0a, add_zero]
          have hfy : Nat.factorization (2 ^ y * offsetNum b') 2 = y := by
            have h2y : Nat.factorization ((2 : ℕ) ^ y) 2 = y := by
              rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
              exact Finsupp.single_eq_same
            have h0b : Nat.factorization (offsetNum b') 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
                (Nat.not_even_iff_odd.mpr hoddB') (even_iff_two_dvd.mpr hdvd))
            rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ y ≠ 0) (by
              intro hz
              obtain ⟨k, hk⟩ := hoddB'
              omega), Finsupp.add_apply, h2y, h0b, add_zero]
          rw [hcancel] at hfx
          rw [hfy] at hfx
          exact hfx.symm
        have hoff' : offsetNum a' = offsetNum b' := by
          rw [hxy] at hcancel
          exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ y) hcancel
        have hsum' : a'.sum = b'.sum := by
          have h1 : (x :: a').sum = (y :: b').sum := hsum
          simp only [List.sum_cons] at h1
          omega
        have hrec := ih a' b' ha' hb' hposa' hposb' hsum' hoff'
        rw [hxy, hrec]
  exact key n a b ha hb hposa hposb hsum hoff


/-- The split of `X_n` at `k+1` (§6): the offset of the reversed tuple is
the low part plus `3^(k+1) * 2^-l` times the offset of the tail. -/
theorem syracVal_split {n k : ℕ} (a : List ℕ) (ha : a.length = n)
    (hk : k + 1 ≤ n) :
    syrOffset a.reverse
      = syrOffset ((a.take (k + 1)).reverse)
        + (3 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (a.take (k + 1)).sum
          * syrOffset ((a.drop (k + 1)).reverse) := by
  have hrev : ∀ l : List ℕ, syrOffset l.reverse
      = ∑ j ∈ Finset.range l.length, (3 : ℚ) ^ j / (2 : ℚ) ^ (l.take (j + 1)).sum := by
    intro l
    unfold syrOffset
    rw [List.length_reverse]
    rw [← Finset.sum_range_reflect
      (fun i => (3 : ℚ) ^ (l.length - 1 - i) / (2 : ℚ) ^ ((l.reverse).drop i).sum) l.length]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < l.length := Finset.mem_range.mp hj
    have hexp : l.length - 1 - (l.length - 1 - j) = j := by omega
    have hdrop : (l.reverse).drop (l.length - 1 - j) = (l.take (j + 1)).reverse := by
      rw [List.drop_reverse, show l.length - (l.length - 1 - j) = j + 1 by omega]
    rw [hexp, hdrop, List.sum_reverse]
  have hlt : (a.take (k + 1)).length = k + 1 := by
    rw [List.length_take, ha]
    exact min_eq_left hk
  have hld : (a.drop (k + 1)).length = n - (k + 1) := by
    rw [List.length_drop, ha]
  rw [hrev a, ha, hrev (a.take (k + 1)), hlt, hrev (a.drop (k + 1)), hld]
  have hsplit : n = (k + 1) + (n - (k + 1)) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hfirst : (∑ j ∈ Finset.range (k + 1), (3 : ℚ) ^ j / (2 : ℚ) ^ (a.take (j + 1)).sum)
      = ∑ j ∈ Finset.range (k + 1),
        (3 : ℚ) ^ j / (2 : ℚ) ^ ((a.take (k + 1)).take (j + 1)).sum := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < k + 1 := Finset.mem_range.mp hj
    have htake : (a.take (k + 1)).take (j + 1) = a.take (j + 1) := by
      rw [List.take_take, min_eq_left (by omega : j + 1 ≤ k + 1)]
    rw [htake]
  have hsecond : (∑ j ∈ Finset.range (n - (k + 1)),
        (3 : ℚ) ^ ((k + 1) + j) / (2 : ℚ) ^ (a.take ((k + 1) + j + 1)).sum)
      = (3 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (a.take (k + 1)).sum
        * ∑ j ∈ Finset.range (n - (k + 1)),
          (3 : ℚ) ^ j / (2 : ℚ) ^ ((a.drop (k + 1)).take (j + 1)).sum := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n - (k + 1) := Finset.mem_range.mp hj
    have htake : a.take ((k + 1) + j + 1)
        = a.take (k + 1) ++ (a.drop (k + 1)).take (j + 1) := by
      have h1 : a = a.take (k + 1) ++ a.drop (k + 1) :=
        (List.take_append_drop (k + 1) a).symm
      conv_lhs => rw [h1, List.take_append]
      have ht1 : (a.take (k + 1)).take ((k + 1) + j + 1) = a.take (k + 1) := by
        apply List.take_of_length_le
        rw [hlt]; omega
      have hsub : (k + 1) + j + 1 - (a.take (k + 1)).length = j + 1 := by
        rw [hlt]; omega
      rw [ht1, hsub]
    rw [htake, List.sum_append, pow_add, pow_add, one_div, inv_pow]
    field_simp
    ring
  rw [hfirst, hsecond]


/-- Finite Plancherel for the oscillation (6.10): the `L²` distance from the
class averages equals the `L²` mass of the Fourier coefficients outside
`3^(n-m) * Z/3^nZ`. -/
theorem plancherel_osc {m n : ℕ} (hmn : m ≤ n) (g : ZMod (3 ^ n) → ℂ) :
    (3 : ℝ) ^ n * ∑ Y : ZMod (3 ^ n),
      ‖g Y - (1 / 3 : ℂ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          g Y'‖ ^ 2
    = ∑ ξ ∈ Finset.univ.filter
        (fun ξ : ZMod (3 ^ n) => ¬ (3 ^ (n - m) ∣ ξ.val)),
      ‖ZMod.dft g ξ‖ ^ 2 := by
  have hparseval : ∀ Φ : ZMod (3 ^ n) → ℂ,
      (∑ ξ : ZMod (3 ^ n), ‖ZMod.dft Φ ξ‖ ^ 2)
        = (3 ^ n : ℝ) * ∑ j : ZMod (3 ^ n), ‖Φ j‖ ^ 2 := by
    intro Φ
    have h1 : ∀ t : ZMod (3 ^ n),
        (∑ i : ZMod (3 ^ n), ZMod.stdAddChar (t * i))
          = if t = 0 then ((3 ^ n : ℕ) : ℂ) else 0 := by
      intro t
      split_ifs with ht
      · simp only [ht, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
          ZMod.card, nsmul_eq_mul, mul_one]
      · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (3 ^ n) ht)
    have hbil : ∀ Φ Ψ : ZMod (3 ^ n) → ℂ,
        (∑ ξ : ZMod (3 ^ n), ZMod.dft Φ ξ * ZMod.dft Ψ (-ξ))
          = ((3 ^ n : ℕ) : ℂ) * ∑ j : ZMod (3 ^ n), Φ j * Ψ j := by
      intro Φ Ψ
      calc (∑ ξ : ZMod (3 ^ n), ZMod.dft Φ ξ * ZMod.dft Ψ (-ξ))
          = ∑ j : ZMod (3 ^ n), ∑ k : ZMod (3 ^ n), Φ j * Ψ k
              * (∑ ξ : ZMod (3 ^ n), ZMod.stdAddChar ((k - j) * ξ)) := by
            simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul_sum]
            rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ξ _
            have hexp : -(j * ξ) + -(k * -ξ) = (k - j) * ξ := by ring
            calc (ZMod.stdAddChar (-(j * ξ)) * Φ j) * (ZMod.stdAddChar (-(k * -ξ)) * Ψ k)
                = (ZMod.stdAddChar (-(j * ξ)) * ZMod.stdAddChar (-(k * -ξ))) * (Φ j * Ψ k) := by ring
              _ = ZMod.stdAddChar ((k - j) * ξ) * (Φ j * Ψ k) := by
                  rw [← AddChar.map_add_eq_mul, hexp]
              _ = Φ j * Ψ k * ZMod.stdAddChar ((k - j) * ξ) := by ring
        _ = ∑ j : ZMod (3 ^ n), ∑ k : ZMod (3 ^ n), Φ j * Ψ k
              * (if k - j = 0 then ((3 ^ n : ℕ) : ℂ) else 0) := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            rw [h1]
        _ = ((3 ^ n : ℕ) : ℂ) * ∑ j : ZMod (3 ^ n), Φ j * Ψ j := by
            have hcollapse : ∀ j ∈ Finset.univ,
                (∑ k : ZMod (3 ^ n), Φ j * Ψ k * (if k - j = 0 then ((3 ^ n : ℕ) : ℂ) else 0))
                  = Φ j * Ψ j * ((3 ^ n : ℕ) : ℂ) := by
              intro j _
              have hterm : ∀ k ∈ Finset.univ,
                  Φ j * Ψ k * (if k - j = 0 then ((3 ^ n : ℕ) : ℂ) else 0)
                    = if k = j then Φ j * Ψ j * ((3 ^ n : ℕ) : ℂ) else 0 := by
                intro k _
                by_cases hkj : k = j
                · rw [hkj, ite_eq_left (sub_self j), ite_eq_left rfl]
                · rw [ite_eq_right hkj, ite_eq_right (fun h => hkj (sub_eq_zero.mp h)), mul_zero]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
            rw [Finset.sum_congr rfl hcollapse, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
    have hconjχ : ∀ x : ZMod (3 ^ n),
        (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
      intro x
      have h1n : ‖ZMod.stdAddChar x‖ = 1 := by
        rw [ZMod.stdAddChar_apply]
        exact Circle.norm_coe _
      rw [← Complex.inv_eq_conj h1n, ← AddChar.map_neg_eq_inv]
    have hconjDft : ∀ (Φ : ZMod (3 ^ n) → ℂ) (ξ : ZMod (3 ^ n)),
        (starRingEnd ℂ) (ZMod.dft Φ ξ) = ZMod.dft (fun j => (starRingEnd ℂ) (Φ j)) (-ξ) := by
      intro Φ ξ
      simp only [ZMod.dft_apply, smul_eq_mul]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, hconjχ]
      congr 1
      congr 1
      ring
    have hparsevalC : (∑ ξ : ZMod (3 ^ n), ZMod.dft Φ ξ * (starRingEnd ℂ) (ZMod.dft Φ ξ))
        = ((3 ^ n : ℕ) : ℂ) * ∑ j : ZMod (3 ^ n), Φ j * (starRingEnd ℂ) (Φ j) := by
      have h := hbil Φ (fun j => (starRingEnd ℂ) (Φ j))
      have h2 : ∀ ξ : ZMod (3 ^ n),
          ZMod.dft (fun j => (starRingEnd ℂ) (Φ j)) (-ξ) = (starRingEnd ℂ) (ZMod.dft Φ ξ) := by
        intro ξ
        exact (hconjDft Φ ξ).symm
      simp only [h2] at h
      exact h
    have hnorm : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hL : (∑ ξ : ZMod (3 ^ n), ((‖ZMod.dft Φ ξ‖ ^ 2 : ℝ) : ℂ))
        = ∑ ξ : ZMod (3 ^ n), ZMod.dft Φ ξ * (starRingEnd ℂ) (ZMod.dft Φ ξ) := by
      apply Finset.sum_congr rfl
      intro ξ _
      exact (hnorm (ZMod.dft Φ ξ)).symm
    have hR : (∑ j : ZMod (3 ^ n), ((‖Φ j‖ ^ 2 : ℝ) : ℂ))
        = ∑ j : ZMod (3 ^ n), Φ j * (starRingEnd ℂ) (Φ j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (hnorm (Φ j)).symm
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, hL, hR]
    have hcast : (((3 ^ n : ℕ) : ℂ)) = ((3 ^ n : ℝ) : ℂ) := by push_cast; ring
    rw [← hcast]
    exact hparsevalC
  have hdftAvg : ∀ ξ : ZMod (3 ^ n),
      ZMod.dft (fun Y => (1 / 3 : ℂ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          g Y') ξ
        = if (3 ^ (n - m) ∣ ξ.val) then ZMod.dft g ξ else 0 := by
    intro ξ
    have hNK : 3 ^ n = 3 ^ m * 3 ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    have hposM : 0 < 3 ^ m := by positivity
    have hMN : 3 ^ m ∣ 3 ^ n := by rw [hNK]; exact Dvd.intro _ rfl
    -- subgroup sum
    have hsub : (∑ Z ∈ (Finset.range (3 ^ (n - m))).image
          (fun t => (((3 ^ m) * t : ℕ) : ZMod (3 ^ n))),
        ZMod.stdAddChar (Z * ξ))
        = if (3 ^ (n - m) ∣ ξ.val) then ((3 ^ (n - m) : ℕ) : ℂ) else 0 := by
      have hinj : ∀ a ∈ Finset.range (3 ^ (n - m)), ∀ b ∈ Finset.range (3 ^ (n - m)),
          ((((3 ^ m) * a : ℕ) : ZMod (3 ^ n))) = ((((3 ^ m) * b : ℕ) : ZMod (3 ^ n)))
            → a = b := by
        intro a ha b hb hab
        simp only [Finset.mem_range] at ha hb
        rw [ZMod.natCast_eq_natCast_iff] at hab
        have hlt_a : 3 ^ m * a < 3 ^ n := by
          calc 3 ^ m * a < 3 ^ m * 3 ^ (n - m) :=
                Nat.mul_lt_mul_of_pos_left ha hposM
            _ = 3 ^ n := hNK.symm
        have hlt_b : 3 ^ m * b < 3 ^ n := by
          calc 3 ^ m * b < 3 ^ m * 3 ^ (n - m) :=
                Nat.mul_lt_mul_of_pos_left hb hposM
            _ = 3 ^ n := hNK.symm
        have heq : 3 ^ m * a = 3 ^ m * b := Nat.ModEq.eq_of_lt_of_lt hab hlt_a hlt_b
        exact Nat.mul_left_cancel hposM heq
      rw [Finset.sum_image hinj]
      have hterm : ∀ t : ℕ, ZMod.stdAddChar (((((3 ^ m) * t : ℕ) : ZMod (3 ^ n)) * ξ))
          = (ZMod.stdAddChar ((3 ^ m : ZMod (3 ^ n)) * ξ)) ^ t := by
        intro t
        have e1 : (((3 ^ m) * t : ℕ) : ZMod (3 ^ n))
            = (3 ^ m : ZMod (3 ^ n)) * (t : ZMod (3 ^ n)) := by push_cast; ring
        rw [e1]
        have e2 : ((3 ^ m : ZMod (3 ^ n)) * (t : ZMod (3 ^ n))) * ξ
            = t • ((3 ^ m : ZMod (3 ^ n)) * ξ) := by
          rw [nsmul_eq_mul]; ring
        rw [e2, AddChar.map_nsmul_eq_pow]
      rw [Finset.sum_congr rfl (fun t _ => hterm t)]
      have hcK : (ZMod.stdAddChar ((3 ^ m : ZMod (3 ^ n)) * ξ)) ^ (3 ^ (n - m)) = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have e3 : (3 ^ (n - m)) • ((3 ^ m : ZMod (3 ^ n)) * ξ) = 0 := by
          rw [nsmul_eq_mul]
          have e4 : (((3 ^ (n - m) : ℕ)) : ZMod (3 ^ n)) * ((3 ^ m : ZMod (3 ^ n)) * ξ)
              = (((3 ^ (n - m)) * (3 ^ m) : ℕ) : ZMod (3 ^ n)) * ξ := by push_cast; ring
          rw [e4]
          have hKM : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by
            rw [← pow_add]; congr 1; omega
          rw [hKM, ZMod.natCast_self, zero_mul]
        rw [e3, AddChar.map_zero_eq_one]
      have hχ1 : ZMod.stdAddChar ((3 ^ m : ZMod (3 ^ n)) * ξ) = 1
          ↔ (3 ^ m : ZMod (3 ^ n)) * ξ = 0 :=
        (ZMod.isPrimitive_stdAddChar (3 ^ n)).zmod_char_eq_one_iff (3 ^ n)
          ((3 ^ m : ZMod (3 ^ n)) * ξ)
      have hiff : ((3 ^ m : ZMod (3 ^ n)) * ξ = 0) ↔ (3 ^ (n - m) ∣ ξ.val) := by
        have e : (3 ^ m : ZMod (3 ^ n)) * ξ
            = (((3 ^ m) * ξ.val : ℕ) : ZMod (3 ^ n)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
          push_cast; ring
        rw [e, ZMod.natCast_eq_zero_iff]
        constructor
        · intro h
          have h2 : 3 ^ m * 3 ^ (n - m) ∣ 3 ^ m * ξ.val := by rw [← hNK]; exact h
          exact (Nat.mul_dvd_mul_iff_left hposM).mp h2
        · intro h
          have h2 : 3 ^ m * 3 ^ (n - m) ∣ 3 ^ m * ξ.val :=
            (Nat.mul_dvd_mul_iff_left hposM).mpr h
          rw [← hNK] at h2
          exact h2
      by_cases hdvd : 3 ^ (n - m) ∣ ξ.val
      · have hc1 : ZMod.stdAddChar ((3 ^ m : ZMod (3 ^ n)) * ξ) = 1 :=
          hχ1.mpr (hiff.mpr hdvd)
        rw [ite_eq_left hdvd, hc1]
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · have hcne : ZMod.stdAddChar ((3 ^ m : ZMod (3 ^ n)) * ξ) ≠ 1 := by
          intro h
          exact hdvd (hiff.mp (hχ1.mp h))
        rw [ite_eq_right hdvd, geom_sum_eq hcne, hcK]
        simp
    -- class sum = shift sum
    have hclass : ∀ Y : ZMod (3 ^ n),
        (∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), g Y')
        = ∑ Z ∈ (Finset.range (3 ^ (n - m))).image
            (fun t => (((3 ^ m) * t : ℕ) : ZMod (3 ^ n))), g (Y + Z) := by
      intro Y
      have hmem : ∀ Z : ZMod (3 ^ n),
          Z ∈ (Finset.range (3 ^ (n - m))).image
              (fun t => (((3 ^ m) * t : ℕ) : ZMod (3 ^ n))) ↔ 3 ^ m ∣ Z.val := by
        intro Z
        constructor
        · intro hZ
          simp only [Finset.mem_image, Finset.mem_range] at hZ
          obtain ⟨t, ht, rfl⟩ := hZ
          rw [ZMod.val_natCast]
          have e : (3 ^ m * t) % (3 ^ n) = 3 ^ m * (t % 3 ^ (n - m)) := by
            conv_lhs => rw [hNK]
            exact Nat.mul_mod_mul_left _ _ _
          rw [e]
          exact ⟨t % 3 ^ (n - m), rfl⟩
        · intro hZ
          obtain ⟨q, hq⟩ := hZ
          have hqK : q < 3 ^ (n - m) := by
            have h1 : 3 ^ m * q < 3 ^ n := by
              rw [← hq]; exact ZMod.val_lt Z
            rw [hNK] at h1
            exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
          apply Finset.mem_image.mpr
          refine ⟨q, Finset.mem_range.mpr hqK, ?_⟩
          apply ZMod.val_injective (3 ^ n)
          rw [ZMod.val_natCast]
          have e : (3 ^ m * q) % (3 ^ n) = 3 ^ m * q := by
            apply Nat.mod_eq_of_lt
            rw [← hq]; exact ZMod.val_lt Z
          rw [e, hq]
      apply Finset.sum_bij (fun Y' _ => Y' - Y)
      · intro Y' hY'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY'
        apply (hmem _).mpr
        have h1 : ((Y' - Y).val + Y.val) % (3 ^ n) = Y'.val := by
          rw [← ZMod.val_add, sub_add_cancel]
        have hmod : ((Y' - Y).val + Y.val) ≡ Y'.val [MOD 3 ^ m] := by
          have h2 : ((Y' - Y).val + Y.val) % (3 ^ n) % (3 ^ m) = Y'.val % (3 ^ m) := by
            rw [h1]
          rwa [Nat.mod_mod_of_dvd _ hMN] at h2
        have h3 : ((Y' - Y).val + Y.val) ≡ Y.val [MOD 3 ^ m] := hmod.trans hY'
        have h4 : (Y' - Y).val ≡ 0 [MOD 3 ^ m] := by
          apply Nat.ModEq.add_right_cancel' Y.val
          rw [zero_add]
          exact h3
        have hr : (Y' - Y).val % 3 ^ m = 0 := by
          have h5 : (Y' - Y).val % 3 ^ m = 0 % 3 ^ m := h4
          rw [Nat.zero_mod] at h5
          exact h5
        exact Nat.dvd_of_mod_eq_zero hr
      · intro Y₁ _ Y₂ _ h
        have h2 := congrArg (· + Y) h
        simpa using h2
      · intro Z hZ
        refine ⟨Y + Z, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hZdiv : 3 ^ m ∣ Z.val := (hmem Z).mp hZ
          obtain ⟨q, hq⟩ := hZdiv
          have e1 : (Y + Z).val % 3 ^ m = (Y.val + Z.val) % 3 ^ m := by
            rw [ZMod.val_add]
            exact Nat.mod_mod_of_dvd _ hMN
          rw [e1, hq]
          exact Nat.add_mul_mod_self_left _ _ _
        · simp
      · intro Y' _
        have h2 : Y + (Y' - Y) = Y' := by rw [add_comm, sub_add_cancel]
        rw [h2]
    -- now the dft computation
    -- inner sum over Y for fixed Z
    have hinner : ∀ Z : ZMod (3 ^ n),
        (∑ Y : ZMod (3 ^ n), ZMod.stdAddChar (-(Y * ξ)) * g (Y + Z))
        = ZMod.stdAddChar (Z * ξ) * ZMod.dft g ξ := by
      intro Z
      have hterm2 : ∀ Y' : ZMod (3 ^ n), ZMod.stdAddChar (-((Y' - Z) * ξ))
          = ZMod.stdAddChar (-(Y' * ξ)) * ZMod.stdAddChar (Z * ξ) := by
        intro Y'
        have he : -((Y' - Z) * ξ) = -(Y' * ξ) + Z * ξ := by ring
        rw [he, AddChar.map_add_eq_mul]
      have hswap : (∑ Y : ZMod (3 ^ n), ZMod.stdAddChar (-(Y * ξ)) * g (Y + Z))
          = ∑ Y' : ZMod (3 ^ n), ZMod.stdAddChar (-((Y' - Z) * ξ)) * g Y' := by
        apply Fintype.sum_equiv (Equiv.addRight Z)
        intro Y
        show ZMod.stdAddChar (-(Y * ξ)) * g (Y + Z)
          = ZMod.stdAddChar (-(((Y + Z) - Z) * ξ)) * g (Y + Z)
        rw [add_sub_cancel_right]
      rw [hswap]
      rw [Finset.sum_congr rfl (fun Y' _ => by rw [hterm2 Y'])]
      rw [ZMod.dft_apply]
      simp only [smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y' _
      ring
    -- assemble
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl (fun Y _ => by rw [hclass Y])]
    have hstep : (∑ Y : ZMod (3 ^ n), ZMod.stdAddChar (-(Y * ξ))
          * ((1/3:ℂ)^(n-m) * ∑ Z ∈ (Finset.range (3 ^ (n - m))).image
            (fun t => (((3 ^ m) * t : ℕ) : ZMod (3 ^ n))), g (Y + Z)))
        = (1/3:ℂ)^(n-m) * ∑ Y : ZMod (3 ^ n), ∑ Z ∈ (Finset.range (3 ^ (n - m))).image
            (fun t => (((3 ^ m) * t : ℕ) : ZMod (3 ^ n))),
            ZMod.stdAddChar (-(Y * ξ)) * g (Y + Z) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro Z _
      ring
    rw [hstep, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun Z _ => hinner Z)]
    rw [← Finset.sum_mul, hsub]
    by_cases hdvd : 3 ^ (n - m) ∣ ξ.val
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      have hK : (1/3:ℂ)^(n-m) * ((3 ^ (n - m) : ℕ) : ℂ) = 1 := by
        push_cast
        rw [← mul_pow]
        simp
      rw [← mul_assoc, hK, one_mul]
    · rw [ite_eq_right hdvd, ite_eq_right hdvd]
      simp
  have hdftH : ∀ ξ : ZMod (3 ^ n),
      ZMod.dft (fun Y => g Y - (1 / 3 : ℂ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          g Y') ξ
        = if (3 ^ (n - m) ∣ ξ.val) then 0 else ZMod.dft g ξ := by
    intro ξ
    have h1 : ZMod.dft (fun Y => g Y - (1 / 3 : ℂ) ^ (n - m) *
          ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
            g Y') ξ
        = ZMod.dft g ξ - ZMod.dft (fun Y => (1 / 3 : ℂ) ^ (n - m) *
          ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
            g Y') ξ :=
      congrFun (map_sub (ZMod.dft) g (fun Y => (1 / 3 : ℂ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          g Y')) ξ
    rw [h1, hdftAvg ξ]
    by_cases hdvd : 3 ^ (n - m) ∣ ξ.val
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      exact sub_self _
    · rw [ite_eq_right hdvd, ite_eq_right hdvd]
      exact sub_zero _
  have hpar := hparseval (fun Y => g Y - (1 / 3 : ℂ) ^ (n - m) *
    ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
      g Y')
  have hLHS : (∑ ξ : ZMod (3 ^ n),
        ‖ZMod.dft (fun Y => g Y - (1 / 3 : ℂ) ^ (n - m) *
          ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
            g Y') ξ‖ ^ 2)
      = ∑ ξ ∈ Finset.univ.filter
          (fun ξ : ZMod (3 ^ n) => ¬ (3 ^ (n - m) ∣ ξ.val)),
        ‖ZMod.dft g ξ‖ ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [hdftH ξ]
    by_cases hdvd : 3 ^ (n - m) ∣ ξ.val
    · rw [ite_eq_left hdvd, ite_eq_right (not_not.mpr hdvd)]
      simp
    · rw [ite_eq_right hdvd, ite_eq_left hdvd]
  rw [← hpar]
  exact hLHS


/-- Corollary 6.3: the low-part residues are distinct on the good set. -/
-- The paper's Corollary 6.3 assumes C_A sufficiently large; the all-C form is
-- stronger than the paper and the size estimate fails for small C (all-ones run),
-- so the hypothesis matches the paper.
theorem syracVal_prefix_injective {C : ℝ} (hC : 10 ≤ C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k l : ℕ, k + 1 ≤ n →
      (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2)
        - (99 / 100) * C ^ 2 * Real.log n →
      ∀ a b : List ℕ, a.length = n → b.length = n →
        (∀ x ∈ a, 1 ≤ x) → (∀ x ∈ b, 1 ≤ x) →
        goodPrefix C n k a → goodPrefix C n k b →
        (a.take (k + 1)).sum = l → (b.take (k + 1)).sum = l →
        syracVal (a.take (k + 1)) n = syracVal (b.take (k + 1)) n →
        a.take (k + 1) = b.take (k + 1) := by
  refine ⟨2, ?_⟩
  intro n hn k l hk hl a b ha hb hposa hposb hgpa hgpb hsa hsb hval
  -- Key lemma: the offset of a good prefix is < 3^n as a natural.
  -- The bound needs C ≥ 10: for small C the all-ones run defeats it.
  have hkey : ∀ p : List ℕ, p.length = k + 1 → (∀ x ∈ p, 1 ≤ x) → p.sum = l →
      (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k + 1 →
        |(intervalSum p (i + 1) j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))|
          ≤ C * (Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) + Real.log n)) →
      offsetNum p.reverse < 3 ^ n := by
    intro p hp hpos hsum hgood
    -- numeric facts (pieces 1-2)
    have hlog2 : (69/100 : ℝ) < Real.log 2 ∧ Real.log 2 < (70/100 : ℝ) := by
      have h := Real.abs_log_sub_add_sum_range_le (x := (1/2 : ℝ)) (by norm_num) 10
      have hsum10 : (∑ i ∈ Finset.range 10, (1/2 : ℝ) ^ (i + 1) / (↑i + 1)) = 44711/64512 := by
        norm_num [Finset.sum_range_succ]
      have hlog : Real.log (1 - (1/2 : ℝ)) = -Real.log 2 := by
        rw [show (1 - (1/2:ℝ)) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hsum10, hlog] at h
      norm_num at h
      have h' := abs_le.mp h
      constructor <;> linarith [h'.1, h'.2]
    have h43 : (1/4 : ℝ) ≤ Real.log (4/3) := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℕ) ≤ n by omega)
    have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : (0:ℝ) ≤ Real.log n := Real.log_nonneg hn1
    have hC0 : (0:ℝ) ≤ C := by linarith
    have hl2pos : (0:ℝ) < Real.log 2 := lt_trans (by norm_num) hlog2.1
    have hl2ne : Real.log 2 ≠ 0 := ne_of_gt hl2pos
    have h43pos : (0:ℝ) < Real.log (4/3) := lt_of_lt_of_le (by norm_num) h43
    -- reindex (4a)
    have hrev : offsetNum p.reverse = ∑ t ∈ Finset.range (k+1), 3^t * 2^(l - (p.take (t+1)).sum) := by
      unfold offsetNum
      rw [List.length_reverse, hp, List.sum_reverse, hsum]
      rw [← Finset.sum_range_reflect (fun t => 3^t * 2^(l - (p.take (t+1)).sum)) (k+1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      have hidx : k + 1 - 1 - i = k - i := by omega
      have hdrop : (p.reverse.drop i).sum = (p.take (k - i + 1)).sum := by
        rw [List.drop_reverse, List.sum_reverse, hp, show k + 1 - i = k - i + 1 by omega]
      rw [hdrop, hidx]
    -- partial sums (4b)
    have hs : ∀ t : ℕ, t ≤ k →
        (2*(t:ℝ) + 1 - C * (Real.sqrt ((t:ℝ) * Real.log n) + Real.log n))
          ≤ ((p.take (t+1)).sum : ℝ) := by
      intro t ht
      obtain ⟨x, r, rfl⟩ : ∃ x r, p = x :: r := by
        cases p with
        | nil => simp at hp
        | cons x r => exact ⟨x, r, rfl⟩
      have hx : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hpos x (by simp)
      by_cases ht0 : t = 0
      · subst ht0
        have htake : ((x :: r).take 1).sum = x := rfl
        rw [htake]
        have hCL : (0:ℝ) ≤ C * Real.log n := mul_nonneg hC0 hL
        simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, zero_add]
        linarith [hCL, hx]
      · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
        have htake : ((x :: r).take (t+1)).sum = x + (r.take t).sum := rfl
        rw [htake, Nat.cast_add]
        have hI : intervalSum (x :: r) 2 (t+1) = (r.take t).sum := by
          have h1 : (x :: r).drop (2 - 1) = r := rfl
          unfold intervalSum
          rw [show t + 1 - 2 + 1 = t by omega, h1]
        have hg := hgood 1 (t+1) le_rfl (by omega : 1 < t+1) (by omega : t+1 ≤ k+1)
        rw [hI] at hg
        simp only [Nat.cast_add, Nat.cast_one] at hg
        have hcast : ((t:ℝ) + 1 - 1) = (t:ℝ) := by ring
        rw [hcast] at hg
        have habs := abs_le.mp hg
        have hsum2 : (2*(t:ℝ) - C * (Real.sqrt ((t:ℝ) * Real.log n) + Real.log n))
            ≤ ((r.take t).sum : ℝ) := by linarith [habs.1]
        linarith [hsum2]
    have hsleN : ∀ t : ℕ, t ≤ k → (p.take (t+1)).sum ≤ l := by
      intro t ht
      have h := List.take_append_drop (t+1) p
      have hsum2 : (p.take (t+1)).sum + (p.drop (t+1)).sum = p.sum := by
        rw [← List.sum_append, h]
      rw [hsum] at hsum2
      omega
    -- log form of the perfect-square bound (piece 3, inner step)
    have hper : ∀ t : ℕ,
        (t:ℝ) * Real.log (3/4) + C * Real.sqrt ((t:ℝ) * Real.log n) * Real.log 2
          ≤ (C^2/2) * Real.log n := by
      intro t
      set a43 := Real.log (4/3) with ha43
      set l2 := Real.log 2 with hl2
      have hconst : l2^2 / (4 * a43) ≤ 1/2 := by
        have h1 : l2^2 ≤ (70/100)^2 := pow_le_pow_left₀ hl2pos.le hlog2.2.le 2
        have h2 : (0:ℝ) < 4 * a43 := by positivity
        rw [div_le_iff₀ h2]
        nlinarith [h1, h43]
      have hsq : 0 ≤ (2 * a43 * Real.sqrt (t:ℝ) - C * l2 * Real.sqrt (Real.log n)) ^ 2 :=
        sq_nonneg _
      have e1 : (2 * a43 * Real.sqrt (t:ℝ)) ^ 2 = 4 * a43^2 * (t:ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (t:ℝ))]
        ring
      have e2 : (C * l2 * Real.sqrt (Real.log n)) ^ 2 = C^2 * l2^2 * Real.log n := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL]
      have e3 : (2 * a43 * Real.sqrt (t:ℝ)) * (C * l2 * Real.sqrt (Real.log n))
          = 2 * a43 * C * l2 * Real.sqrt ((t:ℝ) * Real.log n) := by
        have h : Real.sqrt (t:ℝ) * Real.sqrt (Real.log n)
            = Real.sqrt ((t:ℝ) * Real.log n) :=
          (Real.sqrt_mul (by positivity : (0:ℝ) ≤ (t:ℝ)) (Real.log n)).symm
        calc (2 * a43 * Real.sqrt (t:ℝ)) * (C * l2 * Real.sqrt (Real.log n))
            = 2 * a43 * C * l2 * (Real.sqrt (t:ℝ) * Real.sqrt (Real.log n)) := by ring
          _ = 2 * a43 * C * l2 * Real.sqrt ((t:ℝ) * Real.log n) := by rw [h]
      rw [sub_sq, e1, e2] at hsq
      have hkey : C * l2 * Real.sqrt ((t:ℝ) * Real.log n)
          ≤ a43 * (t:ℝ) + (C^2/2) * Real.log n := by
        have h4 : C^2 * l2^2 * Real.log n / (4 * a43) ≤ (C^2/2) * Real.log n := by
          have hCL : (0:ℝ) ≤ C^2 * Real.log n := by positivity
          calc C^2 * l2^2 * Real.log n / (4 * a43)
              = (l2^2 / (4 * a43)) * (C^2 * Real.log n) := by ring
            _ ≤ (1/2) * (C^2 * Real.log n) :=
                mul_le_mul_of_nonneg_right hconst hCL
            _ = (C^2/2) * Real.log n := by ring
        have h5 : C * l2 * Real.sqrt ((t:ℝ) * Real.log n)
            ≤ a43 * (t:ℝ) + C^2 * l2^2 * Real.log n / (4 * a43) := by
          have h43ne : a43 ≠ 0 := ne_of_gt h43pos
          have hpos2 : (0:ℝ) < 4 * a43 := by positivity
          refine le_of_mul_le_mul_right ?_ hpos2
          have hsq2 : 4 * a43 * (C * l2 * Real.sqrt ((t:ℝ) * Real.log n))
              ≤ 4 * a43 * (a43 * (t:ℝ)) + C^2 * l2^2 * Real.log n := by
            nlinarith [hsq, e3]
          calc (C * l2 * Real.sqrt ((t:ℝ) * Real.log n)) * (4 * a43)
              = 4 * a43 * (C * l2 * Real.sqrt ((t:ℝ) * Real.log n)) := by ring
            _ ≤ 4 * a43 * (a43 * (t:ℝ)) + C^2 * l2^2 * Real.log n := hsq2
            _ = (a43 * (t:ℝ) + C^2 * l2^2 * Real.log n / (4 * a43)) * (4 * a43) := by
                field_simp
        exact le_trans h5 (by linarith [h4])
      have h34 : Real.log (3/4) = -a43 := by
        rw [ha43, Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by norm_num) (by norm_num)]
        ring
      rw [h34]
      have hmul : C * Real.sqrt ((t:ℝ) * Real.log n) * l2
          = C * l2 * Real.sqrt ((t:ℝ) * Real.log n) := by ring
      rw [hmul]
      linarith [hkey]
    -- 2^l bound from the l-range hypothesis
    have h2l : (2:ℝ)^l ≤ (3:ℝ)^n * (n:ℝ)^(-(99/100)*C^2*Real.log 2) := by
      have hmul : (l:ℝ) * Real.log 2
          ≤ (n:ℝ) * Real.log 3 - (99/100)*C^2*Real.log n*Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hl hl2pos.le
        have h2 : ((n:ℝ)*(Real.log 3/Real.log 2) - (99/100)*C^2*Real.log n) * Real.log 2
            = (n:ℝ)*Real.log 3 - (99/100)*C^2*Real.log n*Real.log 2 := by
          field_simp
        rwa [h2] at h1
      have hexp : (2:ℝ)^l = Real.exp ((l:ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      have h3n : (3:ℝ)^n = Real.exp ((n:ℝ) * Real.log 3) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 3)]
      have hnpow : (n:ℝ)^(-(99/100)*C^2*Real.log 2)
          = Real.exp (-(99/100)*C^2*Real.log n*Real.log 2) := by
        rw [Real.rpow_def_of_pos hn0]
        congr 1
        ring
      rw [hexp, h3n, hnpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hmul]
    -- per-term bound
    have hterm : ∀ t : ℕ, t ≤ k →
        ((3^t * 2^(l - (p.take (t+1)).sum) : ℕ) : ℝ)
          ≤ (1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2) := by
      intro t ht
      have hst : ((p.take (t+1)).sum : ℝ) ≤ (l:ℝ) := by exact_mod_cast hsleN t ht
      have hcast : (((l - (p.take (t+1)).sum : ℕ)) : ℝ) = (l:ℝ) - ((p.take (t+1)).sum : ℝ) :=
        Nat.cast_sub (hsleN t ht)
      have hLHS : ((3^t * 2^(l - (p.take (t+1)).sum) : ℕ) : ℝ)
          = (3:ℝ)^t * (2:ℝ)^((l:ℝ) - ((p.take (t+1)).sum : ℝ)) := by
        have e1 : ((3^t * 2^(l - (p.take (t+1)).sum) : ℕ) : ℝ)
            = (3:ℝ)^t * (2:ℝ)^(((l - (p.take (t+1)).sum : ℕ)) : ℝ) := by
          push_cast
          rw [Real.rpow_natCast]
        rw [e1, hcast]
      have hpos1 : (0:ℝ) < (3:ℝ)^t * (2:ℝ)^((l:ℝ) - ((p.take (t+1)).sum : ℝ)) := by positivity
      have hpos2 : (0:ℝ) < (1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2) := by positivity
      rw [hLHS, ← Real.log_le_log_iff hpos1 hpos2]
      have hlogL : Real.log ((3:ℝ)^t * (2:ℝ)^((l:ℝ) - ((p.take (t+1)).sum : ℝ)))
          = (t:ℝ) * Real.log 3 + ((l:ℝ) - ((p.take (t+1)).sum : ℝ)) * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_rpow (by norm_num : (0:ℝ) < 2)]
      have hlogR : Real.log ((1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2))
          = -Real.log 2 + (l:ℝ) * Real.log 2 + (C*Real.log 2 + C^2/2) * Real.log n := by
        have h12 : Real.log ((1/2 : ℝ)) = -Real.log 2 := by
          rw [show ((1/2 : ℝ)) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), h12,
          Real.log_pow, Real.log_rpow hn0]
      rw [hlogL, hlogR]
      have h34 : Real.log 3 - 2 * Real.log 2 = Real.log (3/4) := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num,
          Real.log_pow]
        ring
      have hsbound : ((l:ℝ) - ((p.take (t+1)).sum : ℝ)) * Real.log 2
          ≤ ((l:ℝ) - (2*(t:ℝ) + 1) + C * (Real.sqrt ((t:ℝ) * Real.log n) + Real.log n))
            * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl2pos.le
        have := hs t ht
        linarith
      have hper' := hper t
      nlinarith [hsbound, hper', h34, hl2pos]
    -- assembly
    have hsumR : ((offsetNum p.reverse : ℕ) : ℝ)
        ≤ (1/2) * (3:ℝ)^n * (n:ℝ)^(1 + (70/100)*C + C^2/2 - (68/100)*C^2) := by
      rw [hrev, Nat.cast_sum]
      calc (∑ t ∈ Finset.range (k+1), ((3^t * 2^(l - (p.take (t+1)).sum) : ℕ) : ℝ))
          ≤ ∑ t ∈ Finset.range (k+1), (1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2) := by
            apply Finset.sum_le_sum
            intro t ht'
            have ht'' : t ≤ k := by
              have := Finset.mem_range.mp ht'
              omega
            exact hterm t ht''
        _ = ((k+1 : ℕ) : ℝ) * ((1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n:ℝ) * ((1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hk
        _ ≤ (1/2) * ((3:ℝ)^n * (n:ℝ)^(-(99/100)*C^2*Real.log 2))
              * (n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ) := by
            have h2l' : (2:ℝ)^l ≤ (3:ℝ)^n * (n:ℝ)^(-(99/100)*C^2*Real.log 2) := h2l
            have hnn : (0:ℝ) ≤ (n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ) := by positivity
            calc (n:ℝ) * ((1/2) * (2:ℝ)^l * (n:ℝ)^(C*Real.log 2 + C^2/2))
                = (1/2) * ((2:ℝ)^l * ((n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ))) := by ring
              _ ≤ (1/2) * (((3:ℝ)^n * (n:ℝ)^(-(99/100)*C^2*Real.log 2))
                    * ((n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ))) := by
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  exact mul_le_mul_of_nonneg_right h2l' hnn
              _ = (1/2) * ((3:ℝ)^n * (n:ℝ)^(-(99/100)*C^2*Real.log 2))
                    * (n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ) := by ring
        _ ≤ (1/2) * (3:ℝ)^n * (n:ℝ)^(1 + (70/100)*C + C^2/2 - (68/100)*C^2) := by
            have hnp1 : (n:ℝ)^(C*Real.log 2 + C^2/2) ≤ (n:ℝ)^((70/100)*C + C^2/2) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by
                have hle : C * Real.log 2 ≤ (70/100) * C := by
                  rw [mul_comm C (Real.log 2)]
                  exact mul_le_mul_of_nonneg_right hlog2.2.le hC0
                linarith)
            have hnp2 : (n:ℝ)^(-(99/100)*C^2*Real.log 2) ≤ (n:ℝ)^(-(68/100)*C^2) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by
                have h6831 : (68/100:ℝ) ≤ (99/100) * Real.log 2 := by
                  have hle : (99/100:ℝ) * (69/100) ≤ (99/100) * Real.log 2 :=
                    mul_le_mul_of_nonneg_left hlog2.1.le (by norm_num)
                  have hnum : (68/100:ℝ) ≤ (99/100) * (69/100) := by norm_num
                  exact le_trans hnum hle
                have hC2 : (0:ℝ) ≤ C^2 := by positivity
                have hle2 : (68/100)*C^2 ≤ (99/100)*C^2*Real.log 2 := by
                  calc (68/100)*C^2 = (68/100) * C^2 := by ring
                    _ ≤ ((99/100)*Real.log 2) * C^2 :=
                        mul_le_mul_of_nonneg_right h6831 hC2
                    _ = (99/100)*C^2*Real.log 2 := by ring
                linarith)
            have hAB : (n:ℝ)^(-(99/100)*C^2*Real.log 2) * (n:ℝ)^(C*Real.log 2 + C^2/2)
                ≤ (n:ℝ)^(-(68/100)*C^2) * (n:ℝ)^((70/100)*C + C^2/2) :=
              mul_le_mul hnp2 hnp1 (by positivity) (by positivity)
            have hABn := mul_le_mul_of_nonneg_right hAB (show (0:ℝ) ≤ (n:ℝ) by positivity)
            have hfin2 := mul_le_mul_of_nonneg_left hABn
              (show (0:ℝ) ≤ (1/2) * (3:ℝ)^n by positivity)
            have hexp_eq : (-(68/100)*C^2) + ((70/100)*C + C^2/2) + 1
                = 1 + (70/100)*C + C^2/2 - (68/100)*C^2 := by ring
            calc (1/2) * ((3:ℝ)^n * (n:ℝ)^(-(99/100)*C^2*Real.log 2))
                  * (n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ)
                = (1/2) * (3:ℝ)^n * ((n:ℝ)^(-(99/100)*C^2*Real.log 2)
                    * (n:ℝ)^(C*Real.log 2 + C^2/2) * (n:ℝ)) := by ring
              _ ≤ (1/2) * (3:ℝ)^n * ((n:ℝ)^(-(68/100)*C^2)
                    * (n:ℝ)^((70/100)*C + C^2/2) * (n:ℝ)) := hfin2
              _ = (1/2) * (3:ℝ)^n * (n:ℝ)^(1 + (70/100)*C + C^2/2 - (68/100)*C^2) := by
                  nth_rewrite 3 [← Real.rpow_one (n:ℝ)]
                  rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, hexp_eq]
    have hfin : ((offsetNum p.reverse : ℕ) : ℝ) < ((3 ^ n : ℕ) : ℝ) := by
      have hexp : (1:ℝ) + (70/100)*C + C^2/2 - (68/100)*C^2 ≤ -10 := by
        have hfac : (0:ℝ) ≤ (C - 10) * ((18/100)*C + 11/10) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith [hfac]
      have hnpow : (n:ℝ)^(1 + (70/100)*C + C^2/2 - (68/100)*C^2) ≤ (n:ℝ)^(-10:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp
      have hnpow1 : (n:ℝ)^(-10:ℝ) ≤ 1 := by
        have hle := Real.rpow_le_rpow_of_exponent_le hn1 (show (-10:ℝ) ≤ 0 by norm_num)
        simpa using hle
      have h3n : (0:ℝ) < (3:ℝ)^n := by positivity
      calc ((offsetNum p.reverse : ℕ) : ℝ)
          ≤ (1/2) * (3:ℝ)^n * (n:ℝ)^(1 + (70/100)*C + C^2/2 - (68/100)*C^2) := hsumR
        _ ≤ (1/2) * (3:ℝ)^n * 1 := by
            exact mul_le_mul_of_nonneg_left (le_trans hnpow hnpow1) (by positivity)
        _ < (3:ℝ)^n := by
            rw [mul_one]
            linarith [h3n]
        _ = ((3 ^ n : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hfin
  -- prefix locality of interval sums
  have hloc : ∀ (u : List ℕ) (i j : ℕ), i < j → j ≤ k + 1 →
      intervalSum u (i + 1) j = intervalSum (u.take (k + 1)) (i + 1) j := by
    intro u i j hij hj
    have e1 : i + 1 - 1 = i := by omega
    have e2 : j - (i + 1) + 1 = j - i := by omega
    unfold intervalSum
    rw [e1, e2, List.drop_take]
    rw [List.take_take, show min (j - i) (k + 1 - i) = j - i by omega]
  -- transfer goodPrefix to the prefixes
  have hgoodp : goodPrefix C n k (a.take (k + 1)) := by
    intro i j hi hij hj
    have h := hgpa i j hi hij hj
    rwa [hloc a i j hij hj] at h
  have hgoodq : goodPrefix C n k (b.take (k + 1)) := by
    intro i j hi hij hj
    have h := hgpb i j hi hij hj
    rwa [hloc b i j hij hj] at h
  -- prefix facts
  have hp : (a.take (k + 1)).length = k + 1 := by
    rw [List.length_take_of_le]
    omega
  have hq : (b.take (k + 1)).length = k + 1 := by
    rw [List.length_take_of_le]
    omega
  have hposp : ∀ x ∈ a.take (k + 1), 1 ≤ x :=
    fun x hx => hposa x (List.mem_of_mem_take hx)
  have hposq : ∀ x ∈ b.take (k + 1), 1 ≤ x :=
    fun x hx => hposb x (List.mem_of_mem_take hx)
  -- key lemma on both prefixes
  have hbound_p : offsetNum (a.take (k + 1)).reverse < 3 ^ n :=
    hkey _ hp hposp hsa hgoodp
  have hbound_q : offsetNum (b.take (k + 1)).reverse < 3 ^ n :=
    hkey _ hq hposq hsb hgoodq
  -- multiply syracVal equality by 2^l
  have e1 : (2 : ZMod (3 ^ n))^l * syracVal (a.take (k + 1)) n
      = (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)) := by
    show (2 : ZMod (3 ^ n))^l *
        ((offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)) * (invTwo n)^(a.take (k + 1)).sum)
      = (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n))
    rw [hsa]
    calc (2 : ZMod (3 ^ n))^l *
          ((offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)) * (invTwo n)^l)
        = (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)) *
            ((2 : ZMod (3 ^ n)) * invTwo n)^l := by
          rw [mul_pow]; ring
      _ = (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)) *
            (1 : ZMod (3 ^ n))^l := by rw [two_mul_invTwo]
      _ = (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)) := by simp
  have e2 : (2 : ZMod (3 ^ n))^l * syracVal (b.take (k + 1)) n
      = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) := by
    show (2 : ZMod (3 ^ n))^l *
        ((offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) * (invTwo n)^(b.take (k + 1)).sum)
      = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n))
    rw [hsb]
    calc (2 : ZMod (3 ^ n))^l *
          ((offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) * (invTwo n)^l)
        = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) *
            ((2 : ZMod (3 ^ n)) * invTwo n)^l := by
          rw [mul_pow]; ring
      _ = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) *
            (1 : ZMod (3 ^ n))^l := by rw [two_mul_invTwo]
      _ = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) := by simp
  have hcast : (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n))
      = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)) := by
    rw [← e1, ← e2, hval]
  have hoff : offsetNum (a.take (k + 1)).reverse
      = offsetNum (b.take (k + 1)).reverse := by
    have h1 : (offsetNum (a.take (k + 1)).reverse : ZMod (3 ^ n)).val
        = (offsetNum (b.take (k + 1)).reverse : ZMod (3 ^ n)).val := by rw [hcast]
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1
    rw [Nat.mod_eq_of_lt hbound_p, Nat.mod_eq_of_lt hbound_q] at h1
    exact h1
  -- syrOffset equality via affVal_eq
  have hsyr : syrOffset (a.take (k + 1)).reverse
      = syrOffset (b.take (k + 1)).reverse := by
    have h2p : (2:ℚ)^l * syrOffset (a.take (k + 1)).reverse
        = (offsetNum (a.take (k + 1)).reverse : ℚ) := by
      have hh := affVal_eq (a.take (k + 1)).reverse 0
      rw [List.sum_reverse, hsa] at hh
      rw [show affVal (a.take (k + 1)).reverse 0
          = syrOffset (a.take (k + 1)).reverse from by unfold affVal; simp] at hh
      simpa using hh
    have h2q : (2:ℚ)^l * syrOffset (b.take (k + 1)).reverse
        = (offsetNum (b.take (k + 1)).reverse : ℚ) := by
      have hh := affVal_eq (b.take (k + 1)).reverse 0
      rw [List.sum_reverse, hsb] at hh
      rw [show affVal (b.take (k + 1)).reverse 0
          = syrOffset (b.take (k + 1)).reverse from by unfold affVal; simp] at hh
      simpa using hh
    have hne : (2:ℚ)^l ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (by rw [h2p, h2q, hoff])
  -- apply Lemma 6.2 to the reversed prefixes
  have hrev_eq : (a.take (k + 1)).reverse = (b.take (k + 1)).reverse :=
    syrOffset_injective (n := k + 1) (a.take (k + 1)).reverse (b.take (k + 1)).reverse
      (by rw [List.length_reverse, hp])
      (by rw [List.length_reverse, hq])
      (by intro x hx; rw [List.mem_reverse] at hx; exact hposp x hx)
      (by intro x hx; rw [List.mem_reverse] at hx; exact hposq x hx)
      hsyr
  exact List.reverse_injective hrev_eq

/-- Collision (Rényi-2) bound for the low part: the squared probabilities
sum to at most `2^-l`, since at most one good prefix hits each residue. -/
-- As with `syracVal_prefix_injective` above, the paper's Corollary 6.3 assumes
-- C_A sufficiently large; the hypothesis matches the paper (see the comment there).
theorem collision_bound {C : ℝ} (hC : 10 ≤ C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k l : ℕ, k + 1 ≤ n →
      (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2)
        - (99 / 100) * C ^ 2 * Real.log n →
      ∑ Y : ZMod (3 ^ n), (lowProb n k l C Y) ^ 2 ≤ (1 / 2 : ℝ) ^ l := by
  obtain ⟨N₀, hN₀⟩ := syracVal_prefix_injective hC
  refine ⟨N₀, ?_⟩
  intro n hn k l hk hl
  have hQ : ∀ k : ℕ, Summable (fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) ∧
        (∑' b : List ℕ, (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)) = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · apply summable_of_ne_finset_zero (s := {[]})
        intro b hb
        simp only [Finset.mem_singleton] at hb
        by_cases hbl : b.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hbl) hb
        · simp [hbl]
      · rw [tsum_eq_single []]
        · simp
        · intro b hb
          by_cases hbl : b.length = 0
          · exact absurd (List.length_eq_zero_iff.mp hbl) hb
          · simp [hbl]
    | succ k ih =>
      have hsumG : Summable (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
          (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) := by
        apply summable_mul_of_summable_norm
          (f := fun x : ℕ => (1 / 2 : ℝ) ^ x)
          (g := fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)
        · have heq : (fun x : ℕ => ‖(1 / 2 : ℝ) ^ x‖) = (fun x : ℕ => (1 / 2 : ℝ) ^ x) := by
            funext x
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [heq]
          exact summable_geometric_two
        · have heq : (fun b : List ℕ => ‖if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0‖)
              = (fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) := by
            funext b
            by_cases hb : b.length = k
            · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · rw [ite_eq_right hb, norm_zero]
          rw [heq]
          exact ih.1
      have hi : Function.Injective
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro ⟨p, hp⟩ ⟨q, hq⟩ h
        dsimp only at h
        injection h with h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
      have hf : Function.support (fun a : List ℕ => if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) ⊆
          Set.range (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro a ha
        have hne : (if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
        by_cases hlen : a.length = k + 1
        · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
            cases a with
            | nil => simp at hlen
            | cons x b => exact ⟨x, b, rfl⟩
          have hb : b.length = k := by
            have h2 : (x :: b).length = k + 1 := hlen
            simpa using h2
          have hGne : (1 / 2 : ℝ) ^ x *
              (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) ≠ 0 := by
            rw [ite_eq_left hb]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
          exact ⟨⟨(x, b), hGne⟩, rfl⟩
        · exact absurd (ite_eq_right hlen) hne
      have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)),
          (if ((fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).length = k + 1
            then (1 / 2 : ℝ) ^ ((fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).sum else 0)
          = (1 / 2 : ℝ) ^ x.1.1 *
            (if x.1.2.length = k then (1 / 2 : ℝ) ^ x.1.2.sum else 0) := by
        intro ⟨p, hp⟩
        have hpne : (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0) ≠ 0 := hp
        have hplen : p.2.length = k := by
          by_contra hcon
          apply hpne
          rw [ite_eq_right hcon, mul_zero]
        show (if (p.1 :: p.2).length = k + 1 then (1 / 2 : ℝ) ^ (p.1 :: p.2).sum else 0) =
          (1 / 2 : ℝ) ^ p.1 * (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)
        rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.sum_cons, pow_add]
      have hval : (∑' a : List ℕ, (if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0))
          = ∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) :=
        tsum_eq_tsum_of_ne_zero_bij
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg
      have hsumF : Summable (fun a : List ℕ => if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) := by
        obtain ⟨s, hs⟩ := hsumG
        exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
      have hprod : (∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0))) = 2 * 2 ^ k := by
        have htsum : (∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
              (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)))
            = (∑' x : ℕ, (1 / 2 : ℝ) ^ x) *
              (∑' b : List ℕ, (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)) :=
          (Summable.tsum_mul_tsum summable_geometric_two ih.1 hsumG).symm
        rw [htsum, tsum_geometric_two, ih.2]
      refine ⟨hsumF, ?_⟩
      rw [hval, hprod, pow_succ]
      ring

  have hsum_map : ∀ b : List ℕ, (b.map (·+1)).sum = b.sum + b.length := by
    intro b
    induction b with
    | nil => simp
    | cons x b ih =>
      show (x + 1) + (b.map (·+1)).sum = (x + b.sum) + (b.length + 1)
      rw [ih]
      omega
  have hmap_inv : ∀ b : List ℕ, (b.map (·+1)).map (·-1) = b := by
    intro b
    induction b with
    | nil => rfl
    | cons x b ih => simp only [List.map_cons, Nat.add_sub_cancel, ih]
  have hmap_pos : ∀ a : List ℕ, (∀ x ∈ a, 1 ≤ x) → (a.map (·-1)).map (·+1) = a := by
    intro a
    induction a with
    | nil => intro _; rfl
    | cons x a ih =>
      intro ha
      have hx : 1 ≤ x := ha x (by simp)
      have ha' : ∀ y ∈ a, 1 ≤ y := fun y hy => ha y (by simp [hy])
      simp only [List.map_cons, Nat.sub_add_cancel hx, ih ha']
  have hP : ∀ m : ℕ, Summable (fun a : List ℕ => if a.length = m ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) ∧
      (∑' a : List ℕ, (if a.length = m ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0)) = 1 := by
      intro m
      have hsumG : Summable (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) := by
        apply Summable.mul_left
        exact (hQ m).1
      have hvalG : (∑' b : List ℕ, ((1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0))) = 1 := by
        rw [tsum_mul_left, (hQ m).2, ← mul_pow]
        norm_num
      have hi : Function.Injective (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) := by
        intro ⟨b, hb⟩ ⟨c, hc⟩ h
        dsimp only at h
        have hbc : b = c := by
          have h1 := congrArg (List.map (·-1)) h
          rwa [hmap_inv, hmap_inv] at h1
        exact Subtype.ext hbc
      have hf : Function.support (fun a : List ℕ => if a.length = m ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) ⊆
          Set.range (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) := by
        intro a ha
        have hne : (if a.length = m ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
        by_cases hPc : a.length = m ∧ ∀ x ∈ a, 1 ≤ x
        · refine ⟨⟨a.map (·-1), ?_⟩, ?_⟩
          · show (1 / 2 : ℝ) ^ m * (if (a.map (·-1)).length = m then (1 / 2 : ℝ) ^ (a.map (·-1)).sum else 0) ≠ 0
            have hlen : (a.map (·-1)).length = m := by
              rw [List.length_map]; exact hPc.1
            rw [ite_eq_left hlen]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
          · exact hmap_pos a hPc.2
        · exact absurd (ite_eq_right hPc) hne
      have hfg : ∀ x : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)),
          (if ((fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) x).length = m ∧
              ∀ y ∈ ((fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) x), 1 ≤ y
            then (1 / 2 : ℝ) ^ ((fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) x).sum else 0)
          = (1 / 2 : ℝ) ^ m * (if x.1.length = m then (1 / 2 : ℝ) ^ x.1.sum else 0) := by
        intro ⟨b, hb⟩
        show (if (b.map (·+1)).length = m ∧ ∀ y ∈ b.map (·+1), 1 ≤ y then (1 / 2 : ℝ) ^ (b.map (·+1)).sum else 0) =
          (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)
        by_cases hlen : b.length = m
        · have hcond : (b.map (·+1)).length = m ∧ ∀ y ∈ b.map (·+1), 1 ≤ y := by
            constructor
            · rw [List.length_map]; exact hlen
            · intro y hy
              rw [List.mem_map] at hy
              obtain ⟨z, _, hz⟩ := hy
              rw [← hz]; exact Nat.le_add_left 1 z
          rw [ite_eq_left hcond, ite_eq_left hlen, hsum_map, hlen, pow_add, mul_comm]
        · have hcond : ¬ ((b.map (·+1)).length = m ∧ ∀ y ∈ b.map (·+1), 1 ≤ y) := by
            intro h
            apply hlen
            rw [List.length_map] at h
            exact h.1
          rw [ite_eq_right hcond, ite_eq_right hlen, mul_zero]
      have hval : (∑' a : List ℕ, (if a.length = m ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0))
          = ∑' b : List ℕ, ((1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) :=
        tsum_eq_tsum_of_ne_zero_bij
          (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) hi hf hfg
      have hsumF : Summable (fun a : List ℕ => if a.length = m ∧ ∀ x ∈ a, 1 ≤ x then (1 / 2 : ℝ) ^ a.sum else 0) := by
        obtain ⟨s, hs⟩ := hsumG
        exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
          (fun b : Function.support (fun b : List ℕ => (1 / 2 : ℝ) ^ m * (if b.length = m then (1 / 2 : ℝ) ^ b.sum else 0)) => b.1.map (·+1)) hi hf hfg).mpr hs⟩
      exact ⟨hsumF, by rw [hval, hvalG]⟩
  
  -- prefix locality of interval sums (as in syracVal_prefix_injective)
  have hloc : ∀ (u : List ℕ) (i j : ℕ), i < j → j ≤ k + 1 →
      intervalSum u (i + 1) j = intervalSum (u.take (k + 1)) (i + 1) j := by
    intro u i j hij hj
    have e1 : i + 1 - 1 = i := by omega
    have e2 : j - (i + 1) + 1 = j - i := by omega
    unfold intervalSum
    rw [e1, e2, List.drop_take]
    rw [List.take_take, show min (j - i) (k + 1 - i) = j - i by omega]
  -- (b) each lowProb is at most (1/2)^l, via the prefix/suffix product decomposition
  have hG2sum : Summable (fun s : List ℕ => if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0) ∧
      (∑' s : List ℕ, (if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0)) = 1 :=
    hP (n - (k + 1))
  have hG1sum : ∀ Y : ZMod (3 ^ n), Summable (fun p : List ℕ => if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0) := by
    intro Y
    apply Summable.of_nonneg_of_le
      (f := fun p : List ℕ => if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1 / 2 : ℝ) ^ p.sum else 0)
    · intro p; split_ifs <;> positivity
    · intro p
      by_cases hcond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y
      · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1⟩, hcond.2.2.2.1]
      · rw [ite_eq_right hcond]
        split_ifs <;> positivity
    · exact (hP (k + 1)).1
  have hdecomp : ∀ Y : ZMod (3 ^ n), lowProb n k l C Y =
      (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0)) *
      (∑' s : List ℕ, (if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0)) := by
    intro Y
    have hprodsum : Summable (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun p : List ℕ => if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0)
        (g := fun s : List ℕ => if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0)
      · have heq : (fun p : List ℕ => ‖if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0‖)
            = (fun p : List ℕ => if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0) := by
          funext p
          by_cases hcond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y
          · rw [ite_eq_left hcond, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [ite_eq_right hcond, norm_zero]
        rw [heq]; exact hG1sum Y
      · have heq : (fun s : List ℕ => ‖if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0‖)
            = (fun s : List ℕ => if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0) := by
          funext s
          by_cases hcond : s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x)
          · rw [ite_eq_left hcond, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [ite_eq_right hcond, norm_zero]
        rw [heq]; exact hG2sum.1
    have hstep1 : lowProb n k l C Y =
        ∑' ps : List ℕ × List ℕ,
          (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) *
          (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0) := by
      have hi : Function.Injective
          (fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) := by
        intro ⟨⟨p₁, s₁⟩, h1⟩ ⟨⟨p₂, s₂⟩, h2⟩ h
        dsimp only at h
        have h1a : p₁.length = k + 1 ∧ (∀ x ∈ p₁, 1 ≤ x) ∧ goodPrefix C n k p₁ ∧ p₁.sum = l ∧ syracVal p₁ n = Y := by
          by_contra hc
          apply h1
          show (if p₁.length = k + 1 ∧ (∀ x ∈ p₁, 1 ≤ x) ∧ goodPrefix C n k p₁ ∧ p₁.sum = l ∧ syracVal p₁ n = Y then (1 / 2 : ℝ) ^ l else 0) * (if s₁.length = n - (k + 1) ∧ (∀ x ∈ s₁, 1 ≤ x) then (1 / 2 : ℝ) ^ s₁.sum else 0) = 0
          rw [ite_eq_right hc, zero_mul]
        have h1b : s₁.length = n - (k + 1) ∧ (∀ x ∈ s₁, 1 ≤ x) := by
          by_contra hc
          apply h1
          show (if p₁.length = k + 1 ∧ (∀ x ∈ p₁, 1 ≤ x) ∧ goodPrefix C n k p₁ ∧ p₁.sum = l ∧ syracVal p₁ n = Y then (1 / 2 : ℝ) ^ l else 0) * (if s₁.length = n - (k + 1) ∧ (∀ x ∈ s₁, 1 ≤ x) then (1 / 2 : ℝ) ^ s₁.sum else 0) = 0
          rw [ite_eq_right hc, mul_zero]
        have h2a : p₂.length = k + 1 ∧ (∀ x ∈ p₂, 1 ≤ x) ∧ goodPrefix C n k p₂ ∧ p₂.sum = l ∧ syracVal p₂ n = Y := by
          by_contra hc
          apply h2
          show (if p₂.length = k + 1 ∧ (∀ x ∈ p₂, 1 ≤ x) ∧ goodPrefix C n k p₂ ∧ p₂.sum = l ∧ syracVal p₂ n = Y then (1 / 2 : ℝ) ^ l else 0) * (if s₂.length = n - (k + 1) ∧ (∀ x ∈ s₂, 1 ≤ x) then (1 / 2 : ℝ) ^ s₂.sum else 0) = 0
          rw [ite_eq_right hc, zero_mul]
        have h2b : s₂.length = n - (k + 1) ∧ (∀ x ∈ s₂, 1 ≤ x) := by
          by_contra hc
          apply h2
          show (if p₂.length = k + 1 ∧ (∀ x ∈ p₂, 1 ≤ x) ∧ goodPrefix C n k p₂ ∧ p₂.sum = l ∧ syracVal p₂ n = Y then (1 / 2 : ℝ) ^ l else 0) * (if s₂.length = n - (k + 1) ∧ (∀ x ∈ s₂, 1 ≤ x) then (1 / 2 : ℝ) ^ s₂.sum else 0) = 0
          rw [ite_eq_right hc, mul_zero]
        have hp : p₁ = p₂ := by
          have e1 := congrArg (List.take (k + 1)) h
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at e1
          exact e1
        have hs : s₁ = s₂ := by
          have e2 := congrArg (List.drop (k + 1)) h
          rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
            List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)] at e2
          simpa using e2
        exact Subtype.ext (Prod.ext hp hs)
      have hf : Function.support (fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ lowCond C n k l a ∧ syracVal (a.take (k + 1)) n = Y then (1 / 2 : ℝ) ^ a.sum else 0) ⊆
          Set.range (fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) := by
        intro a ha
        have hne : (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ lowCond C n k l a ∧ syracVal (a.take (k + 1)) n = Y then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
        by_cases hPc : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ lowCond C n k l a ∧ syracVal (a.take (k + 1)) n = Y
        · refine ⟨⟨(a.take (k + 1), a.drop (k + 1)), ?_⟩, ?_⟩
          · show (if (a.take (k + 1)).length = k + 1 ∧ (∀ x ∈ a.take (k + 1), 1 ≤ x) ∧ goodPrefix C n k (a.take (k + 1)) ∧ (a.take (k + 1)).sum = l ∧ syracVal (a.take (k + 1)) n = Y then (1 / 2 : ℝ) ^ l else 0) *
              (if (a.drop (k + 1)).length = n - (k + 1) ∧ (∀ x ∈ a.drop (k + 1), 1 ≤ x) then (1 / 2 : ℝ) ^ (a.drop (k + 1)).sum else 0) ≠ 0
            have hp_len : (a.take (k + 1)).length = k + 1 := by
              rw [List.length_take_of_le]; omega
            have hs_len : (a.drop (k + 1)).length = n - (k + 1) := by
              rw [List.length_drop, hPc.1]
            have hp_pos : ∀ x ∈ a.take (k + 1), 1 ≤ x := fun x hx => hPc.2.1 x (List.mem_of_mem_take hx)
            have hs_pos : ∀ x ∈ a.drop (k + 1), 1 ≤ x := fun x hx => hPc.2.1 x (List.mem_of_mem_drop hx)
            have hp_good : goodPrefix C n k (a.take (k + 1)) := by
              intro i j hi hij hj
              have h := hPc.2.2.1.1 i j hi hij hj
              rwa [hloc a i j hij hj] at h
            rw [ite_eq_left ⟨hp_len, hp_pos, hp_good, hPc.2.2.1.2, hPc.2.2.2⟩, ite_eq_left ⟨hs_len, hs_pos⟩]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
          · exact List.take_append_drop (k + 1) a
        · exact absurd (ite_eq_right hPc) hne
      have hfg : ∀ x : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)),
          (if ((fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) x).length = n ∧ (∀ y ∈ (fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) x, 1 ≤ y) ∧ lowCond C n k l ((fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) x) ∧ syracVal (((fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) x).take (k + 1)) n = Y then (1 / 2 : ℝ) ^ ((fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) x).sum else 0)
          = (if x.1.1.length = k + 1 ∧ (∀ y ∈ x.1.1, 1 ≤ y) ∧ goodPrefix C n k x.1.1 ∧ x.1.1.sum = l ∧ syracVal x.1.1 n = Y then (1 / 2 : ℝ) ^ l else 0) *
            (if x.1.2.length = n - (k + 1) ∧ (∀ y ∈ x.1.2, 1 ≤ y) then (1 / 2 : ℝ) ^ x.1.2.sum else 0) := by
        intro ⟨⟨p, s⟩, hne⟩
        have hp_cond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y := by
          by_contra hc
          apply hne
          show (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0) * (if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0) = 0
          rw [ite_eq_right hc, zero_mul]
        have hs_cond : s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) := by
          by_contra hc
          apply hne
          show (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0) * (if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0) = 0
          rw [ite_eq_right hc, mul_zero]
        show (if (p ++ s).length = n ∧ (∀ y ∈ p ++ s, 1 ≤ y) ∧ lowCond C n k l (p ++ s) ∧ syracVal ((p ++ s).take (k + 1)) n = Y then (1 / 2 : ℝ) ^ (p ++ s).sum else 0) =
          (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0) *
          (if s.length = n - (k + 1) ∧ (∀ x ∈ s, 1 ≤ x) then (1 / 2 : ℝ) ^ s.sum else 0)
        have htake : (p ++ s).take (k + 1) = p := by
          rw [List.take_append_of_le_length (by omega)]
          exact List.take_of_length_le (by omega)
        have hlen : (p ++ s).length = n := by rw [List.length_append, hp_cond.1, hs_cond.1]; omega
        have hpos : ∀ y ∈ p ++ s, 1 ≤ y := by
          intro y hy
          rw [List.mem_append] at hy
          cases hy with
          | inl h => exact hp_cond.2.1 y h
          | inr h => exact hs_cond.2 y h
        have hgood : goodPrefix C n k (p ++ s) := by
          intro i j hi hij hj
          have h := hp_cond.2.2.1 i j hi hij hj
          rw [hloc (p ++ s) i j hij hj, htake]
          exact h
        have hcond : (p ++ s).length = n ∧ (∀ y ∈ p ++ s, 1 ≤ y) ∧ lowCond C n k l (p ++ s) ∧ syracVal ((p ++ s).take (k + 1)) n = Y :=
          ⟨hlen, hpos, ⟨hgood, by rw [htake]; exact hp_cond.2.2.2.1⟩, by rw [htake]; exact hp_cond.2.2.2.2⟩
        rw [ite_eq_left hcond, ite_eq_left hp_cond, ite_eq_left hs_cond, List.sum_append, hp_cond.2.2.2.1, pow_add]
      unfold lowProb
      exact tsum_eq_tsum_of_ne_zero_bij
        (fun ps : Function.support (fun ps : List ℕ × List ℕ => (if ps.1.length = k + 1 ∧ (∀ x ∈ ps.1, 1 ≤ x) ∧ goodPrefix C n k ps.1 ∧ ps.1.sum = l ∧ syracVal ps.1 n = Y then (1 / 2 : ℝ) ^ l else 0) * (if ps.2.length = n - (k + 1) ∧ (∀ x ∈ ps.2, 1 ≤ x) then (1 / 2 : ℝ) ^ ps.2.sum else 0)) => ps.1.1 ++ ps.1.2) hi hf hfg
    rw [hstep1]
    exact (Summable.tsum_mul_tsum (hG1sum Y) hG2sum.1 hprodsum).symm
  have hle : ∀ Y : ZMod (3 ^ n), lowProb n k l C Y ≤ (1 / 2 : ℝ) ^ l := by
    intro Y
    have hJ : (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0))
        = (1 / 2 : ℝ) ^ l * (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 : ℝ) else 0)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      by_cases hcond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y
      · rw [ite_eq_left hcond, ite_eq_left hcond, mul_one]
      · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
    have hJle : (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 : ℝ) else 0)) ≤ 1 := by
      by_cases hex : ∃ p : List ℕ, p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y
      · obtain ⟨p₀, hp₀⟩ := hex
        rw [tsum_eq_single p₀]
        · rw [ite_eq_left hp₀]
        · intro p hp
          rw [ite_eq_right]
          intro hcond
          apply hp
          have ha1 : (p ++ List.replicate (n - (k + 1)) 1).length = n := by
            rw [List.length_append, List.length_replicate]; omega
          have ha2 : (p₀ ++ List.replicate (n - (k + 1)) 1).length = n := by
            rw [List.length_append, List.length_replicate]; omega
          have hpos1 : ∀ x ∈ p ++ List.replicate (n - (k + 1)) 1, 1 ≤ x := by
            intro x hx
            rw [List.mem_append] at hx
            cases hx with
            | inl h => exact hcond.2.1 x h
            | inr h =>
              rw [List.mem_replicate] at h
              obtain ⟨-, rfl⟩ := h
              exact le_refl 1
          have hpos2 : ∀ x ∈ p₀ ++ List.replicate (n - (k + 1)) 1, 1 ≤ x := by
            intro x hx
            rw [List.mem_append] at hx
            cases hx with
            | inl h => exact hp₀.2.1 x h
            | inr h =>
              rw [List.mem_replicate] at h
              obtain ⟨-, rfl⟩ := h
              exact le_refl 1
          have htake1 : (p ++ List.replicate (n - (k + 1)) 1).take (k + 1) = p := by
            rw [List.take_append_of_le_length (by omega)]
            exact List.take_of_length_le (by omega)
          have htake2 : (p₀ ++ List.replicate (n - (k + 1)) 1).take (k + 1) = p₀ := by
            rw [List.take_append_of_le_length (by omega)]
            exact List.take_of_length_le (by omega)
          have hg1 : goodPrefix C n k (p ++ List.replicate (n - (k + 1)) 1) := by
            intro i j hi hij hj
            have h := hcond.2.2.1 i j hi hij hj
            rw [hloc (p ++ List.replicate (n - (k + 1)) 1) i j hij hj, htake1]
            exact h
          have hg2 : goodPrefix C n k (p₀ ++ List.replicate (n - (k + 1)) 1) := by
            intro i j hi hij hj
            have h := hp₀.2.2.1 i j hi hij hj
            rw [hloc (p₀ ++ List.replicate (n - (k + 1)) 1) i j hij hj, htake2]
            exact h
          have heq := hN₀ n hn k l hk hl
            (p ++ List.replicate (n - (k + 1)) 1) (p₀ ++ List.replicate (n - (k + 1)) 1)
            ha1 ha2 hpos1 hpos2 hg1 hg2
            (by rw [htake1]; exact hcond.2.2.2.1) (by rw [htake2]; exact hp₀.2.2.2.1)
            (by rw [htake1, htake2, hcond.2.2.2.2, hp₀.2.2.2.2])
          rw [htake1, htake2] at heq
          exact heq
      · have hJ0 : (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 : ℝ) else 0)) = 0 := by
          have hz : ∀ p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 : ℝ) else 0) = 0 :=
            fun p => ite_eq_right (fun hcond => hex ⟨p, hcond⟩)
          rw [tsum_congr hz, tsum_zero]
        rw [hJ0]
        exact zero_le_one
    rw [hdecomp Y, hJ, hG2sum.2, mul_one]
    calc (1 / 2 : ℝ) ^ l * (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 : ℝ) else 0))
        ≤ (1 / 2 : ℝ) ^ l * 1 := mul_le_mul_of_nonneg_left hJle (by positivity)
      _ = (1 / 2 : ℝ) ^ l := mul_one _
  -- (c) the low probabilities sum to at most 1
  have hsum1 : ∑ Y : ZMod (3 ^ n), lowProb n k l C Y ≤ 1 := by
    calc ∑ Y : ZMod (3 ^ n), lowProb n k l C Y
        = ∑ Y : ZMod (3 ^ n), (∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0)) := by
          simp only [hdecomp, hG2sum.2, mul_one]
      _ = ∑' p : List ℕ, ∑ Y : ZMod (3 ^ n), (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l ∧ syracVal p n = Y then (1 / 2 : ℝ) ^ l else 0) :=
          (Summable.tsum_finsetSum (s := Finset.univ) (fun Y _ => hG1sum Y)).symm
      _ = ∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l then (1 / 2 : ℝ) ^ l else 0) := by
          apply tsum_congr
          intro p
          by_cases hcond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l
          · rw [Finset.sum_eq_single (syracVal p n)]
            · rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, rfl⟩, ite_eq_left hcond]
            · intro Y _ hne
              rw [ite_eq_right]
              intro hY
              exact hne hY.2.2.2.2.symm
            · intro hcon
              exact (hcon (Finset.mem_univ _)).elim
          · rw [ite_eq_right hcond]
            apply Finset.sum_eq_zero
            intro Y _
            rw [ite_eq_right]
            intro hY
            exact hcond ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1⟩
      _ ≤ ∑' p : List ℕ, (if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1 / 2 : ℝ) ^ p.sum else 0) := by
          apply Summable.tsum_le_tsum
          · intro p
            by_cases hcond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l
            · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1⟩, hcond.2.2.2]
            · rw [ite_eq_right hcond]
              split_ifs <;> positivity
          · apply Summable.of_nonneg_of_le
              (f := fun p : List ℕ => if p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1 / 2 : ℝ) ^ p.sum else 0)
            · intro p; split_ifs <;> positivity
            · intro p
              by_cases hcond : p.length = k + 1 ∧ (∀ x ∈ p, 1 ≤ x) ∧ goodPrefix C n k p ∧ p.sum = l
              · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1⟩, hcond.2.2.2]
              · rw [ite_eq_right hcond]
                split_ifs <;> positivity
            · exact (hP (k + 1)).1
          · exact (hP (k + 1)).1
      _ = 1 := (hP (k + 1)).2
  -- assembly: squares bounded by (1/2)^l times the low probabilities
  have hnn : ∀ Y : ZMod (3 ^ n), 0 ≤ lowProb n k l C Y := by
    intro Y
    unfold lowProb
    apply tsum_nonneg
    intro a
    split_ifs <;> positivity
  calc ∑ Y : ZMod (3 ^ n), (lowProb n k l C Y) ^ 2
      = ∑ Y : ZMod (3 ^ n), lowProb n k l C Y * lowProb n k l C Y := by
        apply Finset.sum_congr rfl
        intro Y _
        rw [sq]
    _ ≤ ∑ Y : ZMod (3 ^ n), (1 / 2 : ℝ) ^ l * lowProb n k l C Y := by
        apply Finset.sum_le_sum
        intro Y _
        exact mul_le_mul_of_nonneg_right (hle Y) (hnn Y)
    _ = (1 / 2 : ℝ) ^ l * ∑ Y : ZMod (3 ^ n), lowProb n k l C Y := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ l * 1 :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
    _ = (1 / 2 : ℝ) ^ l := mul_one _

/-- The good event has nearly full probability (6.3). Needs Lemma 2.2. -/
theorem good_event_compl :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ≤ n →
      ∑' a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0)
        ≤ (n : ℝ) ^ (-A - 1) := by
  intro A hA
  obtain ⟨C₀, c₀, hC₀, hc₀, htail⟩ := Collatz.TaoChernoff.geomChernoffTail
  -- K := max (log C₀) 0, M := (A+4) + K/2, C := 2 + (4/c₀)*(M+1)
  set K := max (Real.log C₀) 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKlog : Real.log C₀ ≤ K := le_max_left _ _
  set M := (A + 4) + K / 2 with hMdef
  have hMpos : 0 < M := by
    have h1 : (0:ℝ) < A + 4 := by linarith
    linarith
  set C := 2 + (4 / c₀) * (M + 1) with hCdef
  have hCpos : 0 < C := by
    have h1 : (0:ℝ) < (4 / c₀) * (M + 1) := by positivity
    linarith
  have hCge : (4 / c₀) * (M + 1) ≤ C := by
    rw [hCdef]; exact le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
  have hCge2 : (2:ℝ) ≤ C := by
    rw [hCdef]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨C, hCpos, ?_⟩
  intro n hn
  have hnR : (10:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by linarith
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hexp1 : Real.exp 1 ≤ 3 := by
    have h := Collatz.TaoChernoff.exp_taylor_bound (1:ℝ) (by norm_num)
    have h1 : Real.exp 1 = (1 + 1) + (Real.exp 1 - 1 - 1) := by ring
    have h2 : |Real.exp 1 - 1 - 1| ≤ 1 := by simpa using h
    rw [abs_le] at h2
    linarith
  have hexp2 : Real.exp 2 < 10 := by
    have h := Real.exp_add 1 1
    rw [show (1:ℝ) + 1 = 2 by norm_num] at h
    rw [h]
    have h1 : Real.exp 1 * Real.exp 1 ≤ 3 * 3 := by
      apply mul_le_mul hexp1 hexp1 (by positivity) (by norm_num)
    linarith
  have hlog10 : (2:ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp2
  have hlogn : (2:ℝ) < Real.log n := by
    have h : Real.log (10:ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) hnR
    linarith
  have hlognpos : (0:ℝ) < Real.log n := by linarith
  -- hP: the total geometric weight of positive length-k lists is 1.
  have hsum_map : ∀ b : List ℕ, (b.map (·+1)).sum = b.sum + b.length := by
    intro b
    induction b with
    | nil => simp
    | cons x b ih =>
      show (x + 1) + (b.map (·+1)).sum = (x + b.sum) + (b.length + 1)
      rw [ih]
      omega
  have hmap_inv : ∀ b : List ℕ, (b.map (·+1)).map (·-1) = b := by
    intro b
    induction b with
    | nil => rfl
    | cons x b ih => simp only [List.map_cons, Nat.add_sub_cancel, ih]
  have hmap_pos : ∀ a : List ℕ, (∀ x ∈ a, 1 ≤ x) → (a.map (·-1)).map (·+1) = a := by
    intro a
    induction a with
    | nil => intro _; rfl
    | cons x a ih =>
      intro ha
      have hx : 1 ≤ x := ha x (by simp)
      have ha' : ∀ y ∈ a, 1 ≤ y := fun y hy => ha y (by simp [hy])
      simp only [List.map_cons, Nat.sub_add_cancel hx, ih ha']
  have hP : ∀ k : ℕ, Summable (fun a : List ℕ => if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0) ∧
      (∑' a : List ℕ, (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0)) = 1 := by
    intro k
    have hA := Collatz.TaoChernoff.list_tsum_pow (1/2 : ℝ) (by norm_num) (by norm_num) k
    have hsumG : Summable (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) := by
      apply Summable.mul_left
      exact hA.1
    have hvalG : (∑' b : List ℕ, ((1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0))) = 1 := by
      rw [tsum_mul_left, hA.2, show ((1:ℝ) - 1/2)⁻¹ = 2 by norm_num, ← mul_pow]
      norm_num
    have hi : Function.Injective (fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) := by
      intro ⟨b, hb⟩ ⟨c, hc⟩ h
      dsimp only at h
      have hbc : b = c := by
        have h1 := congrArg (List.map (·-1)) h
        rwa [hmap_inv, hmap_inv] at h1
      exact Subtype.ext hbc
    have hf : Function.support (fun a : List ℕ => if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0) ⊆
        Set.range (fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) := by
      intro a ha
      have hne : (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0) ≠ 0 := ha
      by_cases hPc : a.length = k ∧ (∀ x ∈ a, 1 ≤ x)
      · refine ⟨⟨a.map (·-1), ?_⟩, ?_⟩
        · show (1/2:ℝ)^k * (if (a.map (·-1)).length = k then (1/2:ℝ)^(a.map (·-1)).sum else 0) ≠ 0
          have hlen : (a.map (·-1)).length = k := by
            rw [List.length_map]; exact hPc.1
          rw [ite_eq_left hlen]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
        · exact hmap_pos a hPc.2
      · exact absurd (ite_eq_right hPc) hne
    have hfg : ∀ x : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)),
        (if ((fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) x).length = k ∧
            ∀ y ∈ ((fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) x), 1 ≤ y
          then (1/2:ℝ)^((fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) x).sum else 0)
        = (1/2:ℝ)^k * (if x.1.length = k then (1/2:ℝ)^x.1.sum else 0) := by
      intro ⟨b, hb⟩
      show (if (b.map (·+1)).length = k ∧ ∀ y ∈ b.map (·+1), 1 ≤ y then (1/2:ℝ)^(b.map (·+1)).sum else 0) =
        (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)
      by_cases hlen : b.length = k
      · have hcond : (b.map (·+1)).length = k ∧ ∀ y ∈ b.map (·+1), 1 ≤ y := by
          constructor
          · rw [List.length_map]; exact hlen
          · intro y hy
            rw [List.mem_map] at hy
            obtain ⟨z, _, hz⟩ := hy
            rw [← hz]; exact Nat.le_add_left 1 z
        rw [ite_eq_left hcond, ite_eq_left hlen, hsum_map, hlen, pow_add, mul_comm]
      · have hcond : ¬ ((b.map (·+1)).length = k ∧ ∀ y ∈ b.map (·+1), 1 ≤ y) := by
          intro h
          apply hlen
          rw [List.length_map] at h
          exact h.1
        rw [ite_eq_right hcond, ite_eq_right hlen, mul_zero]
    have hval : (∑' a : List ℕ, (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0))
        = ∑' b : List ℕ, ((1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) :=
      tsum_eq_tsum_of_ne_zero_bij
        (fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) hi hf hfg
    have hsumF : Summable (fun a : List ℕ => if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0) := by
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun b : Function.support (fun b : List ℕ => (1/2:ℝ)^k * (if b.length = k then (1/2:ℝ)^b.sum else 0)) => b.1.map (·+1)) hi hf hfg).mpr hs⟩
    exact ⟨hsumF, by rw [hval, hvalG]⟩
  -- Per-interval bound: the bad mass at a fixed interval (i,j) is at most n^(-A-4).
  have hper : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ n →
      (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| >
            C * (Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) + Real.log n)
        then (1/2:ℝ)^a.sum else 0)) ≤ (n:ℝ)^(-A-4) := by
    intro i j hi1 hij hjn
    set d : ℕ := j - i with hddef
    set len : ℕ := j - i + 1 with hlendef
    set S : ℝ := Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) + Real.log n with hSdef
    set lam : ℝ := (C / 2) * S with hlamdef
    have hdR : (j:ℝ) - (i:ℝ) = (d:ℝ) := by
      rw [hddef, Nat.cast_sub hij]
    have hlen1 : 1 ≤ len := by rw [hlendef]; omega
    have hlenR : (len:ℝ) = (d:ℝ) + 1 := by
      rw [hlendef, hddef, Nat.cast_add, Nat.cast_one]
    have hdR0 : (0:ℝ) ≤ (j:ℝ) - (i:ℝ) := by
      rw [hdR]; positivity
    have hSnn : 0 ≤ S := by
      rw [hSdef]
      have h1 : 0 ≤ Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) := Real.sqrt_nonneg _
      linarith [hlognpos]
    have hSge : Real.log n ≤ S := by
      rw [hSdef]
      have h1 : 0 ≤ Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) := Real.sqrt_nonneg _
      linarith
    have hlam0 : 0 ≤ lam := by rw [hlamdef]; positivity
    have hS2 : ((j:ℝ) - (i:ℝ)) * Real.log n ≤ S ^ 2 := by
      have h1 : (0:ℝ) ≤ Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) := Real.sqrt_nonneg _
      have h2 : Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) ≤ S := by
        rw [hSdef]; linarith [hlognpos]
      have h3 : (Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n)) ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      rwa [Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((j:ℝ) - (i:ℝ)) * Real.log n)] at h3
    -- 2*(M+1) ≤ c₀*(C/2)
    have hcc : (2:ℝ) * (M + 1) ≤ c₀ * (C / 2) := by
      have h2 : (c₀ / 2) * ((4 / c₀) * (M + 1)) ≤ (c₀ / 2) * C :=
        mul_le_mul_of_nonneg_left hCge (by positivity)
      have h4 : (c₀ / 2) * ((4 / c₀) * (M + 1)) = 2 * (M + 1) := by
        field_simp
        ring
      have h5 : (c₀ / 2) * C = c₀ * (C / 2) := by ring
      rw [h4, h5] at h2
      exact h2
    have hcC : M ≤ c₀ * (C / 2) := by linarith [hMpos]
    have hcLam : M * Real.log n ≤ c₀ * lam := by
      rw [hlamdef]
      have h1 : M * Real.log n ≤ (c₀ * (C / 2)) * S :=
        mul_le_mul hcC hSge (by linarith [hlognpos]) (by positivity)
      have h2 : (c₀ * (C / 2)) * S = c₀ * ((C / 2) * S) := by ring
      rw [h2] at h1
      exact h1
    -- S²/len ≥ (1/2) log n
    have hS2len : (1 / 2) * Real.log n ≤ S ^ 2 / (len:ℝ) := by
      by_cases hd0 : d = 0
      · have hS0 : S = Real.log n := by
          rw [hSdef, hdR, hd0]
          simp
        have hlen0 : (len:ℝ) = 1 := by
          have hji : j - i = 0 := by rw [← hddef]; exact hd0
          rw [hlendef, hji]; norm_num
        rw [hS0, hlen0, div_one, pow_two]
        -- (log n)² ≥ (1/2) log n since log n ≥ 2
        have h1 : (1 / 2) * Real.log n ≤ Real.log n * Real.log n := by
          have h2 : (1 / 2 : ℝ) ≤ Real.log n := by linarith [hlogn]
          exact mul_le_mul_of_nonneg_right h2 (by linarith [hlognpos])
        exact h1
      · have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd0)
        have hlenge : (len:ℝ) ≤ 2 * (d:ℝ) := by rw [hlenR]; linarith [hd1]
        have h1 : ((j:ℝ) - (i:ℝ)) * Real.log n / (len:ℝ) ≤ S ^ 2 / (len:ℝ) :=
          div_le_div_of_nonneg_right hS2 (by positivity)
        have h2 : (1 / 2) * Real.log n ≤ ((j:ℝ) - (i:ℝ)) * Real.log n / (len:ℝ) := by
          rw [hdR]
          -- (d * log n)/(d+1) ≥ (1/2) log n ⟺ 2*d*log n ≥ (d+1)*log n ⟺ (2d - (d+1)) log n ≥ 0 ⟺ (d-1) log n ≥ 0
          rw [hlenR, le_div_iff₀ (by positivity : (0:ℝ) < (d:ℝ) + 1)]
          -- goal: (1/2)*log n * ((d:ℝ)+1) ≤ (d:ℝ)*log n
          have h3 : ((1:ℝ) / 2) * Real.log n * ((d:ℝ) + 1) ≤ (d:ℝ) * Real.log n := by
            have h4 : ((1:ℝ) / 2) * ((d:ℝ) + 1) ≤ (d:ℝ) := by linarith [hd1]
            calc ((1:ℝ) / 2) * Real.log n * ((d:ℝ) + 1)
                = (((1:ℝ) / 2) * ((d:ℝ) + 1)) * Real.log n := by ring
              _ ≤ (d:ℝ) * Real.log n :=
                mul_le_mul_of_nonneg_right h4 (by linarith [hlognpos])
          exact h3
        exact le_trans h2 h1
    have hsq : M * Real.log n ≤ (c₀ * lam) ^ 2 / (len:ℝ) := by
      have h1 : (c₀ * lam) ^ 2 = (c₀ * (C / 2)) ^ 2 * S ^ 2 := by
        rw [hlamdef]; ring
      have h2 : (2:ℝ) * M ≤ (c₀ * (C / 2)) ^ 2 := by
        have h3 : (0:ℝ) ≤ 2 * (M + 1) := by linarith [hMpos]
        have h4 : (2 * (M + 1)) ^ 2 ≤ (c₀ * (C / 2)) ^ 2 := pow_le_pow_left₀ h3 hcc 2
        have h5 : (2:ℝ) * M ≤ (2 * (M + 1)) ^ 2 := by
          have h6 : (M + 1) * 1 ≤ (M + 1) * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hMpos] : (1:ℝ) ≤ M + 1) (by linarith [hMpos])
          have h7 : (2 * (M + 1)) ^ 2 = 4 * ((M + 1) * (M + 1)) := by ring
          rw [h7]
          linarith [h6, hMpos]
        exact le_trans h5 h4
      rw [h1, mul_div_assoc]
      calc M * Real.log n = (2 * M) * ((1 / 2) * Real.log n) := by ring
        _ ≤ (c₀ * (C / 2)) ^ 2 * (S ^ 2 / (len:ℝ)) :=
          mul_le_mul h2 hS2len (by positivity) (by positivity)
    have hmin : (A + 4) * Real.log n + K ≤ min ((c₀ * lam) ^ 2 / (len:ℝ)) (c₀ * lam) := by
      have h1 : (A + 4) * Real.log n + K ≤ M * Real.log n := by
        rw [hMdef, add_mul]
        have h2 : K ≤ (K / 2) * Real.log n := by
          have h3 : (K / 2) * 2 ≤ (K / 2) * Real.log n :=
            mul_le_mul_of_nonneg_left hlogn.le (by linarith [hK0])
          linarith
        linarith
      exact le_min (le_trans h1 hsq) (le_trans h1 hcLam)
    have henv : C₀ * Collatz.TaoChernoff.chernoffEnv (len:ℝ) (c₀ * lam) ≤ (n:ℝ)^(-A-4) := by
      unfold Collatz.TaoChernoff.chernoffEnv
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ c₀ * lam)]
      have hexp : Real.exp (-(min ((c₀ * lam) ^ 2 / (len:ℝ)) (c₀ * lam)))
          ≤ Real.exp (-((A + 4) * Real.log n + K)) :=
        Real.exp_le_exp.mpr (by linarith [hmin])
      have hsplit : Real.exp (-((A + 4) * Real.log n + K))
          = Real.exp (-((A + 4) * Real.log n)) * Real.exp (-K) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrpow : Real.exp (-((A + 4) * Real.log n)) = (n:ℝ)^(-(A+4)) := by
        rw [Real.rpow_def_of_pos hn0]
        congr 1
        ring
      have hexpK : Real.exp (-K) ≤ 1 / C₀ := by
        have h1 : Real.exp (-K) ≤ Real.exp (-(Real.log C₀)) :=
          Real.exp_le_exp.mpr (by linarith [hKlog])
        have h2 : Real.exp (-(Real.log C₀)) = 1 / C₀ := by
          rw [Real.exp_neg, Real.exp_log hC₀, one_div]
        exact le_trans h1 (le_of_eq h2)
      calc C₀ * Real.exp (-(min ((c₀ * lam) ^ 2 / (len:ℝ)) (c₀ * lam)))
          ≤ C₀ * (Real.exp (-((A + 4) * Real.log n)) * Real.exp (-K)) :=
            mul_le_mul_of_nonneg_left (le_trans hexp (by rw [hsplit])) (le_of_lt hC₀)
        _ = (n:ℝ)^(-(A+4)) * (C₀ * Real.exp (-K)) := by rw [hrpow]; ring
        _ ≤ (n:ℝ)^(-(A+4)) * (C₀ * (1 / C₀)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexpK (le_of_lt hC₀)) (by positivity)
        _ = (n:ℝ)^(-A-4) := by
            rw [mul_one_div_cancel (ne_of_gt hC₀), mul_one]
            congr 1
            ring
    -- the interval-violation tsum is summable
    have hsum2 : Summable (fun m : List ℕ => (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
        |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
      then (1/2:ℝ)^m.sum else 0)) := by
      apply Summable.of_nonneg_of_le (f := fun m : List ℕ => if m.length = len then (1/2:ℝ)^m.sum else 0)
      · intro m; split_ifs <;> positivity
      · intro m
        by_cases h : m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
            |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
        · rw [ite_eq_left h, ite_eq_left h.1]
        · rw [ite_eq_right h]; split_ifs <;> positivity
      · exact (Collatz.TaoChernoff.list_tsum_pow (1/2:ℝ) (by norm_num) (by norm_num) len).1
    -- the mid-condition tsum is summable
    have hsumCond : Summable (fun m : List ℕ => (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
        |(m.sum:ℝ) - 2 * (len:ℝ)| ≥ lam
      then (1/2:ℝ)^m.sum else 0)) := by
      apply Summable.of_nonneg_of_le (f := fun m : List ℕ => if m.length = len then (1/2:ℝ)^m.sum else 0)
      · intro m; split_ifs <;> positivity
      · intro m
        by_cases h : m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * (len:ℝ)| ≥ lam
        · rw [ite_eq_left h, ite_eq_left h.1]
        · rw [ite_eq_right h]; split_ifs <;> positivity
      · exact (Collatz.TaoChernoff.list_tsum_pow (1/2:ℝ) (by norm_num) (by norm_num) len).1
    -- violation on the interval implies the centred condition on the interval
    have hmid : (∑' m : List ℕ, (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
          |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
        then (1/2:ℝ)^m.sum else 0))
        ≤ (∑' m : List ℕ, (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
          |(m.sum:ℝ) - 2 * (len:ℝ)| ≥ lam
        then (1/2:ℝ)^m.sum else 0)) := by
      refine Summable.tsum_le_tsum (fun m => ?_) hsum2 hsumCond
      by_cases hm : m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
          |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
      · rw [ite_eq_left hm]
        have h1 : |(m.sum:ℝ) - 2 * (len:ℝ)| ≥ lam := by
          have h2 : (m.sum:ℝ) - 2 * (len:ℝ) = ((m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))) - 2 := by
            rw [hlenR, hdR]; ring
          rw [h2]
          have h3 : |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| - 2 ≤
              |((m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))) - 2| := by
            have h := abs_sub_abs_le_abs_sub ((m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))) (2:ℝ)
            rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
          have h4 : lam ≤ C * S - 2 := by
            rw [hlamdef]
            have h5 : (2:ℝ) ≤ (C / 2) * S := by
              have h6 : (C / 2) * Real.log n ≤ (C / 2) * S :=
                mul_le_mul_of_nonneg_left hSge (by positivity)
              have h7 : (2:ℝ) ≤ (C / 2) * Real.log n := by
                have h8 : (C / 2) * 2 ≤ (C / 2) * Real.log n :=
                  mul_le_mul_of_nonneg_left hlogn.le (by positivity)
                have h9 : (C / 2) * 2 = C := by ring
                linarith [hCge2]
              linarith
            linarith
          linarith [hm.2.2, h3, h4]
        rw [ite_eq_left ⟨hm.1, hm.2.1, h1⟩]
      · rw [ite_eq_right hm]
        split_ifs <;> positivity
    -- take/drop helpers for the triple split
    have htake : ∀ (p m q : List ℕ), p.length = i - 1 → m.length = len →
        (p ++ m ++ q).take (i - 1) = p := by
      intro p m q hp hm
      rw [List.take_append_of_le_length (by rw [List.length_append, hp, hm]; omega),
        List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hmid' : ∀ (p m q : List ℕ), p.length = i - 1 → m.length = len →
        ((p ++ m ++ q).drop (i - 1)).take len = m := by
      intro p m q hp hm
      rw [List.append_assoc, List.drop_left' hp, List.take_left' hm]
    have hdrop : ∀ (p m q : List ℕ), p.length = i - 1 → m.length = len →
        (p ++ m ++ q).drop j = q := by
      intro p m q hp hm
      have hlen : (p ++ m).length = j := by
        rw [List.length_append, hp, hm]; omega
      rw [List.drop_left' hlen]
    -- support membership of the triple function gives the three conditions
    have hcond : ∀ t : List ℕ × List ℕ × List ℕ,
        (if t.1.length = i - 1 ∧ (∀ x ∈ t.1, 1 ≤ x) then (1/2:ℝ)^t.1.sum else 0) *
        ((if t.2.1.length = len ∧ (∀ x ∈ t.2.1, 1 ≤ x) ∧
          |(t.2.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
        then (1/2:ℝ)^t.2.1.sum else 0) *
        (if t.2.2.length = n - j ∧ (∀ x ∈ t.2.2, 1 ≤ x) then (1/2:ℝ)^t.2.2.sum else 0)) ≠ 0 →
        (t.1.length = i - 1 ∧ (∀ x ∈ t.1, 1 ≤ x)) ∧
        (t.2.1.length = len ∧ (∀ x ∈ t.2.1, 1 ≤ x) ∧
          |(t.2.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S) ∧
        (t.2.2.length = n - j ∧ (∀ x ∈ t.2.2, 1 ≤ x)) := by
      intro t ht
      rw [mul_ne_zero_iff, mul_ne_zero_iff] at ht
      obtain ⟨h1, h2, h3⟩ := ht
      refine ⟨?_, ?_, ?_⟩
      · by_contra hc; exact h1 (by rw [ite_eq_right hc])
      · by_contra hc; exact h2 (by rw [ite_eq_right hc])
      · by_contra hc; exact h3 (by rw [ite_eq_right hc])
    have hprod23 : Summable (fun q : List ℕ × List ℕ =>
        (if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) *
        (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun m : List ℕ => (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^m.sum else 0))
        (g := fun q : List ℕ => (if q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x) then (1/2:ℝ)^q.sum else 0))
      · have heq : (fun m : List ℕ => ‖if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^m.sum else 0‖)
            = (fun m : List ℕ => if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^m.sum else 0) := by
          funext m
          by_cases h : m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
          · rw [ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [ite_eq_right h, norm_zero]
        rw [heq]; exact hsum2
      · have heq : (fun q : List ℕ => ‖if q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x) then (1/2:ℝ)^q.sum else 0‖)
            = (fun q : List ℕ => if q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x) then (1/2:ℝ)^q.sum else 0) := by
          funext q
          by_cases h : q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x)
          · rw [ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [ite_eq_right h, norm_zero]
        rw [heq]; exact (hP (n - j)).1
    have hprodsum : Summable (fun t : List ℕ × List ℕ × List ℕ =>
        (if t.1.length = i - 1 ∧ (∀ x ∈ t.1, 1 ≤ x) then (1/2:ℝ)^t.1.sum else 0) *
        ((if t.2.1.length = len ∧ (∀ x ∈ t.2.1, 1 ≤ x) ∧ |(t.2.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^t.2.1.sum else 0) *
        (if t.2.2.length = n - j ∧ (∀ x ∈ t.2.2, 1 ≤ x) then (1/2:ℝ)^t.2.2.sum else 0))) := by
      apply summable_mul_of_summable_norm
        (f := fun p : List ℕ => (if p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1/2:ℝ)^p.sum else 0))
        (g := fun q : List ℕ × List ℕ =>
          (if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) *
          (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0))
      · have heq : (fun p : List ℕ => ‖if p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1/2:ℝ)^p.sum else 0‖)
            = (fun p : List ℕ => if p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1/2:ℝ)^p.sum else 0) := by
          funext p
          by_cases h : p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x)
          · rw [ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [ite_eq_right h, norm_zero]
        rw [heq]; exact (hP (i - 1)).1
      · have heq : (fun q : List ℕ × List ℕ => ‖(if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) *
            (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0)‖)
            = (fun q : List ℕ × List ℕ => (if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) *
            (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0)) := by
          funext q
          have h1 : (0:ℝ) ≤ (if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) := by split_ifs <;> positivity
          have h2 : (0:ℝ) ≤ (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0) := by split_ifs <;> positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        rw [heq]; exact hprod23
    -- the triple factorization
    have hfact : (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
        then (1/2:ℝ)^a.sum else 0))
        = (∑' p : List ℕ, (if p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1/2:ℝ)^p.sum else 0)) *
          (∑' m : List ℕ, (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧
            |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
          then (1/2:ℝ)^m.sum else 0)) *
          (∑' q : List ℕ, (if q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x) then (1/2:ℝ)^q.sum else 0)) := by
      have hbij : (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
          then (1/2:ℝ)^a.sum else 0))
          = ∑' t : List ℕ × List ℕ × List ℕ,
              (if t.1.length = i - 1 ∧ (∀ x ∈ t.1, 1 ≤ x) then (1/2:ℝ)^t.1.sum else 0) *
              ((if t.2.1.length = len ∧ (∀ x ∈ t.2.1, 1 ≤ x) ∧
                |(t.2.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
              then (1/2:ℝ)^t.2.1.sum else 0) *
              (if t.2.2.length = n - j ∧ (∀ x ∈ t.2.2, 1 ≤ x) then (1/2:ℝ)^t.2.2.sum else 0)) := by
        apply tsum_eq_tsum_of_ne_zero_bij
          (fun t : Function.support (fun t : List ℕ × List ℕ × List ℕ =>
            (if t.1.length = i - 1 ∧ (∀ x ∈ t.1, 1 ≤ x) then (1/2:ℝ)^t.1.sum else 0) *
            ((if t.2.1.length = len ∧ (∀ x ∈ t.2.1, 1 ≤ x) ∧
              |(t.2.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
            then (1/2:ℝ)^t.2.1.sum else 0) *
            (if t.2.2.length = n - j ∧ (∀ x ∈ t.2.2, 1 ≤ x) then (1/2:ℝ)^t.2.2.sum else 0))) =>
            t.1.1 ++ t.1.2.1 ++ t.1.2.2)
        · intro ⟨⟨p₁, m₁, q₁⟩, h1⟩ ⟨⟨p₂, m₂, q₂⟩, h2⟩ h
          dsimp only at h
          obtain ⟨hp₁, hm₁, hq₁⟩ := hcond _ h1
          obtain ⟨hp₂, hm₂, hq₂⟩ := hcond _ h2
          have hp : p₁ = p₂ := by
            have e1 := congrArg (List.take (i - 1)) h
            rw [htake p₁ m₁ q₁ hp₁.1 hm₁.1, htake p₂ m₂ q₂ hp₂.1 hm₂.1] at e1
            exact e1
          have hm : m₁ = m₂ := by
            have e2 := congrArg (fun l => (l.drop (i - 1)).take len) h
            rw [hmid' p₁ m₁ q₁ hp₁.1 hm₁.1, hmid' p₂ m₂ q₂ hp₂.1 hm₂.1] at e2
            exact e2
          have hq : q₁ = q₂ := by
            have e3 := congrArg (List.drop j) h
            rw [hdrop p₁ m₁ q₁ hp₁.1 hm₁.1, hdrop p₂ m₂ q₂ hp₂.1 hm₂.1] at e3
            exact e3
          exact Subtype.ext (Prod.ext hp (Prod.ext hm hq))
        · intro a ha
          have hne : (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
              |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
            then (1/2:ℝ)^a.sum else 0) ≠ 0 := ha
          have hcond' : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
              |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S := by
            by_contra hc
            exact hne (by rw [ite_eq_right hc])
          refine ⟨⟨⟨a.take (i - 1), (a.drop (i - 1)).take len, a.drop j⟩, ?_⟩, ?_⟩
          · show (if (a.take (i - 1)).length = i - 1 ∧ (∀ x ∈ a.take (i - 1), 1 ≤ x) then (1/2:ℝ)^(a.take (i - 1)).sum else 0) *
              ((if ((a.drop (i - 1)).take len).length = len ∧ (∀ x ∈ (a.drop (i - 1)).take len, 1 ≤ x) ∧
                |(((a.drop (i - 1)).take len).sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
              then (1/2:ℝ)^((a.drop (i - 1)).take len).sum else 0) *
              (if (a.drop j).length = n - j ∧ (∀ x ∈ a.drop j, 1 ≤ x) then (1/2:ℝ)^(a.drop j).sum else 0)) ≠ 0
            have hp : (a.take (i - 1)).length = i - 1 := by
              rw [List.length_take, hcond'.1]; omega
            have hposp : ∀ x ∈ a.take (i - 1), 1 ≤ x := by
              intro x hx
              exact hcond'.2.1 x (List.take_subset _ _ hx)
            have hm : ((a.drop (i - 1)).take len).length = len := by
              rw [List.length_take, List.length_drop, hcond'.1]; omega
            have hposm : ∀ x ∈ (a.drop (i - 1)).take len, 1 ≤ x := by
              intro x hx
              exact hcond'.2.1 x (List.drop_subset _ _ (List.take_subset _ _ hx))
            have hmsum : ((a.drop (i - 1)).take len).sum = intervalSum a i j := by
              unfold intervalSum
              rw [hlendef]
            have hq : (a.drop j).length = n - j := by
              rw [List.length_drop, hcond'.1]
            have hposq : ∀ x ∈ a.drop j, 1 ≤ x := by
              intro x hx
              exact hcond'.2.1 x (List.drop_subset _ _ hx)
            rw [ite_eq_left ⟨hp, hposp⟩, ite_eq_left ⟨hm, hposm, by rw [hmsum]; exact hcond'.2.2⟩,
              ite_eq_left ⟨hq, hposq⟩]
            have hpos1 : (0:ℝ) < (1/2:ℝ)^(a.take (i - 1)).sum := by positivity
            have hpos2 : (0:ℝ) < (1/2:ℝ)^((a.drop (i - 1)).take len).sum := by positivity
            have hpos3 : (0:ℝ) < (1/2:ℝ)^(a.drop j).sum := by positivity
            exact mul_ne_zero hpos1.ne' (mul_ne_zero hpos2.ne' hpos3.ne')
          · show a.take (i - 1) ++ (a.drop (i - 1)).take len ++ a.drop j = a
            have h1 : (a.drop (i - 1)).drop len = a.drop j := by
              rw [List.drop_drop]
              congr 1
              omega
            rw [← h1, List.append_assoc, List.take_append_drop, List.take_append_drop]
        · intro ⟨⟨p, m, q⟩, hx⟩
          obtain ⟨hp, hm, hq⟩ := hcond _ hx
          show (if (p ++ m ++ q).length = n ∧ (∀ x ∈ p ++ m ++ q, 1 ≤ x) ∧
              |(intervalSum (p ++ m ++ q) i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
            then (1/2:ℝ)^(p ++ m ++ q).sum else 0)
            = (if p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1/2:ℝ)^p.sum else 0) *
              ((if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^m.sum else 0) *
              (if q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x) then (1/2:ℝ)^q.sum else 0))
          have hlen : (p ++ m ++ q).length = n := by
            rw [List.length_append, List.length_append, hp.1, hm.1, hq.1]; omega
          have hpos : ∀ x ∈ p ++ m ++ q, 1 ≤ x := by
            intro x hx
            rw [List.mem_append, List.mem_append] at hx
            rcases hx with (hx | hx) | hx
            · exact hp.2 x hx
            · exact hm.2.1 x hx
            · exact hq.2 x hx
          have hisum : intervalSum (p ++ m ++ q) i j = m.sum := by
            unfold intervalSum
            rw [List.append_assoc, List.drop_left' hp.1, ← hlendef, List.take_left' hm.1]
          rw [ite_eq_left ⟨hlen, hpos, by rw [hisum]; exact hm.2.2⟩,
            ite_eq_left hp, ite_eq_left ⟨hm.1, hm.2.1, hm.2.2⟩, ite_eq_left hq,
            List.sum_append, List.sum_append, pow_add, pow_add, mul_assoc]
      have hsplit1 : (∑' t : List ℕ × List ℕ × List ℕ,
          (if t.1.length = i - 1 ∧ (∀ x ∈ t.1, 1 ≤ x) then (1/2:ℝ)^t.1.sum else 0) *
          ((if t.2.1.length = len ∧ (∀ x ∈ t.2.1, 1 ≤ x) ∧ |(t.2.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^t.2.1.sum else 0) *
          (if t.2.2.length = n - j ∧ (∀ x ∈ t.2.2, 1 ≤ x) then (1/2:ℝ)^t.2.2.sum else 0)))
          = (∑' p : List ℕ, (if p.length = i - 1 ∧ (∀ x ∈ p, 1 ≤ x) then (1/2:ℝ)^p.sum else 0)) *
            (∑' q : List ℕ × List ℕ,
              (if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) *
              (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0)) :=
        (Summable.tsum_mul_tsum (hP (i - 1)).1 hprod23 hprodsum).symm
      have hsplit2 : (∑' q : List ℕ × List ℕ,
          (if q.1.length = len ∧ (∀ x ∈ q.1, 1 ≤ x) ∧ |(q.1.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^q.1.sum else 0) *
          (if q.2.length = n - j ∧ (∀ x ∈ q.2, 1 ≤ x) then (1/2:ℝ)^q.2.sum else 0))
          = (∑' m : List ℕ, (if m.length = len ∧ (∀ x ∈ m, 1 ≤ x) ∧ |(m.sum:ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S then (1/2:ℝ)^m.sum else 0)) *
            (∑' q : List ℕ, (if q.length = n - j ∧ (∀ x ∈ q, 1 ≤ x) then (1/2:ℝ)^q.sum else 0)) :=
        (Summable.tsum_mul_tsum hsum2 (hP (n - j)).1 hprod23).symm
      rw [hbij, hsplit1, hsplit2, mul_assoc]
    have hle1 : (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| > C * S
        then (1/2:ℝ)^a.sum else 0))
        ≤ C₀ * Collatz.TaoChernoff.chernoffEnv (len:ℝ) (c₀ * lam) := by
      rw [hfact, (hP (i - 1)).2, (hP (n - j)).2, one_mul, mul_one]
      exact le_trans hmid (htail len hlen1 lam hlam0)
    exact le_trans hle1 henv
  -- union bound over the ≤ n² intervals
  set S : Finset (ℕ × ℕ) := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => p.1 ≤ p.2) with hSdef
  have hScard : S.card ≤ n ^ 2 := by
    have h1 : S.card ≤ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).card := by
      rw [hSdef]; exact Finset.card_filter_le _ _
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc S.card ≤ n * n := h1
      _ = n ^ 2 := by ring
  have hsumBad : Summable (fun a : List ℕ => (if ¬ goodTuple C n a then tupleProb n a else 0)) := by
    have heq : (fun a : List ℕ => (if ¬ goodTuple C n a then tupleProb n a else 0))
        = (fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ ¬ goodTuple C n a then (1/2:ℝ)^a.sum else 0) := by
      funext a
      by_cases h1 : ¬ goodTuple C n a
      · rw [ite_eq_left h1]
        unfold tupleProb
        by_cases h2 : a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
        · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h2.2, h1⟩]
        · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.1, h.2.1⟩)]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2.2)]
    rw [heq]
    apply Summable.of_nonneg_of_le (f := fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0)
    · intro a; split_ifs <;> positivity
    · intro a
      by_cases h : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ ¬ goodTuple C n a
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
      · rw [ite_eq_right h]; split_ifs <;> positivity
    · exact (hP n).1
  have hbad : (∑' a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0))
      ≤ ∑ p ∈ S, (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
            C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
        then (1/2:ℝ)^a.sum else 0)) := by
    have hpt : ∀ a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0)
        ≤ ∑ p ∈ S, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
              C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
          then (1/2:ℝ)^a.sum else 0) := by
      intro a
      by_cases hlen : a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
      · by_cases hgood : goodTuple C n a
        · have h0 : (if ¬ goodTuple C n a then tupleProb n a else 0) = 0 :=
            ite_eq_right (not_not.mpr hgood)
          rw [h0]
          exact Finset.sum_nonneg (fun p hp => by split_ifs <;> positivity)
        · obtain ⟨i, j, hi1, hij, hjn, hviol⟩ : ∃ i j, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧
              |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| >
                C * (Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) + Real.log n) := by
            unfold goodTuple at hgood
            push_neg at hgood
            exact hgood
          have hpmem : (i, j) ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2) := by
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
            exact ⟨⟨⟨hi1, by omega⟩, ⟨by omega, hjn⟩⟩, hij⟩
          have hmem : (i, j) ∈ S := by
            rw [hSdef]; exact hpmem
          have hLHS : (if ¬ goodTuple C n a then tupleProb n a else 0) = (1/2:ℝ)^a.sum := by
            rw [ite_eq_left hgood]
            unfold tupleProb
            rw [ite_eq_left hlen]
          rw [hLHS]
          have hle : (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
                |(intervalSum a i j : ℝ) - 2 * ((j:ℝ) - (i:ℝ))| >
                  C * (Real.sqrt (((j:ℝ) - (i:ℝ)) * Real.log n) + Real.log n)
              then (1/2:ℝ)^a.sum else 0)
              ≤ ∑ p ∈ S, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
                |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
                  C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
              then (1/2:ℝ)^a.sum else 0) := by
            have hnn : ∀ p ∈ S, (0:ℝ) ≤ (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
                |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
                  C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
              then (1/2:ℝ)^a.sum else 0) := by
              intro p hp
              split_ifs <;> positivity
            exact Finset.single_le_sum (f := fun p : ℕ × ℕ => (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
                |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
                  C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
              then (1/2:ℝ)^a.sum else 0)) (a := (i, j)) hnn hmem
          refine le_trans ?_ hle
          rw [ite_eq_left ⟨hlen.1, hlen.2, hviol⟩]
      · have h0 : (if ¬ goodTuple C n a then tupleProb n a else 0) = 0 := by
          by_cases hg : goodTuple C n a
          · rw [ite_eq_right (not_not.mpr hg)]
          · rw [ite_eq_left hg]
            unfold tupleProb
            rw [ite_eq_right hlen]
        rw [h0]
        exact Finset.sum_nonneg (fun p hp => by split_ifs <;> positivity)
    have hsum : ∀ p ∈ S, Summable (fun a : List ℕ => (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
        |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
          C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
      then (1/2:ℝ)^a.sum else 0)) := by
      intro p hp
      apply Summable.of_nonneg_of_le (f := fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then (1/2:ℝ)^a.sum else 0)
      · intro a; split_ifs <;> positivity
      · intro a
        by_cases h : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
              C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
        · rw [ite_eq_right h]; split_ifs <;> positivity
      · exact (hP n).1
    have hHasSum : HasSum (fun a : List ℕ => ∑ p ∈ S, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
        |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
          C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
      then (1/2:ℝ)^a.sum else 0))
      (∑ p ∈ S, ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
        |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
          C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
      then (1/2:ℝ)^a.sum else 0)) :=
      hasSum_sum (fun p hp => (hsum p hp).hasSum)
    calc (∑' a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0))
        ≤ ∑' a : List ℕ, ∑ p ∈ S, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
              C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
          then (1/2:ℝ)^a.sum else 0) :=
          Summable.tsum_le_tsum hpt hsumBad hHasSum.summable
      _ = ∑ p ∈ S, (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
              C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
          then (1/2:ℝ)^a.sum else 0)) := hHasSum.tsum_eq
  have htot : (∑ p ∈ S, (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
      |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
        C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
    then (1/2:ℝ)^a.sum else 0))) ≤ (n:ℝ)^2 * (n:ℝ)^(-A-4) := by
    calc (∑ p ∈ S, (∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(intervalSum a p.1 p.2 : ℝ) - 2 * ((p.2:ℝ) - (p.1:ℝ))| >
            C * (Real.sqrt (((p.2:ℝ) - (p.1:ℝ)) * Real.log n) + Real.log n)
        then (1/2:ℝ)^a.sum else 0)))
        ≤ ∑ p ∈ S, (n:ℝ)^(-A-4) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpmem : p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2) := by
            rw [← hSdef]; exact hp
          have hp1 : 1 ≤ p.1 := by
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpmem
            exact hpmem.1.1.1
          have hp2 : p.1 ≤ p.2 := by
            rw [Finset.mem_filter] at hpmem
            exact hpmem.2
          have hp3 : p.2 ≤ n := by
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpmem
            exact hpmem.1.2.2
          exact hper p.1 p.2 hp1 hp2 hp3
      _ = S.card * (n:ℝ)^(-A-4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n:ℝ)^2 * (n:ℝ)^(-A-4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : (S.card : ℝ) ≤ (n:ℝ)^2 := by
            have h2 : (S.card : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hScard
            have h3 : ((n ^ 2 : ℕ) : ℝ) = (n:ℝ)^2 := by push_cast; ring
            rw [h3] at h2
            exact h2
          exact h1
  calc (∑' a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0))
      ≤ (n:ℝ)^2 * (n:ℝ)^(-A-4) := le_trans hbad htot
    _ = (n:ℝ)^(-A-2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
        congr 1
        push_cast
        ring
    _ ≤ (n:ℝ)^(-A-1) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- Proposition 1.14, Proposition 1.17 and Proposition 7.1 now live in
`Collatz.TaoFourier` (their proofs need the §7 machinery, and this file
cannot import it). -/

theorem fourierCoeff_eq_syracChar (n : ℕ) (ξ : ZMod (3 ^ n)) :
    fourierCoeff n ξ = syracChar n ξ := by
  have hQ : ∀ k : ℕ, Summable (fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) ∧
      (∑' b : List ℕ, (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)) = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · apply summable_of_ne_finset_zero (s := {[]})
        intro b hb
        simp only [Finset.mem_singleton] at hb
        by_cases hbl : b.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hbl) hb
        · simp [hbl]
      · rw [tsum_eq_single []]
        · simp
        · intro b hb
          by_cases hbl : b.length = 0
          · exact absurd (List.length_eq_zero_iff.mp hbl) hb
          · simp [hbl]
    | succ k ih =>
      have hsumG : Summable (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
          (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) := by
        apply summable_mul_of_summable_norm
          (f := fun x : ℕ => (1 / 2 : ℝ) ^ x)
          (g := fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)
        · have heq : (fun x : ℕ => ‖(1 / 2 : ℝ) ^ x‖) = (fun x : ℕ => (1 / 2 : ℝ) ^ x) := by
            funext x
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [heq]
          exact summable_geometric_two
        · have heq : (fun b : List ℕ => ‖if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0‖)
              = (fun b : List ℕ => if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) := by
            funext b
            by_cases hb : b.length = k
            · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · rw [ite_eq_right hb, norm_zero]
          rw [heq]
          exact ih.1
      have hi : Function.Injective
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro ⟨p, hp⟩ ⟨q, hq⟩ h
        dsimp only at h
        injection h with h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
      have hf : Function.support (fun a : List ℕ => if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) ⊆
          Set.range (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro a ha
        have hne : (if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
        by_cases hlen : a.length = k + 1
        · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
            cases a with
            | nil => simp at hlen
            | cons x b => exact ⟨x, b, rfl⟩
          have hb : b.length = k := by
            have h2 : (x :: b).length = k + 1 := hlen
            simpa using h2
          have hGne : (1 / 2 : ℝ) ^ x *
              (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0) ≠ 0 := by
            rw [ite_eq_left hb]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
          exact ⟨⟨(x, b), hGne⟩, rfl⟩
        · exact absurd (ite_eq_right hlen) hne
      have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)),
          (if ((fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).length = k + 1
            then (1 / 2 : ℝ) ^ ((fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).sum else 0)
          = (1 / 2 : ℝ) ^ x.1.1 *
            (if x.1.2.length = k then (1 / 2 : ℝ) ^ x.1.2.sum else 0) := by
        intro ⟨p, hp⟩
        have hpne : (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0) ≠ 0 := hp
        have hplen : p.2.length = k := by
          by_contra hcon
          apply hpne
          rw [ite_eq_right hcon, mul_zero]
        show (if (p.1 :: p.2).length = k + 1 then (1 / 2 : ℝ) ^ (p.1 :: p.2).sum else 0) =
          (1 / 2 : ℝ) ^ p.1 * (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)
        rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.sum_cons, pow_add]
      have hval : (∑' a : List ℕ, (if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0))
          = ∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) :=
        tsum_eq_tsum_of_ne_zero_bij
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg
      have hsumF : Summable (fun a : List ℕ => if a.length = k + 1 then (1 / 2 : ℝ) ^ a.sum else 0) := by
        obtain ⟨s, hs⟩ := hsumG
        exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
          (fun p : Function.support (fun p : ℕ × List ℕ => (1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
      have hprod : (∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
            (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0))) = 2 * 2 ^ k := by
        have htsum : (∑' p : ℕ × List ℕ, ((1 / 2 : ℝ) ^ p.1 *
              (if p.2.length = k then (1 / 2 : ℝ) ^ p.2.sum else 0)))
            = (∑' x : ℕ, (1 / 2 : ℝ) ^ x) *
              (∑' b : List ℕ, (if b.length = k then (1 / 2 : ℝ) ^ b.sum else 0)) :=
          (Summable.tsum_mul_tsum summable_geometric_two ih.1 hsumG).symm
        rw [htsum, tsum_geometric_two, ih.2]
      refine ⟨hsumF, ?_⟩
      rw [hval, hprod, pow_succ]
      ring

  have hchar : ∀ x : ZMod (3 ^ n), ‖ZMod.stdAddChar x‖ = 1 := by
    intro x
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  have hfib : ∀ Y : ZMod (3 ^ n), Summable (fun a : List ℕ =>
      if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0) := by
    intro Y
    apply Summable.of_nonneg_of_le (f := fun a : List ℕ => if a.length = n then (1 / 2 : ℝ) ^ a.sum else 0)
    · intro a; split_ifs <;> positivity
    · intro a
      by_cases h : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y
      · rw [ite_eq_left h, ite_eq_left h.1]
      · rw [ite_eq_right h]; split_ifs <;> positivity
    · exact (hQ n).1
  have hU : Summable (Function.uncurry (fun Y : ZMod (3 ^ n) => fun a : List ℕ =>
      ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ))) := by
    apply Summable.of_norm_bounded (g := fun p : ZMod (3 ^ n) × List ℕ => if p.2.length = n then (1 / 2 : ℝ) ^ p.2.sum else 0)
    · have h := summable_mul_of_summable_norm
        (f := fun _ : ZMod (3 ^ n) => (1 : ℝ))
        (g := fun a : List ℕ => if a.length = n then (1 / 2 : ℝ) ^ a.sum else 0)
        (by
          show Summable (fun _ : ZMod (3 ^ n) => ‖(1 : ℝ)‖)
          have heq : (fun _ : ZMod (3 ^ n) => ‖(1 : ℝ)‖) = fun _ : ZMod (3 ^ n) => (1 : ℝ) := by
            funext x; exact norm_one
          rw [heq]
          apply summable_of_ne_finset_zero (s := Finset.univ)
          intro x hx
          exact absurd hx (by simp))
        (by
          show Summable (fun a : List ℕ => ‖if a.length = n then (1 / 2 : ℝ) ^ a.sum else 0‖)
          have heq : (fun a : List ℕ => ‖if a.length = n then (1 / 2 : ℝ) ^ a.sum else 0‖)
              = (fun a : List ℕ => if a.length = n then (1 / 2 : ℝ) ^ a.sum else 0) := by
            funext a
            by_cases ha : a.length = n
            · rw [ite_eq_left ha, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · rw [ite_eq_right ha, norm_zero]
          rw [heq]; exact (hQ n).1)
      simpa using h
    · intro p
      show ‖ZMod.stdAddChar (-(p.1 * ξ)) * ((if p.2.length = n ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ syracVal p.2 n = p.1 then (1 / 2 : ℝ) ^ p.2.sum else 0 : ℝ) : ℂ)‖ ≤
        (if p.2.length = n then (1 / 2 : ℝ) ^ p.2.sum else 0)
      rw [norm_mul, hchar, one_mul, Complex.norm_real]
      by_cases h : p.2.length = n ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ syracVal p.2 n = p.1
      · rw [ite_eq_left h, ite_eq_left h.1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [ite_eq_right h, norm_zero]
        split_ifs <;> positivity
  have hrow : ∀ Y : ZMod (3 ^ n), Summable (fun a : List ℕ =>
      ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ)) := by
    intro Y
    apply Summable.mul_left
    exact Complex.summable_ofReal.mpr (hfib Y)
  have hcol : ∀ a : List ℕ, Summable (fun Y : ZMod (3 ^ n) =>
      ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ)) := by
    intro a
    apply summable_of_ne_finset_zero (s := Finset.univ)
    intro Y hY
    exact absurd hY (by simp)
  have hinner : ∀ a : List ℕ, (∑' Y : ZMod (3 ^ n),
      ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ))
      = (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then ((1 / 2 : ℂ) ^ a.sum) * ZMod.stdAddChar (-(ξ * syracVal a n)) else 0) := by
    intro a
    rw [tsum_eq_sum (s := Finset.univ) (by simp)]
    by_cases hPc : a.length = n ∧ ∀ x ∈ a, 1 ≤ x
    · have hcond : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = syracVal a n := ⟨hPc.1, hPc.2, rfl⟩
      rw [Finset.sum_eq_single (syracVal a n)]
      · show ZMod.stdAddChar (-(syracVal a n * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = syracVal a n then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ) =
          (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then ((1 / 2 : ℂ) ^ a.sum) * ZMod.stdAddChar (-(ξ * syracVal a n)) else 0)
        rw [ite_eq_left hcond, ite_eq_left hPc]
        push_cast
        rw [mul_comm (syracVal a n) ξ]
        exact mul_comm _ _
      · intro Y _ hY
        show ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ) = 0
        rw [ite_eq_right (fun h => hY h.2.2.symm), Complex.ofReal_zero, mul_zero]
      · intro hcon
        exact (hcon (Finset.mem_univ _)).elim
    · rw [ite_eq_right hPc]
      apply Finset.sum_eq_zero
      intro Y _
      show ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ) = 0
      rw [ite_eq_right (fun h => hPc ⟨h.1, h.2.1⟩), Complex.ofReal_zero, mul_zero]
  calc fourierCoeff n ξ
      = ∑' Y : ZMod (3 ^ n), ZMod.stdAddChar (-(Y * ξ)) * ((syracProb n Y : ℝ) : ℂ) := by
        unfold fourierCoeff
        rw [ZMod.dft_apply]
        simp only [smul_eq_mul]
        exact (tsum_eq_sum (s := Finset.univ) (f := fun Y : ZMod (3 ^ n) => ZMod.stdAddChar (-(Y * ξ)) * ((syracProb n Y : ℝ) : ℂ)) (by simp)).symm
    _ = ∑' Y : ZMod (3 ^ n), ∑' a : List ℕ, ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ) := by
        apply tsum_congr
        intro Y
        simp only [syracProb, Complex.ofReal_tsum]
        rw [← tsum_mul_left]
    _ = ∑' a : List ℕ, ∑' Y : ZMod (3 ^ n), ZMod.stdAddChar (-(Y * ξ)) * ((if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum else 0 : ℝ) : ℂ) :=
        (Summable.tsum_comm' hU hrow hcol).symm
    _ = ∑' a : List ℕ, (if a.length = n ∧ ∀ x ∈ a, 1 ≤ x then ((1 / 2 : ℂ) ^ a.sum) * ZMod.stdAddChar (-(ξ * syracVal a n)) else 0) := by
        apply tsum_congr
        intro a
        exact hinner a
    _ = syracChar n ξ := by
        simp only [syracChar]

end Collatz.TaoMixing

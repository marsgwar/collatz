import Collatz.TaoSyracuse
import Mathlib.Analysis.Fourier.ZMod

open Classical
open Collatz.TaoSyracuse
open scoped BigOperators

/-!
# Tao 2019, slice 2: fine-scale mixing of Syracuse offsets (§6)

All theorems stated, proofs pending (`sorry`). Check with
`lake env lean Collatz/TaoMixing.lean` — 0 errors, only `sorry` warnings.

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
theorem syracVal_prefix_injective {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k l : ℕ, k + 1 ≤ n →
      (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2)
        - (99 / 100) * C ^ 2 * Real.log n →
      ∀ a b : List ℕ, a.length = n → b.length = n →
        (∀ x ∈ a, 1 ≤ x) → (∀ x ∈ b, 1 ≤ x) →
        goodPrefix C n k a → goodPrefix C n k b →
        (a.take (k + 1)).sum = l → (b.take (k + 1)).sum = l →
        syracVal (a.take (k + 1)) n = syracVal (b.take (k + 1)) n →
        a.take (k + 1) = b.take (k + 1) := by
  sorry

/-- Collision (Rényi-2) bound for the low part: the squared probabilities
sum to at most `2^-l`, since at most one good prefix hits each residue. -/
theorem collision_bound {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k l : ℕ, k + 1 ≤ n →
      (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2)
        - (99 / 100) * C ^ 2 * Real.log n →
      ∑ Y : ZMod (3 ^ n), (lowProb n k l C Y) ^ 2 ≤ (1 / 2 : ℝ) ^ l := by
  sorry

/-- The good event has nearly full probability (6.3). Needs Lemma 2.2. -/
theorem good_event_compl :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ≤ n →
      ∑' a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0)
        ≤ (n : ℝ) ^ (-A - 1) := by
  sorry

/-- Proposition 1.14 in the regime `0.9n ≤ m ≤ n` (6.1). -/
theorem prop_1_14_narrow :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → 9 * n ≤ 10 * m → m ≤ n →
      osc m n (syracProb n) ≤ C * (m : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.14 (fine-scale mixing of `n`-Syracuse offsets). -/
theorem prop_1_14 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      osc m n (syracProb n) ≤ C * (m : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.17 (decay of the characteristic function). -/
theorem prop_1_17 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n),
      ξ.val % 3 ≠ 0 → ‖fourierCoeff n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  sorry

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


/-- Proposition 7.1 (key Fourier decay estimate, §7 — Slice 3 target). -/
theorem prop_7_1 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n),
      ξ.val % 3 ≠ 0 → ‖syracChar n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  sorry

#print axioms prop_1_14

end Collatz.TaoMixing

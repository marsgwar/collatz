import Collatz
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic

namespace Collatz.Terras

/-!
# Terras's Stopping-Time Density Theorem

Formalizes Terras (1976): the set of positive integers with finite stopping time
has natural density `1`.

The proof has three ingredients, all transferred from the already-proved
`Collatz.lean` where possible:

1. The affine formula `C^m(2^m * q + r) = 3^(oddCount m r) * q + C^m(r)` plus a
   uniform bound on the remainder gives a drop criterion: any `n` past a
   threshold whose residue mod `2^k` is contracting has finite stopping time.
2. The parity-vector bijection (already proved over `ZMod (2^m)`) gives the
   count of residues with exactly `c` odd steps: `Nat.choose k c`.
3. A binomial tail bound: since `log 2 / log 3 ≈ 0.63 > 1/2`, the proportion
   of contracting residues tends to `1` as `k → ∞`.
-/

/-! ### 1. The compressed Collatz map on ℕ and agreement with `C` -/

/-- Compressed Collatz map on naturals: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `T` agrees with the integer map `C` under the cast `ℕ → ℤ`. -/
lemma T_cast (n : ℕ) : (T n : ℤ) = C (n : ℤ) := by
  unfold T C
  by_cases h : n % 2 = 0
  · have hev : Even (n : ℤ) := by
      rw [Int.even_natCast, Nat.even_iff]
      exact h
    simp only [h, hev, ↓reduceIte]
    omega
  · have hne : ¬ Even (n : ℤ) := by
      rw [Int.even_natCast, Nat.even_iff]
      omega
    have h1 : n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
      omega
    simp only [h, hne, ↓reduceIte]
    omega

/-- Iterates of `T` agree with iterates of `C` under the cast `ℕ → ℤ`. -/
lemma iterate_cast (i n : ℕ) : ((T^[i] n : ℕ) : ℤ) = C_iter i (n : ℤ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', T_cast, ih]
    exact (Function.iterate_succ_apply' C i (n : ℤ)).symm

/-- Parity of the `i`-th iterate agrees between `T` (on `ℕ`) and `C` (on `ℤ`). -/
lemma parity_cast (i n : ℕ) :
    decide ((T^[i] n) % 2 = 1) = decide (C_iter i (n : ℤ) % 2 = 1) := by
  rw [← iterate_cast, decide_eq_decide]
  omega

/-- Number of odd steps in the first `k` iterations starting at `n`. -/
def oddSteps (k n : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => (T^[i] n) % 2 = 1)).card

/-- `oddSteps` agrees with the integer `oddCount` under the cast `ℕ → ℤ`. -/
lemma oddSteps_eq_oddCount (k n : ℕ) : oddSteps k n = oddCount k (n : ℤ) := by
  have hset : (Finset.range k).filter (fun i => (T^[i] n) % 2 = 1)
      = (Finset.range k).filter (fun i => decide (C_iter i (n : ℤ) % 2 = 1)) := by
    apply Finset.filter_congr
    intro i _
    rw [decide_eq_true_eq]
    exact decide_eq_decide.mp (parity_cast i n)
  unfold oddSteps oddCount
  rw [hset]

/-- The `k`-step parity vector of `n`, where bit `i` is `1` iff `T^[i] n` is odd.

Note: the sketch stated this with values in `ZMod 2`; we use `Bool` instead, to
match the already-proved bijection `parityVec_bijective` in `Collatz.lean`
(`ZMod (2^m) → (Fin m → Bool)`). The two are the same bits. -/
def parityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide ((T^[i] n) % 2 = 1)

/-- The `ℕ` parity vector agrees with the `ZMod` parity vector of `Collatz.lean`. -/
lemma parityVec_eq (k n : ℕ) :
    parityVec k n = Collatz.parityVec k (n : ZMod (2 ^ k)) := by
  funext i
  show decide ((T^[i.val] n) % 2 = 1)
      = decide (C_iter i.val ((n : ZMod (2 ^ k)).val : ℤ) % 2 = 1)
  rw [ZMod.val_natCast]
  have h : (n : ℤ) ≡ ((n % 2 ^ k : ℕ) : ℤ) [ZMOD (2 ^ k : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-((n / 2 ^ k : ℕ) : ℤ), ?_⟩
    have hdiv : (n : ℤ) = (2 : ℤ) ^ k * ((n / 2 ^ k : ℕ) : ℤ) + ((n % 2 ^ k : ℕ) : ℤ) := by
      have hdm := Nat.div_add_mod n (2 ^ k)
      exact_mod_cast hdm.symm
    linear_combination -hdiv
  rw [parity_cast, C_iter_parity_eq i.isLt h]

/-- **Terras's Periodicity Lemma:**
The `k`-step parity vector depends only on `n mod 2^k`. -/
theorem parityVec_periodic (k n m : ℕ) (h : n ≡ m [MOD 2 ^ k]) :
    parityVec k n = parityVec k m := by
  rw [parityVec_eq, parityVec_eq, (ZMod.natCast_eq_natCast_iff n m (2 ^ k)).mpr h]

/-- **Terras's Bijection Theorem (1976), ℕ version:**
Modulo `2^k`, the parity vector map `n ↦ parityVec k n` is a bijection between
`Fin (2 ^ k)` and `(Fin k → Bool)`.
Consequently, every binary vector of length `k` occurs with exact frequency `1 / 2^k`. -/
theorem parityVec_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => parityVec k r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hab' : parityVec k a.val = parityVec k b.val := hab
    rw [parityVec_eq, parityVec_eq] at hab'
    have hcast : (a.val : ZMod (2 ^ k)) = (b.val : ZMod (2 ^ k)) :=
      (Collatz.parityVec_bijective k).injective hab'
    have hmod : a.val ≡ b.val [MOD 2 ^ k] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod a.isLt b.isLt)
  · have h1 : Fintype.card (Fin (2 ^ k)) = 2 ^ k := Fintype.card_fin _
    have h2 : Fintype.card (Fin k → Bool) = 2 ^ k := by
      rw [Fintype.card_pi]
      simp [Fintype.card_bool]
    rw [h1, h2]

/-- Counting a `Fin k`-indexed predicate over `Finset.univ` is the same as
counting it over `Finset.range k`. -/
lemma card_filter_fin (k : ℕ) (p : ℕ → Prop) [DecidablePred p] (q : Fin k → Prop)
    [DecidablePred q] (h : ∀ i : Fin k, q i ↔ p i.val) :
    ((Finset.univ : Finset (Fin k)).filter q).card = ((Finset.range k).filter p).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨Finset.mem_range.mpr i.isLt, (h i).mp hi⟩
  · intro a₁ _ a₂ _ hab
    exact Fin.ext hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h ⟨j, hj.1⟩).mpr hj.2

/-- Corollary: The number of residues `r < 2^k` with exactly `c` odd steps
in the first `k` iterations is `Nat.choose k c`. -/
theorem card_residues_with_oddSteps (k c : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun r => oddSteps k r = c)).card = Nat.choose k c := by
  have hodd : ∀ r : ℕ, oddSteps k r
      = (Finset.univ.filter (fun i => parityVec k r i = true)).card := by
    intro r
    have h := card_filter_fin k (fun i => (T^[i] r) % 2 = 1)
      (fun i => parityVec k r i = true) (fun i => by
        show (parityVec k r i = true) ↔ ((T^[i.val] r) % 2 = 1)
        simp only [parityVec, decide_eq_true_eq])
    unfold oddSteps
    exact h.symm
  calc ((Finset.range (2 ^ k)).filter (fun r => oddSteps k r = c)).card
      = ((Finset.powersetCard c (Finset.univ : Finset (Fin k)))).card := by
        apply Finset.card_bij
          (fun r _ => Finset.univ.filter (fun i => parityVec k r i = true))
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          simp only [Finset.mem_powersetCard]
          rw [← hodd r]
          exact ⟨Finset.subset_univ _, hr.2⟩
        · intro a₁ ha₁ a₂ ha₂ h
          simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
          have hpar : parityVec k a₁ = parityVec k a₂ := by
            funext i
            have hi1 : (parityVec k a₁ i = true)
                ↔ i ∈ Finset.univ.filter (fun j => parityVec k a₁ j = true) := by simp
            have hi2 : (parityVec k a₂ i = true)
                ↔ i ∈ Finset.univ.filter (fun j => parityVec k a₂ j = true) := by simp
            rw [h] at hi1
            have hiff : (parityVec k a₁ i = true) ↔ (parityVec k a₂ i = true) :=
              hi1.trans hi2.symm
            cases hv1 : parityVec k a₁ i <;> cases hv2 : parityVec k a₂ i
            · rfl
            · exact absurd (hiff.mpr hv2) (by simp [hv1])
            · exact absurd (hiff.mp hv1) (by simp [hv2])
            · rfl
          have hinj := (parityVec_bijective k).injective
          have hfin : (⟨a₁, ha₁.1⟩ : Fin (2 ^ k)) = ⟨a₂, ha₂.1⟩ := by
            apply hinj
            exact hpar
          exact congrArg Fin.val hfin
        · intro s hs
          simp only [Finset.mem_powersetCard] at hs
          obtain ⟨r, hr⟩ := (parityVec_bijective k).surjective (fun i => decide (i ∈ s))
          refine ⟨r.val, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨r.isLt, ?_⟩
            rw [hodd r.val]
            have hset : Finset.univ.filter (fun i => parityVec k r.val i = true) = s := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hi : parityVec k r.val i = decide (i ∈ s) := congrFun hr i
              rw [hi, decide_eq_true_eq]
            rw [hset]
            exact hs.2
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hi : parityVec k r.val i = decide (i ∈ s) := congrFun hr i
            rw [hi, decide_eq_true_eq]
    _ = Nat.choose k c := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Stopping Time and the Affine Drop Condition -/

/-- Predicate asserting that `n` has a finite stopping time:
there exists `k ≥ 1` such that `T^[k] n < n`. -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ k ≥ 1, T^[k] n < n

/-- The stopping time `σ(n)` as the infimum of `k ≥ 1` with `T^[k] n < n`
(takes value `0` if no such `k` exists). -/
noncomputable def stoppingTime (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ T^[k] n < n}

/-- One step of `T` at most doubles its input. -/
lemma T_le_two_mul (n : ℕ) : T n ≤ 2 * n := by
  unfold T
  by_cases h : n % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

/-- Iterating `T` at most multiplies by `2^k`. -/
lemma iterate_le (k n : ℕ) : T^[k] n ≤ 2 ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc T (T^[k] n) ≤ 2 * (T^[k] n) := T_le_two_mul _
      _ ≤ 2 * (2 ^ k * n) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * n := by rw [pow_succ]; ring

/-- **Terras's affine formula on `ℕ`**, transferred from `C_iter_affine`:
`T^[k] (2^k * q + r) = 3^(oddSteps k r) * q + T^[k] r`. -/
lemma affine_nat (k q r : ℕ) :
    T^[k] (2 ^ k * q + r) = 3 ^ (oddSteps k r) * q + T^[k] r := by
  have h := C_iter_affine k (q : ℤ) (r : ℤ)
  rw [← oddSteps_eq_oddCount] at h
  have hcast : ((T^[k] (2 ^ k * q + r) : ℕ) : ℤ)
      = ((3 ^ (oddSteps k r) * q + T^[k] r : ℕ) : ℤ) := by
    push_cast
    rw [iterate_cast, iterate_cast]
    push_cast
    exact h
  exact_mod_cast hcast

/-- Drop lemma in quotient form: if the residue `r` is contracting and the
quotient `q` is at least `4^k` (so it dominates the affine remainder
`T^[k] r < 4^k`), then `T^[k]` drops below its input. -/
lemma affine_drop_of_quotient (k q r : ℕ)
    (h_contr : 3 ^ (oddSteps k r) < 2 ^ k) (h_r : r < 2 ^ k) (h_q : 4 ^ k ≤ q) :
    T^[k] (2 ^ k * q + r) < 2 ^ k * q + r := by
  rw [affine_nat]
  have hT : T^[k] r < 4 ^ k := by
    calc T^[k] r ≤ 2 ^ k * r := iterate_le k r
      _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left h_r (by positivity)
      _ = 4 ^ k := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
  have hc : 3 ^ (oddSteps k r) ≤ 2 ^ k - 1 := Nat.le_pred_of_lt h_contr
  have h1 : 3 ^ (oddSteps k r) * q ≤ (2 ^ k - 1) * q := Nat.mul_le_mul_right q hc
  have h2 : (2 ^ k - 1) * q + q = 2 ^ k * q := by
    rw [Nat.sub_mul, one_mul,
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left q (by positivity : 0 < 2 ^ k))]
  omega

/-- **Affine Drop Criterion (corrected):**
If `3^(oddSteps k (n % 2^k)) < 2^k` and `n ≥ 8^k`, then `T^[k] n < n`
(so `n` has finite stopping time).

The sketch stated this with the hypothesis `(h_large : ∃ N₀ : ℕ, N₀ ≤ n)`,
which is vacuous (take `N₀ = 0`), making the stated theorem false: contraction
alone does not imply stopping. The genuine hypothesis is the explicit bound
`n ≥ 8^k = 2^k * 4^k`: writing `n = 2^k * q + r` gives `q ≥ 4^k`, and
`4^k` dominates the affine remainder `T^[k] r < 4^k` for `r < 2^k`. -/
theorem affine_drop_implies_stopping (k n : ℕ) (hk : 1 ≤ k)
    (h_contr : 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k)
    (h_large : 8 ^ k ≤ n) :
    HasFiniteStoppingTime n := by
  refine ⟨k, hk, ?_⟩
  have hn : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  rw [hn]
  apply affine_drop_of_quotient k (n / 2 ^ k) (n % 2 ^ k) h_contr
    (Nat.mod_lt _ (by positivity))
  have h8 : (8 : ℕ) ^ k = 2 ^ k * 4 ^ k := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]
  have h1 : 2 ^ k * 4 ^ k ≤ n := by rw [← h8]; exact h_large
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ k)).mpr (by rw [mul_comm]; exact h1)

/-! ### 3. Natural Density and Terras's Density Theorem -/

/-- Upper asymptotic density of a set `S : Set ℕ`. -/
noncomputable def upperDensity (S : Set ℕ) [DecidablePred (· ∈ S)] : ℝ :=
  Filter.limsup
    (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ))
    Filter.atTop

/-- Lower asymptotic density of a set `S : Set ℕ`. -/
noncomputable def lowerDensity (S : Set ℕ) [DecidablePred (· ∈ S)] : ℝ :=
  Filter.liminf
    (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ))
    Filter.atTop

/-- A set `S : Set ℕ` has natural density `d` if both its lower and upper
asymptotic densities equal `d`. -/
def HasNaturalDensity (S : Set ℕ) [DecidablePred (· ∈ S)] (d : ℝ) : Prop :=
  lowerDensity S = d ∧ upperDensity S = d

/-- The number of odd steps in the first `k` iterations is at most `k`. -/
lemma oddSteps_le (k r : ℕ) : oddSteps k r ≤ k := by
  unfold oddSteps
  calc ((Finset.range k).filter (fun i => (T^[i] r) % 2 = 1)).card
      ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range _

/-- Threshold lemma: `2^k ≤ 3^c` forces `3k ≤ 5c`, since `27 < 32`:
raising `2^k ≤ 3^c` to the 5th power gives `32^k ≤ 243^c`, while
`5c < 3k` would give `243^c < 27^k < 32^k`. -/
lemma pow_two_le_pow_three_imp (k c : ℕ) (h : 2 ^ k ≤ 3 ^ c) : 3 * k ≤ 5 * c := by
  by_contra hlt
  rw [not_le] at hlt
  have hk : 0 < k := by omega
  have h1 : (32 : ℕ) ^ k ≤ 243 ^ c := by
    have h5 : (2 ^ k) ^ 5 ≤ (3 ^ c) ^ 5 := pow_le_pow_left₀ (Nat.zero_le _) h 5
    have e1 : (2 ^ k : ℕ) ^ 5 = 32 ^ k := by
      rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
      congr 1
      ring
    have e2 : (3 ^ c : ℕ) ^ 5 = 243 ^ c := by
      rw [← pow_mul, show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_mul]
      congr 1
      ring
    rw [e1, e2] at h5
    exact h5
  have h2 : (243 : ℕ) ^ c < 32 ^ k := by
    calc (243 : ℕ) ^ c = 3 ^ (5 * c) := by
          rw [show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_mul]
      _ < 3 ^ (3 * k) := pow_lt_pow_right₀ (by norm_num) hlt
      _ = 27 ^ k := by
          rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]
      _ < 32 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  exact lt_irrefl _ (h1.trans_lt h2)

/-- The tail count is exponentially small: the number of residues `r < 2^k`
with `3^(oddSteps k r) ≥ 2^k` is at most `3^k / 2^(3k/5)`. The proof
decomposes the tail by fiber (`card_residues_with_oddSteps`), keeps only
indices with `3k ≤ 5c` (threshold lemma), and weights each term by
`2^c ≥ 2^(3k/5)` against the binomial sum `∑ choose k c * 2^c = 3^k`. -/
lemma tail_card_le (k : ℕ) :
    (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℝ)
      ≤ (3 : ℝ) ^ k / 2 ^ ((3 : ℝ) * k / 5) := by
  -- Step 1: fiber decomposition of the tail count.
  have hdecomp : ((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card
      = ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 2 ^ k ≤ 3 ^ c), Nat.choose k c := by
    have h1 : ((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card
        = ∑ c ∈ Finset.range (k + 1),
            (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).filter
              (fun r => oddSteps k r = c)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro r _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (oddSteps_le k r))
    have h2 : ∀ c ∈ Finset.range (k + 1),
        (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).filter
          (fun r => oddSteps k r = c)).card
        = if 2 ^ k ≤ 3 ^ c then Nat.choose k c else 0 := by
      intro c _
      by_cases hcc : 2 ^ k ≤ 3 ^ c
      · simp only [hcc, ↓reduceIte]
        have hsub : ((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).filter
              (fun r => oddSteps k r = c)
            = (Finset.range (2 ^ k)).filter (fun r => oddSteps k r = c) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, -⟩, hodd⟩
            exact ⟨h1, hodd⟩
          · rintro ⟨h1, hodd⟩
            exact ⟨⟨h1, by rw [hodd]; exact hcc⟩, hodd⟩
        rw [hsub, card_residues_with_oddSteps]
      · simp only [hcc, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        obtain ⟨⟨-, h2k⟩, hodd⟩ := hr
        exact hcc (by rw [hodd] at h2k; exact h2k)
    calc ((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card
        = ∑ c ∈ Finset.range (k + 1),
            (if 2 ^ k ≤ 3 ^ c then Nat.choose k c else 0) := by
          rw [h1]
          exact Finset.sum_congr rfl h2
      _ = ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 2 ^ k ≤ 3 ^ c), Nat.choose k c := by
          rw [Finset.sum_filter]
  -- Step 2: restrict the sum to `3k ≤ 5c` (a superset of the tail indices).
  have hsub : (Finset.range (k + 1)).filter (fun c => 2 ^ k ≤ 3 ^ c)
      ⊆ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
    exact ⟨hc.1, pow_two_le_pow_three_imp k c hc.2⟩
  have hle1 : ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 2 ^ k ≤ 3 ^ c), (Nat.choose k c : ℝ)
      ≤ ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c), (Nat.choose k c : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => by positivity)
  -- Step 3: weighted bound.
  have hweight : ∀ c ∈ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c),
      (Nat.choose k c : ℝ) ≤ (Nat.choose k c : ℝ) * (2 : ℝ) ^ c / 2 ^ ((3 : ℝ) * k / 5) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    have h2c : (2 : ℝ) ^ ((3 : ℝ) * k / 5) ≤ (2 : ℝ) ^ c := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hcast : (3 : ℝ) * k ≤ 5 * c := by exact_mod_cast hc.2
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
      linarith [hcast]
    have hpos : (0 : ℝ) < 2 ^ ((3 : ℝ) * k / 5) := Real.rpow_pos_of_pos (by norm_num) _
    calc (Nat.choose k c : ℝ) = (Nat.choose k c : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Nat.choose k c : ℝ) * ((2 : ℝ) ^ c / 2 ^ ((3 : ℝ) * k / 5)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hpos]
          simpa using h2c
      _ = (Nat.choose k c : ℝ) * (2 : ℝ) ^ c / 2 ^ ((3 : ℝ) * k / 5) := by ring
  have hle2 : ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c), (Nat.choose k c : ℝ)
      ≤ (3 : ℝ) ^ k / 2 ^ ((3 : ℝ) * k / 5) := by
    calc ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c), (Nat.choose k c : ℝ)
        ≤ ∑ c ∈ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c),
            ((Nat.choose k c : ℝ) * (2 : ℝ) ^ c / 2 ^ ((3 : ℝ) * k / 5)) :=
          Finset.sum_le_sum hweight
      _ = (∑ c ∈ (Finset.range (k + 1)).filter (fun c => 3 * k ≤ 5 * c),
            (Nat.choose k c : ℝ) * (2 : ℝ) ^ c) / 2 ^ ((3 : ℝ) * k / 5) := by
          rw [Finset.sum_div]
      _ ≤ (∑ c ∈ Finset.range (k + 1), (Nat.choose k c : ℝ) * (2 : ℝ) ^ c)
            / 2 ^ ((3 : ℝ) * k / 5) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun c _ _ => by positivity)
      _ = (3 : ℝ) ^ k / 2 ^ ((3 : ℝ) * k / 5) := by
          congr 1
          have h3 := add_pow (2 : ℝ) 1 k
          rw [show (2 : ℝ) + 1 = 3 by norm_num] at h3
          rw [h3]
          apply Finset.sum_congr rfl
          intro c _
          rw [one_pow, mul_one]
          ring
  -- Combine.
  rw [hdecomp]
  push_cast
  exact hle1.trans hle2

/-- **Binomial Tail Bound (Weak Law of Large Numbers for `Binomial(k, 1/2)`):**
Since `log 2 / log 3 ≈ 0.6309 > 1/2`, the proportion of binary vectors of length `k`
with `3^c < 2^k` (i.e. `c < k * log 2 / log 3`) tends to `1` as `k → ∞`. -/
theorem contracting_parity_density_tendsto_one :
    Filter.Tendsto
      (fun k : ℕ =>
        (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ) /
          ((2 ^ k : ℕ) : ℝ))
      Filter.atTop
      (nhds 1) := by
  -- The tail ratio is bounded by `ρ^k` with `ρ = 3 / (2 * 2^(3/5)) < 1`.
  set ρ : ℝ := 3 / (2 * 2 ^ (3 / 5 : ℝ)) with hρdef
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    positivity
  have hρ1 : ρ < 1 := by
    rw [hρdef, div_lt_one (by positivity : (0 : ℝ) < 2 * 2 ^ (3 / 5 : ℝ))]
    have hr : ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = 2 ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (3 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h5 : (3 : ℝ) ^ 5 < (2 * 2 ^ (3 / 5 : ℝ)) ^ 5 := by
      rw [mul_pow, hr]
      norm_num
    by_contra hle
    rw [not_lt] at hle
    have hle5 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (3 / 5 : ℝ)) hle 5
    linarith [h5, hle5]
  have hρtend : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  -- The tail ratio `T_k / 2^k` is at most `ρ^k`.
  have hratio : ∀ k : ℕ,
      (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℝ)
        / (2 ^ k : ℝ) ≤ ρ ^ k := by
    intro k
    have hT := tail_card_le k
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ h2k]
    have hρk : ρ ^ k * (2 : ℝ) ^ k = (3 : ℝ) ^ k / 2 ^ ((3 : ℝ) * k / 5) := by
      have e1 : (2 : ℝ) ^ ((3 : ℝ) * k / 5) = (2 ^ (3 / 5 : ℝ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [e1, hρdef, div_pow, mul_pow]
      have hne1 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (3 / 5 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [hρk]
    exact hT
  have hT0 : Filter.Tendsto
      (fun k : ℕ =>
        (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℝ)
          / (2 ^ k : ℝ))
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρtend
    · intro k
      positivity
    · intro k
      exact hratio k
  -- The contracting proportion is `1` minus the tail ratio.
  have hA : ∀ k : ℕ,
      (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
        = (2 : ℝ) ^ k
          - (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℝ) := by
    intro k
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.range (2 ^ k)) (p := fun r => 3 ^ (oddSteps k r) < 2 ^ k)
    have hnot : (Finset.range (2 ^ k)).filter (fun r => ¬ 3 ^ (oddSteps k r) < 2 ^ k)
        = (Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r)) := by
      apply Finset.filter_congr
      intro r _
      exact not_lt
    rw [hnot, Finset.card_range] at h
    have hcast : (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
        + (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℝ)
        = (2 : ℝ) ^ k := by
      exact_mod_cast h
    linarith
  have hpk : (fun k : ℕ =>
        (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ) /
          ((2 ^ k : ℕ) : ℝ))
      = fun k : ℕ => 1
          - (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℝ)
            / ((2 ^ k : ℕ) : ℝ) := by
    funext k
    have h := hA k
    have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff h2k, sub_mul, one_mul, div_mul_cancel₀ _ h2k]
    push_cast
    exact h
  rw [hpk]
  have h1 := Filter.Tendsto.const_sub 1 hT0
  simpa using h1

/-- For fixed `k ≥ 1`, every `n ≤ N` of the form `2^k * q + r` with `q ≥ 4^k`
and `r` a contracting residue has finite stopping time; there are
`(N / 2^k - 4^k) * A_k` such numbers. -/
lemma count_good_lower [DecidablePred HasFiniteStoppingTime] (k N : ℕ) (hk : 1 ≤ k) :
    (N / 2 ^ k - 4 ^ k)
        * ((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card
      ≤ ((Finset.Icc 1 N).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card := by
  classical
  set A : Finset ℕ := (Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)
    with hA
  set S : Finset (ℕ × ℕ) :=
    ((Finset.range (N / 2 ^ k)).filter (fun q => 4 ^ k ≤ q)) ×ˢ A with hS
  have hcardS : S.card = (N / 2 ^ k - 4 ^ k) * A.card := by
    rw [hS, Finset.card_product]
    congr 1
    have hext : (Finset.range (N / 2 ^ k)).filter (fun q => 4 ^ k ≤ q)
        = Finset.Ico (4 ^ k) (N / 2 ^ k) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact and_comm
    rw [hext, Nat.card_Ico]
  rw [← hcardS]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => 2 ^ k * p.1 + p.2)
  · -- the map lands in the good set
    intro p hp
    simp only [hS, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hq1, hq2⟩, hrA⟩ := hp
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hrA
    obtain ⟨hr1, hr2⟩ := hrA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- 1 ≤ 2^k * p.1 + p.2
      have h1 : 1 ≤ 2 ^ k * p.1 := by
        calc 1 ≤ 2 ^ k * 4 ^ k := by
              rw [← mul_pow]
              show (1 : ℕ) ≤ 8 ^ k
              exact Nat.one_le_pow k 8 (by norm_num)
          _ ≤ 2 ^ k * p.1 := Nat.mul_le_mul_left _ hq2
      omega
    · -- 2^k * p.1 + p.2 ≤ N
      have hq : p.1 + 1 ≤ N / 2 ^ k := hq1
      have h1 : 2 ^ k * (p.1 + 1) ≤ 2 ^ k * (N / 2 ^ k) := Nat.mul_le_mul_left _ hq
      have h2 : 2 ^ k * (N / 2 ^ k) ≤ N := by
        have hdm := Nat.div_add_mod N (2 ^ k)
        omega
      have h3 : 2 ^ k * p.1 + p.2 < 2 ^ k * (p.1 + 1) := by
        rw [mul_add, mul_one]
        omega
      omega
    · -- finite stopping time
      show HasFiniteStoppingTime (2 ^ k * p.1 + p.2)
      apply affine_drop_implies_stopping k _ hk
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
        exact hr2
      · have h8 : (8 : ℕ) ^ k = 2 ^ k * 4 ^ k := by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]
        rw [h8]
        calc 2 ^ k * 4 ^ k ≤ 2 ^ k * p.1 := Nat.mul_le_mul_left _ hq2
          _ ≤ 2 ^ k * p.1 + p.2 := Nat.le_add_right _ _
  · -- injectivity on S
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [hS, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    obtain ⟨⟨-, -⟩, hr1⟩ := hp₁
    obtain ⟨⟨-, -⟩, hr2⟩ := hp₂
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hq : p₁.1 = p₂.1 := by
      have heq' : 2 ^ k * p₁.1 + p₁.2 = 2 ^ k * p₂.1 + p₂.2 := heq
      have e1 := Nat.mul_add_div (show 0 < 2 ^ k by positivity) p₁.1 p₁.2
      have e2 := Nat.mul_add_div (show 0 < 2 ^ k by positivity) p₂.1 p₂.2
      have hdiv : (2 ^ k * p₁.1 + p₁.2) / 2 ^ k = (2 ^ k * p₂.1 + p₂.2) / 2 ^ k := by
        rw [heq']
      rw [e1, e2] at hdiv
      have d1 : p₁.2 / 2 ^ k = 0 := Nat.div_eq_of_lt hr1.1
      have d2 : p₂.2 / 2 ^ k = 0 := Nat.div_eq_of_lt hr2.1
      rw [d1, d2] at hdiv
      omega
    have hr : p₁.2 = p₂.2 := by
      have heq' : 2 ^ k * p₁.1 + p₁.2 = 2 ^ k * p₂.1 + p₂.2 := heq
      have e1 := Nat.mul_add_mod (2 ^ k) p₁.1 p₁.2
      have e2 := Nat.mul_add_mod (2 ^ k) p₂.1 p₂.2
      have hmod : (2 ^ k * p₁.1 + p₁.2) % 2 ^ k = (2 ^ k * p₂.1 + p₂.2) % 2 ^ k := by
        rw [heq']
      rw [e1, e2] at hmod
      rw [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hmod
      exact hmod
    exact Prod.ext hq hr

/-- **Terras's Stopping-Time Density Theorem (1976):**
The set of positive integers with finite stopping time has natural density `1`. -/
theorem terras_density_theorem [DecidablePred HasFiniteStoppingTime] :
    HasNaturalDensity {n : ℕ | HasFiniteStoppingTime n} 1 := by
  classical
  -- Step 1: the good proportion tends to 1.
  have htend : Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Pick k with the contracting proportion > 1 - ε/2.
    have hprop := contracting_parity_density_tendsto_one
    rw [Metric.tendsto_nhds] at hprop
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hprop (ε / 2) (by linarith))
    set k := max K 1 with hkdef
    have hk : 1 ≤ k := le_max_right _ _
    have hKk := hK k (le_max_left _ _)
    push_cast at hKk
    -- Pick N₀ with 2*8^k/N < ε/2 for N ≥ N₀.
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (8 : ℝ) ^ k) / (ε / 2))
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    -- N ≥ N₀ ≥ 1, so N > 0.
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h1 : (0 : ℝ) < (2 * (8 : ℝ) ^ k) / (ε / 2) := by positivity
      have hN0 : (0 : ℝ) < (N₀ : ℝ) := lt_trans h1 hN₀
      have hN0' : 0 < N₀ := by exact_mod_cast hN0
      have hN' : 0 < N := lt_of_lt_of_le hN0' hN
      exact_mod_cast hN'
    -- The real lower bound from the count.
    have hbound : ∀ M : ℕ, ((M : ℝ) - 2 * (8 : ℝ) ^ k) / (2 : ℝ) ^ k
        * (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
        ≤ (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ) := by
      intro M
      have hcount := count_good_lower k M hk
      have hcountR : (((M / 2 ^ k - 4 ^ k : ℕ) : ℝ))
          * (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
          ≤ (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ) := by
        exact_mod_cast hcount
      have hkey : ((M : ℝ) - 2 * (8 : ℝ) ^ k) / (2 : ℝ) ^ k
          ≤ ((M / 2 ^ k - 4 ^ k : ℕ) : ℝ) := by
        by_cases hcase : 4 ^ k ≤ M / 2 ^ k
        · have hcast : ((M / 2 ^ k - 4 ^ k : ℕ) : ℝ)
            = ((M / 2 ^ k : ℕ) : ℝ) - (4 : ℝ) ^ k := by
            rw [Nat.cast_sub hcase, Nat.cast_pow, Nat.cast_ofNat]
          rw [hcast]
          have hdiv : ((M : ℝ) - (2 : ℝ) ^ k) / (2 : ℝ) ^ k ≤ ((M / 2 ^ k : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
            have hdm := Nat.div_add_mod M (2 ^ k)
            have hmod : M % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
            have hmul : (2 : ℝ) ^ k * ((M / 2 ^ k : ℕ) : ℝ)
                = (M : ℝ) - ((M % 2 ^ k : ℕ) : ℝ) := by
              have hcast2 : (2 : ℝ) ^ k * ((M / 2 ^ k : ℕ) : ℝ)
                  + ((M % 2 ^ k : ℕ) : ℝ) = (M : ℝ) := by
                exact_mod_cast hdm
              linarith
            have hmodR : ((M % 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
              have hlt : ((M % 2 ^ k : ℕ) : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hmod
              linarith
            rw [mul_comm] at hmul
            linarith [hmul, hmodR]
          have hge : (4 : ℝ) ^ k
              ≤ (2 * (8 : ℝ) ^ k - (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
            have e : (4 : ℝ) ^ k * (2 : ℝ) ^ k = (8 : ℝ) ^ k := by
              rw [← mul_pow]
              norm_num
            rw [e]
            have h28 : (2 : ℝ) ^ k ≤ (8 : ℝ) ^ k :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) k
            linarith
          have e1 : ((M : ℝ) - 2 * (8 : ℝ) ^ k) / (2 : ℝ) ^ k
              = ((M : ℝ) - (2 : ℝ) ^ k) / (2 : ℝ) ^ k
                - (2 * (8 : ℝ) ^ k - (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by
            have h2kne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
            ring
          rw [e1]
          linarith [hdiv, hge]
        · have hlt : M / 2 ^ k < 4 ^ k := not_le.mp hcase
          have h0 : (M / 2 ^ k - 4 ^ k : ℕ) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
          rw [h0]
          simp only [Nat.cast_zero]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
          have hM : M < 8 ^ k := by
            have hlt2 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).mp hlt
            have e : (4 : ℕ) ^ k * 2 ^ k = 8 ^ k := by
              rw [← mul_pow]
              norm_num
            rw [e] at hlt2
            exact hlt2
          have hM2 : (M : ℝ) < (8 : ℝ) ^ k := by exact_mod_cast hM
          have h8pos : (0 : ℝ) ≤ (8 : ℝ) ^ k := by positivity
          simp only [zero_mul]
          linarith
      calc ((M : ℝ) - 2 * (8 : ℝ) ^ k) / (2 : ℝ) ^ k
            * (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
          ≤ ((M / 2 ^ k - 4 ^ k : ℕ) : ℝ)
            * (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ) :=
            mul_le_mul_of_nonneg_right hkey (by positivity)
        _ ≤ (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ) :=
            hcountR
    -- p N ≥ A_k/2^k - 2*8^k/N.
    have hA1 : (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
        / (2 : ℝ) ^ k ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have hle : ((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card
          ≤ 2 ^ k := by
        calc _ ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
          _ = 2 ^ k := Finset.card_range _
      exact_mod_cast hle
    have hp : (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
        / (2 : ℝ) ^ k - (2 * (8 : ℝ) ^ k) / (N : ℝ)
        ≤ (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ) / (N : ℝ) := by
      have h1 := hbound N
      have h2kne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2 : ((N : ℝ) - 2 * (8 : ℝ) ^ k) / (2 : ℝ) ^ k
          * (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
          / (N : ℝ)
          ≤ (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ) / (N : ℝ) := by
        rw [div_le_iff₀ hNpos, div_mul_cancel₀ _ (ne_of_gt hNpos)]
        exact h1
      have e : ((N : ℝ) - 2 * (8 : ℝ) ^ k) / (2 : ℝ) ^ k
          * (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
          / (N : ℝ)
          = (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
            / (2 : ℝ) ^ k
            - (2 * (8 : ℝ) ^ k) / (N : ℝ)
              * ((((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
                / (2 : ℝ) ^ k) := by
        field_simp
      rw [e] at h2
      have h3 : (2 * (8 : ℝ) ^ k) / (N : ℝ)
          * ((((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
            / (2 : ℝ) ^ k)
          ≤ (2 * (8 : ℝ) ^ k) / (N : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (2 * (8 : ℝ) ^ k) / (N : ℝ) := by positivity
        calc (2 * (8 : ℝ) ^ k) / (N : ℝ)
              * ((((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
                / (2 : ℝ) ^ k)
            ≤ (2 * (8 : ℝ) ^ k) / (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hA1 hnonneg
          _ = (2 * (8 : ℝ) ^ k) / (N : ℝ) := mul_one _
      linarith [h2, h3]
    -- A_k/2^k > 1 - ε/2.
    have hA : (1 : ℝ) - ε / 2
        < (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card : ℝ)
          / (2 : ℝ) ^ k := by
      rw [Real.dist_eq] at hKk
      rw [abs_lt] at hKk
      linarith [hKk.1]
    -- 2*8^k/N < ε/2.
    have hC : (2 * (8 : ℝ) ^ k) / (N : ℝ) < ε / 2 := by
      have h2 : (2 * (8 : ℝ) ^ k) / (ε / 2) < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)] at h2
      rw [div_lt_iff₀ hNpos]
      linarith [h2]
    -- p N ≤ 1.
    have hp1 : (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card : ℝ)
        / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      have hle : ((Finset.Icc 1 N).filter (· ∈ {n : ℕ | HasFiniteStoppingTime n})).card ≤ N := by
        calc _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
          _ = N := by rw [Nat.card_Icc]; simp
      exact_mod_cast hle
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hp, hA, hC, hp1]
  -- Step 2: conclude via liminf/limsup.
  constructor
  · exact Filter.Tendsto.liminf_eq htend
  · exact Filter.Tendsto.limsup_eq htend

#print axioms parityVec_bijective
#print axioms card_residues_with_oddSteps
#print axioms affine_drop_implies_stopping
#print axioms contracting_parity_density_tendsto_one
#print axioms terras_density_theorem

end Collatz.Terras

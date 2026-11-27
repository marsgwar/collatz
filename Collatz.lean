import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace Collatz

/-!
# Part 1: Compressed Collatz Map and Parity Vector Bijection (ZMod (2^m) ≃ (Fin m → Bool))
-/

/-- Compressed Collatz map on integers: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def C (n : ℤ) : ℤ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- Iterated compressed Collatz map. -/
def C_iter (i : ℕ) (n : ℤ) : ℤ :=
  (C^[i]) n

/-- Modular consistency: congruence `mod 2^(k+1)` steps down to congruence `mod 2^k`. -/
lemma C_mod_step {k : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (2 ^ (k + 1) : ℤ)]) :
    C a ≡ C b [ZMOD (2 ^ k : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨q, hq⟩ := h
  have h2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [h2] at hq
  have hmod2 : a % 2 = b % 2 := by
    have h2dvd : (2 : ℤ) ∣ b - a := ⟨2 ^ k * q, by rw [hq]; ring⟩
    exact Int.modEq_iff_dvd.mpr h2dvd
  have hpar : Even a ↔ Even b := by
    rw [Int.even_iff, Int.even_iff, hmod2]
  by_cases ha : Even a
  · have hb : Even b := hpar.mp ha
    simp only [C, ha, hb, ↓reduceIte]
    refine ⟨q, ?_⟩
    rw [Int.even_iff] at ha hb
    have hlin : b - a = 2 * (2 ^ k * q) := by linear_combination hq
    omega
  · have hb : ¬Even b := mt hpar.mpr ha
    simp only [C, ha, hb, ↓reduceIte]
    refine ⟨3 * q, ?_⟩
    rw [Int.not_even_iff_odd, Int.odd_iff] at ha hb
    have hlin : 3 * b - 3 * a = 2 * (2 ^ k * (3 * q)) := by linear_combination 3 * hq
    omega

/-- Iterated modular consistency: congruence `mod 2^m` implies parity agreement at step `i < m`. -/
lemma C_iter_parity_eq {m i : ℕ} (hi : i < m) {a b : ℤ}
    (h : a ≡ b [ZMOD (2 ^ m : ℤ)]) :
    decide (C_iter i a % 2 = 1) = decide (C_iter i b % 2 = 1) := by
  induction i generalizing a b m with
  | zero =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    rw [Int.modEq_iff_dvd] at h
    obtain ⟨q, hq⟩ := h
    have h2 : (2 : ℤ) ^ (m' + 1) = 2 * 2 ^ m' := by ring
    rw [h2] at hq
    have hmod2 : a % 2 = b % 2 := by
      have h2dvd : (2 : ℤ) ∣ b - a := ⟨2 ^ m' * q, by rw [hq]; ring⟩
      exact Int.modEq_iff_dvd.mpr h2dvd
    show decide (a % 2 = 1) = decide (b % 2 = 1)
    rw [hmod2]
  | succ i ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
    have hstep : C a ≡ C b [ZMOD (2 ^ m' : ℤ)] := C_mod_step h
    have hih := ih (Nat.lt_of_succ_lt_succ hi) hstep
    have e1 : C_iter (i + 1) a = C_iter i (C a) := by
      simp only [C_iter, Function.iterate_succ_apply]
    have e2 : C_iter (i + 1) b = C_iter i (C b) := by
      simp only [C_iter, Function.iterate_succ_apply]
    rw [e1, e2]
    exact hih

/-- Parity vector map from `ZMod (2^m)` to `Fin m → Bool`. -/
def parityVec (m : ℕ) (r : ZMod (2 ^ m)) : Fin m → Bool :=
  fun i => decide (C_iter i.val r.val % 2 = 1)

/-- Injectivity on integers modulo `2^m` by induction on `m`. -/
theorem parityVec_injective_int (m : ℕ) {a b : ℤ}
    (h : ∀ i : Fin m, decide (C_iter i.val a % 2 = 1) = decide (C_iter i.val b % 2 = 1)) :
    a ≡ b [ZMOD (2 ^ m : ℤ)] := by
  induction m generalizing a b with
  | zero =>
    simp [Int.modEq_iff_dvd]
  | succ m ih =>
    have h0 := h ⟨0, Nat.zero_lt_succ m⟩
    have h0iff : (a % 2 = 1) ↔ (b % 2 = 1) := by
      have h0' : decide (a % 2 = 1) = decide (b % 2 = 1) := h0
      simp only [decide_eq_decide] at h0'
      exact h0'
    have hpar : Even a ↔ Even b := by
      rw [Int.even_iff, Int.even_iff]
      omega
    have htail : ∀ j : Fin m,
        decide (C_iter j.val (C a) % 2 = 1) = decide (C_iter j.val (C b) % 2 = 1) := by
      intro j
      have e1 : C_iter (j.val + 1) a = C_iter j.val (C a) := by
        simp only [C_iter, Function.iterate_succ_apply]
      have e2 : C_iter (j.val + 1) b = C_iter j.val (C b) := by
        simp only [C_iter, Function.iterate_succ_apply]
      rw [← e1, ← e2]
      exact h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hC : C a ≡ C b [ZMOD (2 ^ m : ℤ)] := ih htail
    rw [Int.modEq_iff_dvd] at hC
    obtain ⟨q, hq⟩ := hC
    by_cases ha : Even a
    · have hb : Even b := hpar.mp ha
      simp only [C, ha, hb, ↓reduceIte] at hq
      rw [Int.modEq_iff_dvd]
      refine ⟨q, ?_⟩
      rw [Int.even_iff] at ha hb
      have h2 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [h2, mul_assoc]
      omega
    · have hb : ¬Even b := mt hpar.mpr ha
      simp only [C, ha, hb, ↓reduceIte] at hq
      rw [Int.not_even_iff_odd, Int.odd_iff] at ha hb
      have h3 : 3 * a ≡ 3 * b [ZMOD (2 ^ (m + 1) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨q, ?_⟩
        have h2 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [h2, mul_assoc]
        omega
      have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ (m + 1)) := by
        have hnat : Nat.Coprime 3 (2 ^ (m + 1)) := Nat.Coprime.pow_right (m + 1) (by decide)
        exact_mod_cast hnat
      have hdvd : (2 : ℤ) ^ (m + 1) ∣ 3 * (b - a) := by
        have h := Int.modEq_iff_dvd.mp h3
        rwa [show 3 * b - 3 * a = 3 * (b - a) by ring] at h
      exact Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd)

/-- Main Bijection Theorem: `parityVec m : ZMod (2^m) → (Fin m → Bool)` is bijective. -/
theorem parityVec_bijective (m : ℕ) : Function.Bijective (parityVec m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ h
    have hint : (r₁.val : ℤ) ≡ (r₂.val : ℤ) [ZMOD (2 ^ m : ℤ)] :=
      parityVec_injective_int m (fun i => congr_fun h i)
    have hcast : ((r₁.val : ℤ) : ZMod (2 ^ m)) = ((r₂.val : ℤ) : ZMod (2 ^ m)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hint
    simpa [ZMod.natCast_zmod_val] using hcast
  · simp [ZMod.card]


/-!
# Part 1B: Terras's Affine Formula `C^m(2^m * q + r) = 3^(o(r)) * q + C^m(r)`
-/

/-- Number of odd iterates encountered during the first `m` compressed Collatz steps from `r`. -/
def oddCount (m : ℕ) (r : ℤ) : ℕ :=
  (Finset.range m).filter (fun i => decide (C_iter i r % 2 = 1)) |>.card

/-- Recurrence for `oddCount`: peels off step `0` and shifts remaining indices to `C r`. -/
lemma oddCount_succ (m : ℕ) (r : ℤ) :
    oddCount (m + 1) r = (if Even r then 0 else 1) + oddCount m (C r) := by
  unfold oddCount
  have hrange : Finset.range (m + 1) = insert 0 ((Finset.range m).image Nat.succ) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image, Nat.succ_eq_add_one]
    constructor
    · intro hx
      rcases Nat.eq_zero_or_pos x with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x - 1, by omega, by omega⟩
    · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
  rw [hrange, Finset.filter_insert]
  have h0 : decide (C_iter 0 r % 2 = 1) = !decide (Even r) := by
    simp only [C_iter, Function.iterate_zero, id_eq]
    by_cases hr : Even r
    · have h1 : r % 2 = 0 := Int.even_iff.mp hr
      simp [hr, h1]
    · have h1 : r % 2 = 1 := by
        rw [Int.not_even_iff_odd, Int.odd_iff] at hr
        exact hr
      have h2 : ¬Even r := by
        intro h
        rw [Int.even_iff] at h
        omega
      simp [h1, h2]
  rw [h0]
  have hshift :
      ((Finset.range m).image Nat.succ).filter (fun i => C_iter i r % 2 = 1) =
      ((Finset.range m).filter (fun j => C_iter j (C r) % 2 = 1)).image Nat.succ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hx⟩
      refine ⟨j, ⟨hj, ?_⟩, rfl⟩
      have h1 : C_iter (Nat.succ j) r = C_iter j (C r) := by
        have e : Nat.succ j = j + 1 := rfl
        rw [e]
        simp only [C_iter, Function.iterate_succ_apply]
      rw [h1] at hx
      exact hx
    · rintro ⟨j, ⟨hj, hjx⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      have h1 : C_iter (Nat.succ j) r = C_iter j (C r) := by
        have e : Nat.succ j = j + 1 := rfl
        rw [e]
        simp only [C_iter, Function.iterate_succ_apply]
      rw [← h1] at hjx
      exact hjx
  have hcard :
      (((Finset.range m).image Nat.succ).filter (fun i => C_iter i r % 2 = 1)).card =
      ((Finset.range m).filter (fun j => C_iter j (C r) % 2 = 1)).card := by
    rw [hshift, Finset.card_image_of_injective _ Nat.succ_injective]
  by_cases hr : Even r
  · have hnot : (0 : ℕ) ∉ (Finset.range m).image Nat.succ := by simp
    simp [hr, hcard]
  · have hnot : (0 : ℕ) ∉ (Finset.range m).image Nat.succ := by simp
    simp [hr, hnot, hcard, Nat.add_comm]

/-- Single-step affine decomposition: `C(2^(m+1) * q + r) = (if Even r then 1 else 3) * 2^m * q + C r`. -/
lemma C_two_pow_mul_add (m : ℕ) (q r : ℤ) :
    C ((2 : ℤ) ^ (m + 1) * q + r) = (if Even r then 1 else 3) * (2 : ℤ) ^ m * q + C r := by
  have h2 : (2 : ℤ) ^ (m + 1) * q = 2 * ((2 : ℤ) ^ m * q) := by ring
  have hpar : Even ((2 : ℤ) ^ (m + 1) * q + r) ↔ Even r := by
    rw [h2, Int.even_iff, Int.even_iff]
    omega
  by_cases hr : Even r
  · have htot : Even ((2 : ℤ) ^ (m + 1) * q + r) := hpar.mpr hr
    simp only [C, hr, htot, ↓reduceIte]
    have hr2 : r = 2 * (r / 2) := by
      rw [Int.even_iff] at hr
      omega
    have hsum : (2 : ℤ) ^ (m + 1) * q + r = 2 * ((2 : ℤ) ^ m * q + r / 2) := by
      linear_combination h2 + hr2
    rw [hsum, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0), one_mul]
  · have htot : ¬Even ((2 : ℤ) ^ (m + 1) * q + r) := mt hpar.mp hr
    simp only [C, hr, htot, ↓reduceIte]
    have hr2 : 3 * r + 1 = 2 * ((3 * r + 1) / 2) := by
      rw [Int.not_even_iff_odd, Int.odd_iff] at hr
      omega
    have hsum : 3 * ((2 : ℤ) ^ (m + 1) * q + r) + 1 =
        2 * (3 * (2 : ℤ) ^ m * q + (3 * r + 1) / 2) := by
      linear_combination 3 * h2 + hr2
    rw [hsum, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- **Terras's Affine Formula**:
    For all `m : ℕ` and `q r : ℤ`, `C^m(2^m * q + r) = 3^(oddCount m r) * q + C^m(r)`. -/
theorem C_iter_affine (m : ℕ) (q r : ℤ) :
    C_iter m ((2 : ℤ) ^ m * q + r) = (3 : ℤ) ^ oddCount m r * q + C_iter m r := by
  induction m generalizing q r with
  | zero =>
    simp [C_iter, oddCount]
  | succ m ih =>
    simp only [C_iter, Function.iterate_succ_apply]
    rw [C_two_pow_mul_add, oddCount_succ]
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte, zero_add, one_mul]
      exact ih q (C r)
    · simp only [hr, ↓reduceIte]
      have hrearr : (3 : ℤ) * (2 : ℤ) ^ m * q + C r = (2 : ℤ) ^ m * (3 * q) + C r := by ring
      rw [hrearr, show C^[m] (2 ^ m * (3 * q) + C r) =
        3 ^ oddCount m (C r) * (3 * q) + C^[m] (C r) from ih (3 * q) (C r)]
      have hpow : (3 : ℤ) ^ (1 + oddCount m (C r)) * q =
          (3 : ℤ) ^ oddCount m (C r) * (3 * q) := by
        rw [pow_add, pow_one]
        ring
      rw [hpow]

/-- **Terras's Contraction Corollary**:
    If `3^(oddCount m r) < 2^m`, then for any `q : ℤ` satisfying
    `(2^m - 3^(oddCount m r)) * q > C_iter m r - r`, we have `C_iter m (2^m * q + r) < 2^m * q + r`. -/
theorem terras_contraction {m : ℕ} {q r : ℤ}
    (hq : ((2 : ℤ) ^ m - (3 : ℤ) ^ oddCount m r) * q > C_iter m r - r) :
    C_iter m ((2 : ℤ) ^ m * q + r) < (2 : ℤ) ^ m * q + r := by
  rw [C_iter_affine]
  nlinarith

-- Axiom verification checks for the new theorems:
#print axioms C_iter_affine
#print axioms terras_contraction


/-!
# Part 2: Accelerated Syracuse Map and the Trailing-Ones Lemma
-/

/-- 2-adic valuation on natural numbers. -/
noncomputable def v2 (n : ℕ) : ℕ := padicValNat 2 n

/-- Accelerated Syracuse map `T(n) = (3n + 1) / 2^(v2(3n + 1))`. -/
noncomputable def T (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ v2 (3 * n + 1)

/-- Helper: `v2 (2 * k) = 1` when `k` is odd. -/
lemma v2_two_mul_odd {k : ℕ} (hk : Odd k) : v2 (2 * k) = 1 := by
  have hk_ne : k ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hk
  have hv_k : v2 k = 0 := by
    unfold v2
    rw [Nat.padicValNat_def]
    apply multiplicity_eq_zero_of_not_dvd
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hk
  have hv_2 : v2 2 = 1 := by
    unfold v2
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_self (by decide : 1 < 2)
  unfold v2 at hv_k hv_2 ⊢
  rw [Nat.padicValNat_def] at hv_k hv_2 ⊢
  rw [Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) hk_ne, hv_2, hv_k]

/-- Helper: for `t ≥ 1` and odd `q`, `2^t * 3^r * q - 1` is odd. -/
lemma odd_two_pow_mul_sub_one {t r q : ℕ} (ht : 1 ≤ t) (hq : Odd q) :
    Odd (2 ^ t * 3 ^ r * q - 1) := by
  have heven : Even (2 ^ t * 3 ^ r * q) := by
    refine Even.mul_right (Even.mul_right ?_ _) _
    exact Nat.even_pow.mpr ⟨even_two, Nat.ne_of_gt ht⟩
  have hpos : 1 ≤ 2 ^ t * 3 ^ r * q := by
    have hq_pos : 1 ≤ q := Odd.pos hq
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le Nat.one_le_two_pow (Nat.one_le_pow _ _ (by decide)))
      hq_pos
  obtain ⟨u, hu⟩ := heven
  refine ⟨u - 1, ?_⟩
  omega

/-- Part 1 of Trailing-Ones Lemma:
    For `n = 2^m * q - 1` with `q` odd and `j ≤ m - 1`, `T^j(n) = 2^(m - j) * 3^j * q - 1`. -/
theorem trailing_ones_iter {m q j : ℕ} (hq : Odd q) (hj : j ≤ m - 1) :
    (T^[j]) (2 ^ m * q - 1) = 2 ^ (m - j) * 3 ^ j * q - 1 := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj_prev : j ≤ m - 1 := Nat.le_of_succ_le hj
    rw [Function.iterate_succ_apply', ih hj_prev]
    set x := 2 ^ (m - j) * 3 ^ j * q - 1 with hx
    have hq_pos : 1 ≤ q := Odd.pos hq
    have h_ge1 : 1 ≤ 2 ^ (m - j) * 3 ^ j * q :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le Nat.one_le_two_pow (Nat.one_le_pow _ _ (by decide)))
        hq_pos
    have h_ge2 : 1 ≤ 2 ^ (m - (j + 1)) * 3 ^ (j + 1) * q :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le Nat.one_le_two_pow (Nat.one_le_pow _ _ (by decide)))
        hq_pos
    have h_step : 3 * x + 1 = 2 * (2 ^ (m - (j + 1)) * 3 ^ (j + 1) * q - 1) := by
      have hexp : m - j = (m - (j + 1)) + 1 := by omega
      rw [hx]
      zify [h_ge1, h_ge2]
      rw [hexp, pow_succ, pow_succ]
      ring
    have h_odd : Odd (2 ^ (m - (j + 1)) * 3 ^ (j + 1) * q - 1) :=
      odd_two_pow_mul_sub_one (by omega) hq
    have hv2 : v2 (2 * (2 ^ (m - (j + 1)) * 3 ^ (j + 1) * q - 1)) = 1 :=
      v2_two_mul_odd h_odd
    show (3 * x + 1) / 2 ^ v2 (3 * x + 1)
        = 2 ^ (m - (j + 1)) * 3 ^ (j + 1) * q - 1
    rw [h_step, hv2, pow_one]
    omega

/-- Part 2 of Trailing-Ones Lemma (Exit Step):
    At step `m` (for `m ≥ 1`), `v2(3 * T^(m-1)(n) + 1) ≥ 2` and
    `T^m(n) = (3^m * q - 1) / 2^(v2(3^m * q - 1))`. -/
theorem trailing_ones_exit {m q : ℕ} (hm : 1 ≤ m) (hq : Odd q) :
    let n := 2 ^ m * q - 1
    let prev := (T^[m - 1]) n
    2 ≤ v2 (3 * prev + 1) ∧
    (T^[m]) n = (3 ^ m * q - 1) / 2 ^ v2 (3 ^ m * q - 1) := by
  intro n prev
  have hprev : prev = 2 * 3 ^ (m - 1) * q - 1 := by
    have h := trailing_ones_iter (m := m) (j := m - 1) hq (le_refl _)
    have hsub : m - (m - 1) = 1 := Nat.sub_sub_self hm
    simpa [n, prev, hsub] using h
  have hq_pos : 1 ≤ q := Odd.pos hq
  have hprev_pos : 1 ≤ 2 * 3 ^ (m - 1) * q :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by decide) (Nat.one_le_pow _ _ (by decide))) hq_pos
  have h3mq_pos : 1 ≤ 3 ^ m * q :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by decide)) hq_pos
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have h3m : (3 : ℤ) ^ m = 3 ^ (m - 1) * 3 := by
    conv_lhs => rw [hm_eq, pow_succ]
  have h3prev : 3 * prev + 1 = 2 * (3 ^ m * q - 1) := by
    zify [hprev_pos, h3mq_pos] at hprev ⊢
    rw [hprev, h3m]
    ring
  have h3mq_odd : Odd (3 ^ m * q) := (Odd.pow (by decide : Odd 3)).mul hq
  have h3mq_ne : 3 ^ m * q - 1 ≠ 0 := by
    have h3_ge : 3 ≤ 3 ^ m := le_self_pow₀ (by decide : 1 ≤ 3) (Nat.ne_of_gt hm)
    omega
  have hv_even : 1 ≤ v2 (3 ^ m * q - 1) := by
    unfold v2
    rw [Nat.padicValNat_def]
    apply one_le_multiplicity_of_dvd h3mq_ne
    rw [← even_iff_two_dvd]
    obtain ⟨u, hu⟩ := h3mq_odd
    exact ⟨u, by omega⟩
  have hv_total : v2 (2 * (3 ^ m * q - 1)) = 1 + v2 (3 ^ m * q - 1) := by
    have hv_2 : v2 2 = 1 := by
      unfold v2
      rw [Nat.padicValNat_def]
      exact Nat.multiplicity_self (by decide : 1 < 2)
    unfold v2 at hv_2 ⊢
    simp only [Nat.padicValNat_def] at hv_2 ⊢
    rw [Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) h3mq_ne, hv_2]
  have hTm : (T^[m]) n = T prev :=
    calc (T^[m]) n = (T^[m - 1]) (T n) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm]
          exact Function.iterate_succ_apply T (m - 1) n
      _ = T ((T^[m - 1]) n) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      _ = T prev := rfl
  refine ⟨by rw [h3prev, hv_total]; omega, ?_⟩
  rw [hTm]
  show (3 * prev + 1) / 2 ^ v2 (3 * prev + 1) = (3 ^ m * q - 1) / 2 ^ v2 (3 ^ m * q - 1)
  rw [h3prev, hv_total, pow_add, pow_one]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < 2)

end Collatz

/-!
# Axiom Verification Checks
Expected output for each command:
`'Collatz.<theorem>' depends on axioms: [propext, Classical.choice, Quot.sound]`
-/
#print axioms Collatz.C_iter_parity_eq
#print axioms Collatz.parityVec_bijective
#print axioms Collatz.trailing_ones_iter
#print axioms Collatz.trailing_ones_exit

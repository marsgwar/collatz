import Collatz
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Constructions
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The 2-adic Collatz conjugacy — COMPLETE

Status: all five theorems proved; `#print axioms` confirms the
standard axioms only.

## What this is

The classical 2-adic picture of the Collatz map (see e.g. Lagarias): the
parity sequence of the iterates of the compressed Collatz map gives a
homeomorphism from the 2-adic integers to binary sequences, and under this
homeomorphism the Collatz map becomes the shift map.

  `paritySeq : ℤ_[2] → (ℕ → Bool)`,  `paritySeq x n = parity of T₂^[n] x`
  `paritySeq (T₂ x) = shift (paritySeq x)`,  `shift s n = s (n + 1)`

The finite shadow of this is already proved in `Collatz.lean`: the
parity-vector map `ZMod (2^m) → (Fin m → Bool)` is bijective
(`parityVec_bijective`). The 2-adic version is its inverse limit.

## Proof plan

- `T₂` is defined on `ℚ_[2]` by cases on `x mod 2`, then restricted to `ℤ_[2]`:
  the two norm bounds (`‖x/2‖ ≤ 1` when `x` is even, `‖(3x+1)/2‖ ≤ 1` when
  `x` is odd) are proved via `norm_div_two_le_one`.
- `paritySeq_eq_parityVec` (the bridge): the first `m` bits of `paritySeq x`
  are the finite parity vector of `x mod 2^m`. Its proof is the projection
  lemma: `T₂^[n] x mod 2` is determined by `x mod 2^(n+1)`, and agrees with
  `C^[n]` on integers (induction on `n`, using the descent property behind
  `C_mod_step` / `C_iter_parity_eq`).
- `paritySeq_bijective`: injectivity via `PadicInt.ext_of_toZModPow` +
  finite injectivity + the bridge; surjectivity via the explicit inverse
  from compatible families (`PadicInt.ofIntSeq`), or topologically: `paritySeq`
  is continuous, `ℤ_[2]` is compact, `(ℕ → Bool)` is Hausdorff, and the image
  is dense by finite surjectivity (`parityVec_bijective`).
- `paritySeq_T₂`: by definition of `paritySeq` (`Function.iterate_succ_apply'`).
- `continuous_paritySeq`: `continuous_pi`; each coordinate factors through
  `PadicInt.toZModPow (n+1)` (continuous into a discrete finite space) via
  the bridge.
- `exists_homeomorph_paritySeq`: a continuous bijection from a compact space
  to a Hausdorff space is a homeomorphism.
-/

namespace Collatz.TwoAdic

open scoped BigOperators

/-- If `2 ∣ y` in `ℤ_[2]`, then `‖y/2‖ ≤ 1` in `ℚ_[2]`. -/
lemma norm_div_two_le_one {y : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ y) : ‖(y : ℚ_[2]) / 2‖ ≤ 1 := by
  obtain ⟨z, hz⟩ := h
  have hcast : (y : ℚ_[2]) = 2 * (z : ℚ_[2]) := by
    rw [hz]
    norm_cast
  rw [hcast, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  rw [← PadicInt.norm_def]
  exact PadicInt.norm_le_one z

/-- `toZMod x = 0` means `2 ∣ x`. -/
lemma dvd_two_of_toZMod_eq_zero {x : ℤ_[2]} (h : PadicInt.toZMod x = 0) :
    (2 : ℤ_[2]) ∣ x := by
  have hker : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) := by
    rw [RingHom.mem_ker]; exact h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at hker
  exact hker

/-- If `x` is odd, then `3x+1` is even. -/
lemma dvd_two_of_toZMod_ne_zero {x : ℤ_[2]} (h : PadicInt.toZMod x ≠ 0) :
    (2 : ℤ_[2]) ∣ 3 * x + 1 := by
  have h1 : PadicInt.toZMod x = 1 := by
    have hall : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hall _ with h0 | h1
    · exact absurd h0 h
    · exact h1
  have h2 : PadicInt.toZMod (3 * x + 1) = 0 := by
    have h3 : PadicInt.toZMod (3 * x + 1) = PadicInt.toZMod x + 1 := by
      rw [map_add, map_mul, map_one]
      have hcast : PadicInt.toZMod (3 : ℤ_[2]) = 1 := by
        rw [show (3 : ℤ_[2]) = ((3 : ℕ) : ℤ_[2]) by norm_cast, map_natCast]
        decide
      rw [hcast, one_mul]
    rw [h3, h1]
    decide
  exact dvd_two_of_toZMod_eq_zero h2

/-- The compressed Collatz map on 2-adic integers: `x / 2` if `x` is even,
`(3 * x + 1) / 2` if `x` is odd. Defined on `ℚ_[2]` and restricted to `ℤ_[2]`.
(Note: the `dite` form is essential — a plain `if` does not put the parity
hypothesis in scope, and the norm bounds are false without it.) -/
noncomputable def T₂ (x : ℤ_[2]) : ℤ_[2] :=
  if h : PadicInt.toZMod x = 0 then
    ⟨(x : ℚ_[2]) / 2, norm_div_two_le_one (dvd_two_of_toZMod_eq_zero h)⟩
  else
    ⟨(3 * (x : ℚ_[2]) + 1) / 2, by
      have hdvd : (2 : ℤ_[2]) ∣ 3 * x + 1 := dvd_two_of_toZMod_ne_zero h
      have hnorm : ‖((3 * x + 1 : ℤ_[2]) : ℚ_[2]) / 2‖ ≤ 1 := norm_div_two_le_one hdvd
      have hcast : ((3 * x + 1 : ℤ_[2]) : ℚ_[2]) = 3 * (x : ℚ_[2]) + 1 := by
        norm_cast
      rwa [hcast] at hnorm⟩

/-- The parity sequence of `x`: the `n`-th bit is the parity of `T₂^[n] x`. -/
noncomputable def paritySeq (x : ℤ_[2]) : ℕ → Bool :=
  fun n => decide (PadicInt.toZMod (T₂^[n] x) = 1)

/-- The left shift on binary sequences. -/
def shift (s : ℕ → Bool) : ℕ → Bool :=
  fun n => s (n + 1)

/-- `toZMod` agrees with `toZModPow 1`. -/
lemma toZMod_eq_toZModPow_one (x : ℤ_[2]) :
    PadicInt.toZMod x = PadicInt.toZModPow 1 x := by
  have hrep : x.zmodRepr = x.appr 1 := by
    apply PadicInt.zmodRepr_unique
    · have h := PadicInt.appr_lt x 1
      simpa using h
    · rw [PadicInt.maximalIdeal_eq_span_p]
      have h := PadicInt.appr_spec 1 x
      simpa using h
  have h1 : PadicInt.toZMod x = ((x.zmodRepr : ℕ) : ZMod 2) := by
    rw [← PadicInt.val_toZMod_eq_zmodRepr x]
    exact (ZMod.natCast_zmod_val _).symm
  have h2 : PadicInt.toZModPow 1 x = ((x.appr 1 : ℕ) : ZMod (2 ^ 1)) := rfl
  rw [h1, h2, hrep]

/-- Iterated modular consistency at full modulus: congruence `mod 2^(k+n)`
implies congruence of the `n`-th iterates `mod 2^k`. -/
lemma C_iter_modEq (n k : ℕ) {a b : ℤ} (h : a ≡ b [ZMOD (2 : ℤ) ^ (k + n)]) :
    C_iter n a ≡ C_iter n b [ZMOD (2 : ℤ) ^ k] := by
  induction n generalizing k a b with
  | zero => simpa [C_iter] using h
  | succ n ih =>
    have hstep : C a ≡ C b [ZMOD (2 : ℤ) ^ (k + n)] := by
      apply C_mod_step
      have heq : k + (n + 1) = (k + n) + 1 := by omega
      rwa [heq] at h
    have e1 : C_iter (n + 1) a = C_iter n (C a) := by
      simp only [C_iter, Function.iterate_succ_apply]
    have e2 : C_iter (n + 1) b = C_iter n (C b) := by
      simp only [C_iter, Function.iterate_succ_apply]
    rw [e1, e2]
    exact ih k hstep

/-- One-step projection: `T₂ x mod 2^m` is `C` applied to `x mod 2^(m+1)`. -/
lemma toZModPow_T₂ (m : ℕ) (x : ℤ_[2]) :
    PadicInt.toZModPow m (T₂ x) =
      ((C ((PadicInt.toZModPow (m + 1) x).val : ℤ)) : ZMod (2 ^ m)) := by
  set a : ℤ := ((PadicInt.toZModPow (m + 1) x).val : ℤ) with ha
  have hxa_eq : PadicInt.toZModPow (m + 1) ((a : ℤ) : ℤ_[2]) =
      PadicInt.toZModPow (m + 1) x := by
    rw [map_intCast, ha]
    simp
  have hxa : x - (a : ℤ_[2]) ∈ (Ideal.span {(2 : ℤ_[2]) ^ (m + 1)} : Ideal ℤ_[2]) := by
    have hmem : x - (a : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (m + 1)) := by
      rw [RingHom.mem_ker, map_sub, hxa_eq, sub_self]
    rw [PadicInt.ker_toZModPow] at hmem
    simpa using hmem
  have hpar_a : PadicInt.toZMod x = ((a : ℤ) : ZMod 2) := by
    rw [toZMod_eq_toZModPow_one, ← PadicInt.cast_toZModPow 1 (m + 1) (Nat.le_add_left 1 m),
      ← ZMod.natCast_zmod_val (PadicInt.toZModPow (m + 1) x), ha,
      ZMod.cast_natCast (pow_dvd_pow 2 (Nat.le_add_left 1 m))]
    simp
  have h2ne : (2 : ℤ_[2]) ≠ 0 := by simp
  have hcancel : ∀ d : ℤ_[2],
      2 * d ∈ (Ideal.span {(2 : ℤ_[2]) ^ (m + 1)} : Ideal ℤ_[2]) →
        d ∈ (Ideal.span {(2 : ℤ_[2]) ^ m} : Ideal ℤ_[2]) := by
    intro d hd
    rw [Ideal.mem_span_singleton] at hd ⊢
    obtain ⟨c, hc⟩ := hd
    have h2m : (2 : ℤ_[2]) ^ (m + 1) = 2 * (2 : ℤ_[2]) ^ m := by
      rw [pow_succ']
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ h2ne
    rw [hc, h2m, mul_assoc]
  by_cases hpar : PadicInt.toZMod x = 0
  · have ha_even : Even a := by
      have h0 : ((a : ℤ) : ZMod 2) = 0 := hpar_a ▸ hpar
      have hdvd : ((2 : ℕ) : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h0
      exact even_iff_two_dvd.mpr (by exact_mod_cast hdvd)
    have hCa : C a = a / 2 := by simp [C, ha_even]
    have h2T : 2 * T₂ x = x := by
      have hT₂ : T₂ x = ⟨(x : ℚ_[2]) / 2,
          norm_div_two_le_one (dvd_two_of_toZMod_eq_zero hpar)⟩ := dite_eq_left hpar
      apply PadicInt.coe_inj.mp
      rw [hT₂]
      show (2 : ℚ_[2]) * ((x : ℚ_[2]) / 2) = (x : ℚ_[2])
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    have h2C : 2 * ((C a : ℤ) : ℤ_[2]) = (a : ℤ_[2]) := by
      rw [hCa]
      have h2a : (2 : ℤ) * (a / 2) = a :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp ha_even)
      calc 2 * ((a / 2 : ℤ) : ℤ_[2]) = (((2 : ℤ) * (a / 2) : ℤ) : ℤ_[2]) := by
            push_cast; ring
        _ = (a : ℤ_[2]) := by rw [h2a]
    have hdiff : T₂ x - ((C a : ℤ) : ℤ_[2]) ∈
        (Ideal.span {(2 : ℤ_[2]) ^ m} : Ideal ℤ_[2]) := by
      apply hcancel
      have heq : 2 * (T₂ x - ((C a : ℤ) : ℤ_[2])) = x - (a : ℤ_[2]) := by
        rw [mul_sub, h2T, h2C]
      rw [heq]
      exact hxa
    have h0 : PadicInt.toZModPow m (T₂ x) =
        PadicInt.toZModPow m ((C a : ℤ) : ℤ_[2]) := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact hdiff
    rw [map_intCast] at h0
    exact h0
  · have ha_odd : ¬ Even a := by
      intro hev
      have hdvd : (2 : ℤ) ∣ a := even_iff_two_dvd.mp hev
      have h0 : ((a : ℤ) : ZMod 2) = 0 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr
        exact_mod_cast hdvd
      exact hpar (hpar_a.trans h0)
    have ha_odd' : Odd a := Int.not_even_iff_odd.mp ha_odd
    have hCa : C a = (3 * a + 1) / 2 := by simp [C, ha_odd]
    have h2T : 2 * T₂ x = 3 * x + 1 := by
      have hT₂ : T₂ x = ⟨(3 * (x : ℚ_[2]) + 1) / 2, by
          have hdvd : (2 : ℤ_[2]) ∣ 3 * x + 1 := dvd_two_of_toZMod_ne_zero hpar
          have hnorm : ‖((3 * x + 1 : ℤ_[2]) : ℚ_[2]) / 2‖ ≤ 1 := norm_div_two_le_one hdvd
          have hcast : ((3 * x + 1 : ℤ_[2]) : ℚ_[2]) = 3 * (x : ℚ_[2]) + 1 := by
            norm_cast
          rwa [hcast] at hnorm⟩ := dite_eq_right hpar
      apply PadicInt.coe_inj.mp
      rw [hT₂]
      show (2 : ℚ_[2]) * ((3 * (x : ℚ_[2]) + 1) / 2) = 3 * (x : ℚ_[2]) + 1
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    have h2C : 2 * ((C a : ℤ) : ℤ_[2]) = (3 * a + 1 : ℤ_[2]) := by
      rw [hCa]
      have h2dvd : (2 : ℤ) ∣ 3 * a + 1 := by
        have hev : Even (3 * a + 1) :=
          ((show Odd (3 : ℤ) by decide).mul ha_odd').add_one
        exact even_iff_two_dvd.mp hev
      have h2a : (2 : ℤ) * ((3 * a + 1) / 2) = 3 * a + 1 := Int.mul_ediv_cancel' h2dvd
      calc 2 * (((3 * a + 1) / 2 : ℤ) : ℤ_[2]) =
            (((2 : ℤ) * ((3 * a + 1) / 2) : ℤ) : ℤ_[2]) := by
            push_cast; ring
        _ = (3 * a + 1 : ℤ_[2]) := by rw [h2a]; push_cast; ring
    have hdiff : T₂ x - ((C a : ℤ) : ℤ_[2]) ∈
        (Ideal.span {(2 : ℤ_[2]) ^ m} : Ideal ℤ_[2]) := by
      apply hcancel
      have heq : 2 * (T₂ x - ((C a : ℤ) : ℤ_[2])) = 3 * (x - (a : ℤ_[2])) := by
        rw [mul_sub, h2T, h2C]
        ring
      rw [heq]
      exact Ideal.mul_mem_left _ 3 hxa
    have h0 : PadicInt.toZModPow m (T₂ x) =
        PadicInt.toZModPow m ((C a : ℤ) : ℤ_[2]) := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact hdiff
    rw [map_intCast] at h0
    exact h0

/-- Convert a `ZMod` equality of integer casts to a `ModEq` with `ℤ`-power modulus. -/
lemma intCast_eq_of_zmod {a b : ℤ} {k : ℕ}
    (h : ((a : ℤ) : ZMod (2 ^ k)) = ((b : ℤ) : ZMod (2 ^ k))) :
    a ≡ b [ZMOD (2 : ℤ) ^ k] := by
  have h1 := (ZMod.intCast_eq_intCast_iff a b (2 ^ k)).mp h
  have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by norm_cast
  rwa [hcast] at h1

/-- Convert a `ModEq` with `ℤ`-power modulus to a `ZMod` equality of integer casts. -/
lemma zmod_of_intCast_eq {a b : ℤ} {k : ℕ}
    (h : a ≡ b [ZMOD (2 : ℤ) ^ k]) :
    ((a : ℤ) : ZMod (2 ^ k)) = ((b : ℤ) : ZMod (2 ^ k)) := by
  have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by norm_cast
  have h1 : a ≡ b [ZMOD ((2 ^ k : ℕ) : ℤ)] := by rwa [← hcast] at h
  exact (ZMod.intCast_eq_intCast_iff a b (2 ^ k)).mpr h1

/-- Projection of iterates: `T₂^[n] x mod 2^m` is `C_iter n` applied to
`x mod 2^(m+n)`. -/
lemma toZModPow_iterate_T₂ (m n : ℕ) (x : ℤ_[2]) :
    PadicInt.toZModPow m (T₂^[n] x) =
      ((C_iter n ((PadicInt.toZModPow (m + n) x).val : ℤ)) : ZMod (2 ^ m)) := by
  induction n generalizing m with
  | zero =>
    simp [C_iter]
  | succ n ih =>
    have ih1 := ih (m + 1)
    rw [show m + 1 + n = m + (n + 1) from by omega] at ih1
    rw [Function.iterate_succ_apply', toZModPow_T₂ m (T₂^[n] x)]
    have e1 : C_iter (n + 1) ((PadicInt.toZModPow (m + (n + 1)) x).val : ℤ) =
        C (C_iter n ((PadicInt.toZModPow (m + (n + 1)) x).val : ℤ)) := by
      simp only [C_iter, Function.iterate_succ_apply']
    rw [e1]
    apply zmod_of_intCast_eq
    apply C_mod_step
    apply intCast_eq_of_zmod
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact ih1

/-- **Bridge lemma.** The first `m` bits of the 2-adic parity sequence are the
finite parity vector of `x mod 2^m`. -/
theorem paritySeq_eq_parityVec (m n : ℕ) (hn : n < m) (x : ℤ_[2]) :
    paritySeq x n = parityVec m (PadicInt.toZModPow m x) ⟨n, hn⟩ := by
  have hiff : ∀ c : ℤ, (((c : ℤ) : ZMod (2 ^ 1)) = 1) ↔ c % 2 = 1 := by
    intro c
    rw [pow_one, ← Int.cast_one, ZMod.intCast_eq_intCast_iff]
    show c % 2 = 1 % 2 ↔ c % 2 = 1
    norm_num
  have hcast : PadicInt.toZModPow (1 + n) x =
      ((PadicInt.toZModPow m x).val : ZMod (2 ^ (1 + n))) := by
    rw [← PadicInt.cast_toZModPow (1 + n) m (by omega : 1 + n ≤ m)]
    nth_rewrite 1 [← ZMod.natCast_zmod_val (PadicInt.toZModPow m x)]
    rw [ZMod.cast_natCast (pow_dvd_pow 2 (by omega : 1 + n ≤ m))]
  have hcong : ((PadicInt.toZModPow (1 + n) x).val : ℤ) ≡
      ((PadicInt.toZModPow m x).val : ℤ) [ZMOD (2 : ℤ) ^ (1 + n)] := by
    apply intCast_eq_of_zmod
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast, ← hcast]
  have hpar : decide (C_iter n ((PadicInt.toZModPow (1 + n) x).val : ℤ) % 2 = 1) =
      decide (C_iter n ((PadicInt.toZModPow m x).val : ℤ) % 2 = 1) :=
    C_iter_parity_eq (by omega : n < 1 + n) hcong
  show decide (PadicInt.toZMod (T₂^[n] x) = 1) =
    decide (C_iter n ((PadicInt.toZModPow m x).val : ℤ) % 2 = 1)
  rw [toZMod_eq_toZModPow_one, toZModPow_iterate_T₂ 1 n x]
  simp only [hiff]
  exact hpar

/-- The `val` of an integer cast to `ZMod (2^m)` is congruent to the integer. -/
lemma val_intCast_modEq (a : ℤ) (m : ℕ) :
    (((a : ℤ) : ZMod (2 ^ m)).val : ℤ) ≡ a [ZMOD (2 : ℤ) ^ m] := by
  apply intCast_eq_of_zmod
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Evaluating `parityVec` at an integer cast. -/
lemma parityVec_apply (m : ℕ) (r : ZMod (2 ^ m)) (i : Fin m) :
    parityVec m r i = decide (C_iter i.val (r.val : ℤ) % 2 = 1) := rfl

/-- The parity vector of an integer cast is the integer's parity sequence. -/
lemma parityVec_intCast (m : ℕ) (i : Fin m) (a : ℤ) :
    parityVec m ((a : ℤ) : ZMod (2 ^ m)) i = decide (C_iter i.val a % 2 = 1) := by
  rw [parityVec_apply]
  exact C_iter_parity_eq i.isLt (val_intCast_modEq a m)

/-- **The parity-sequence map is bijective.** -/
theorem paritySeq_bijective : Function.Bijective paritySeq := by
  constructor
  · intro x y hxy
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    apply (parityVec_bijective m).injective
    funext i
    rw [← paritySeq_eq_parityVec m i.val i.isLt x, ← paritySeq_eq_parityVec m i.val i.isLt y]
    exact congrFun hxy i.val
  · intro s
    choose r hr using fun m => (parityVec_bijective m).surjective (fun i : Fin m => s i.val)
    have hcompat : ∀ m : ℕ, ((r (m + 1)).val : ℤ) ≡ ((r m).val : ℤ) [ZMOD (2 : ℤ) ^ m] := by
      intro m
      apply intCast_eq_of_zmod
      apply (parityVec_bijective m).injective
      funext i
      rw [parityVec_intCast m i ((r (m + 1)).val : ℤ),
        parityVec_intCast m i ((r m).val : ℤ)]
      have h1 : decide (C_iter i.val ((r (m + 1)).val : ℤ) % 2 = 1) = s i.val := by
        have h := congrFun (hr (m + 1)) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ m)⟩
        rw [parityVec_apply] at h
        exact h
      have h2 : decide (C_iter i.val ((r m).val : ℤ) % 2 = 1) = s i.val := by
        have h := congrFun (hr m) i
        rw [parityVec_apply] at h
        exact h
      rw [h1, h2]
    set f : ℕ → ℤ := fun m => ((r m).val : ℤ) with hf
    have hdvd : ∀ i : ℕ, (2 : ℤ) ^ i ∣ f (i + 1) - f i := by
      intro i
      have h := hcompat i
      rw [Int.modEq_iff_dvd] at h
      have h2 : (2 : ℤ) ^ i ∣ ((r (i + 1)).val : ℤ) - ((r i).val : ℤ) := by
        rw [← neg_sub, dvd_neg]
        exact h
      exact h2
    refine ⟨PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hdvd), ?_⟩
    funext n
    rw [paritySeq_eq_parityVec (n + 1) n (Nat.lt_succ_self n) _]
    have htop : PadicInt.toZModPow (n + 1) (PadicInt.ofIntSeq f
        (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hdvd)) = r (n + 1) := by
      rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hdvd (n + 1)]
      show (((r (n + 1)).val : ℤ) : ZMod (2 ^ (n + 1))) = r (n + 1)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [htop]
    exact congrFun (hr (n + 1)) ⟨n, Nat.lt_succ_self n⟩

/-- **Conjugacy.** The Collatz map on `ℤ_[2]` corresponds to the shift on
binary sequences. -/
theorem paritySeq_T₂ (x : ℤ_[2]) : paritySeq (T₂ x) = shift (paritySeq x) := by
  funext n
  simp only [paritySeq, shift]
  rw [Function.iterate_succ_apply]

/-- The parity-sequence map is continuous (product topology). -/
theorem continuous_paritySeq : Continuous paritySeq := by
  apply continuous_pi
  intro n
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x ((1/2 : ℝ) ^ (n + 1)), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_⟩
  intro y hy
  show paritySeq y n = paritySeq x n
  have hnorm : ‖y - x‖ ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    have h1 : (1/2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
      have e : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by norm_cast
      rw [e, zpow_neg, zpow_natCast, div_pow, one_pow, one_div]
    have h2 : dist y x < (1/2 : ℝ) ^ (n + 1) := hy
    rw [dist_eq_norm, h1] at h2
    exact le_of_lt h2
  have hmem : y - x ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (n + 1)} : Ideal ℤ_[2]) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) (n + 1)).mp hnorm
  have hker : y - x ∈ RingHom.ker (PadicInt.toZModPow (n + 1)) := by
    rw [PadicInt.ker_toZModPow]
    exact hmem
  have hEq : PadicInt.toZModPow (n + 1) y = PadicInt.toZModPow (n + 1) x := by
    have h0 : PadicInt.toZModPow (n + 1) (y - x) = 0 := by
      rw [← RingHom.mem_ker]
      exact hker
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [paritySeq_eq_parityVec (n + 1) n (Nat.lt_succ_self n) y,
    paritySeq_eq_parityVec (n + 1) n (Nat.lt_succ_self n) x, hEq]

/-- **Homeomorphism.** The parity-sequence map is a homeomorphism
`ℤ_[2] ≃ₜ (ℕ → Bool)`. -/
theorem exists_homeomorph_paritySeq :
    ∃ h : ℤ_[2] ≃ₜ (ℕ → Bool), (h : ℤ_[2] → (ℕ → Bool)) = paritySeq := by
  refine ⟨IsHomeomorph.homeomorph paritySeq ⟨continuous_paritySeq, ?_, paritySeq_bijective⟩,
    rfl⟩
  intro U hU
  have hclosed : IsClosedMap paritySeq := continuous_paritySeq.isClosedMap
  have himg : paritySeq '' U = (paritySeq '' Uᶜ)ᶜ := by
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hxU, rfl⟩
      rintro ⟨x', hx'U, hx'⟩
      have hxx : x' = x := paritySeq_bijective.injective hx'
      subst hxx
      exact hx'U hxU
    · intro hy
      obtain ⟨x, rfl⟩ := paritySeq_bijective.surjective y
      refine ⟨x, ?_, rfl⟩
      by_contra hxU
      exact hy ⟨x, hxU, rfl⟩
  rw [himg]
  exact isOpen_compl_iff.mpr (hclosed Uᶜ (isClosed_compl_iff.mpr hU))

#print axioms paritySeq_bijective
#print axioms paritySeq_T₂

end Collatz.TwoAdic

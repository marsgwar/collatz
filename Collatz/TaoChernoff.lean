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

set_option maxHeartbeats 400000 in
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
  -- Hockey-stick identity.
  have loc_hockey (n k : ℕ) :
      ∑ i ∈ Finset.range (n + 1), Nat.choose (i + k) k = Nat.choose (n + k + 1) (k + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show n + 1 + k = n + k + 1 by omega, Nat.choose_succ_succ]
      exact add_comm _ _


  -- A positive list's sum is at least its length.
  have loc_sum_ge_len (a : List ℕ) (ha : ∀ x ∈ a, 1 ≤ x) : a.length ≤ a.sum := by
    induction a with
    | nil => simp
    | cons x a ih =>
      have hx : 1 ≤ x := ha x (by simp)
      have ha' : ∀ y ∈ a, 1 ≤ y := fun y hy => ha y (by simp [hy])
      simp only [List.length_cons, List.sum_cons]
      have := ih ha'
      omega


  -- Log lower bound: `log(1+x) ≥ x/(1+x)` for `x ≥ 0`.
  have loc_log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) := by
    have h1 : (0:ℝ) < 1 + x := by linarith
    have hy : x / (1 + x) < 1 := by
      rw [div_lt_one h1]
      linarith
    have h2 : (1:ℝ) - x / (1 + x) = 1 / (1 + x) := by
      field_simp
      ring
    have h3 : Real.log (1 - x / (1 + x)) ≤ (1 - x / (1 + x)) - 1 :=
      Real.log_le_sub_one_of_pos (by
        rw [h2]
        positivity)
    rw [h2, Real.log_div (by norm_num) (ne_of_gt h1), Real.log_one] at h3
    linarith


  -- Central binomial bound by induction.
  have loc_central (m : ℕ) :
      (Nat.choose (2 * m) m : ℝ) ≤ 4 ^ m / Real.sqrt (3 * m + 1) := by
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



  -- Closed form for the point mass: the `∑'` over positive length-`m` tuples
  -- with sum `m + j` of `(1/2)^sum` is `C(m+j-1, m-1) * (1/2)^(m+j)`.
  -- Shift an `Icc 1 (j+1)` sum to a `range (j+1)` sum.
  have loc_sum_Icc_shift (f : ℕ → ℝ) : ∀ j : ℕ,
      ∑ x ∈ Finset.Icc 1 (j + 1), f x = ∑ y ∈ Finset.range (j + 1), f (y + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1 + 1), ih, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]

  -- Summability of the length-`m` geometric weight (the summability half of
  -- `list_tsum_pow` at `r = 1/2`, proved here since `list_tsum_pow` is
  -- defined later in this file).
  have loc_summable : ∀ m : ℕ,
      Summable (fun b : List ℕ => if b.length = m then (1/2:ℝ)^b.sum else 0) := by
    intro m
    induction m with
    | zero =>
      apply summable_of_ne_finset_zero (s := {[]})
      intro b hb
      simp only [Finset.mem_singleton] at hb
      by_cases hbl : b.length = 0
      · exact absurd (List.length_eq_zero_iff.mp hbl) hb
      · simp [hbl]
    | succ k ih =>
      have hsumG : Summable (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
          (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)) := by
        apply summable_mul_of_summable_norm
          (f := fun x : ℕ => (1/2:ℝ) ^ x)
          (g := fun b : List ℕ => if b.length = k then (1/2:ℝ) ^ b.sum else 0)
        · have heq : (fun x : ℕ => ‖(1/2:ℝ) ^ x‖) = (fun x : ℕ => (1/2:ℝ) ^ x) := by
            funext x
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]
          rw [heq]
          exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
        · have heq : (fun b : List ℕ => ‖if b.length = k then (1/2:ℝ) ^ b.sum else 0‖)
              = (fun b : List ℕ => if b.length = k then (1/2:ℝ) ^ b.sum else 0) := by
            funext b
            by_cases hb : b.length = k
            · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]
            · rw [ite_eq_right hb, norm_zero]
          rw [heq]
          exact ih
      have hi : Function.Injective
          (fun p : Function.support (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
            (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro ⟨p, hp⟩ ⟨q, hq⟩ h
        dsimp only at h
        injection h with h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
      have hf : Function.support (fun a : List ℕ => if a.length = k + 1 then (1/2:ℝ) ^ a.sum else 0) ⊆
          Set.range (fun p : Function.support (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
            (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
        intro a ha
        have hne : (if a.length = k + 1 then (1/2:ℝ) ^ a.sum else 0) ≠ 0 := ha
        by_cases hlen : a.length = k + 1
        · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
            cases a with
            | nil => simp at hlen
            | cons x b => exact ⟨x, b, rfl⟩
          have hb : b.length = k := by
            have h2 : (x :: b).length = k + 1 := hlen
            simpa using h2
          have hGne : (1/2:ℝ) ^ x *
              (if b.length = k then (1/2:ℝ) ^ b.sum else 0) ≠ 0 := by
            rw [ite_eq_left hb]
            exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
          exact ⟨⟨(x, b), hGne⟩, rfl⟩
        · exact absurd (ite_eq_right hlen) hne
      have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
            (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)),
          (if ((fun p : Function.support (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
            (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).length = k + 1
            then (1/2:ℝ) ^ ((fun p : Function.support (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
            (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).sum else 0)
          = (1/2:ℝ) ^ x.1.1 *
            (if x.1.2.length = k then (1/2:ℝ) ^ x.1.2.sum else 0) := by
        intro ⟨p, hp⟩
        have hpne : (1/2:ℝ) ^ p.1 *
            (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0) ≠ 0 := hp
        have hplen : p.2.length = k := by
          by_contra hcon
          apply hpne
          rw [ite_eq_right hcon, mul_zero]
        show (if (p.1 :: p.2).length = k + 1 then (1/2:ℝ) ^ (p.1 :: p.2).sum else 0) =
          (1/2:ℝ) ^ p.1 * (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)
        rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.sum_cons, pow_add]
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => (1/2:ℝ) ^ p.1 *
          (if p.2.length = k then (1/2:ℝ) ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩

  have loc_closed : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
      (∑' a : List ℕ, if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum = m + j
        then (1/2:ℝ)^a.sum else 0)
        = (Nat.choose (m + j - 1) (m - 1) : ℝ) * (1/2:ℝ)^(m + j) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro j
      rw [tsum_eq_single [1 + j]]
      · simp
      · intro b hb
        by_cases hc : b.length = 1 ∧ (∀ x ∈ b, 1 ≤ x) ∧ b.sum = 1 + j
        · obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by
            cases b with
            | nil => simp at hc
            | cons x b' =>
              cases b' with
              | nil => exact ⟨x, rfl⟩
              | cons y b'' => simp at hc
          have hx : x = 1 + j := by simpa using hc.2.2
          exact absurd (by rw [hx] : [x] = [1 + j]) hb
        · rw [ite_eq_right hc]
    | succ m hm ih =>
      intro j
      -- Step 1: cons decomposition.
      have hGne : ∀ p : ℕ × List ℕ, (if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x)
            ∧ p.1 + p.2.sum = m + 1 + j then (1/2:ℝ)^(p.1 + p.2.sum) else 0) ≠ 0 →
          1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1 + p.2.sum = m + 1 + j := by
        intro p hp
        by_contra hcon
        exact hp (ite_eq_right hcon)
      have hi : Function.Injective (fun p : Function.support (fun p : ℕ × List ℕ =>
          if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1 + p.2.sum = m + 1 + j
            then (1/2:ℝ)^(p.1 + p.2.sum) else 0) => p.1.1 :: p.1.2) := by
        intro ⟨p, hp⟩ ⟨q, hq⟩ h
        dsimp only at h
        injection h with h1 h2
        exact Subtype.ext (Prod.ext h1 h2)
      have hf : Function.support (fun a : List ℕ => if a.length = m + 1 ∧ (∀ x ∈ a, 1 ≤ x)
            ∧ a.sum = m + 1 + j then (1/2:ℝ)^a.sum else 0) ⊆
          Set.range (fun p : Function.support (fun p : ℕ × List ℕ =>
            if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1 + p.2.sum = m + 1 + j
              then (1/2:ℝ)^(p.1 + p.2.sum) else 0) => p.1.1 :: p.1.2) := by
        intro a ha
        have hne : (if a.length = m + 1 ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum = m + 1 + j
            then (1/2:ℝ)^a.sum else 0) ≠ 0 := ha
        by_cases hPc : a.length = m + 1 ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum = m + 1 + j
        · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
            cases a with
            | nil => simp at hPc
            | cons x b => exact ⟨x, b, rfl⟩
          have hb : b.length = m := by
            have h2 : (x :: b).length = m + 1 := hPc.1
            simpa using h2
          have hx : 1 ≤ x := hPc.2.1 x (by simp)
          have hpos : ∀ y ∈ b, 1 ≤ y := fun y hy => hPc.2.1 y (by simp [hy])
          have hsum : x + b.sum = m + 1 + j := by
            have h2 : (x :: b).sum = m + 1 + j := hPc.2.2
            simpa using h2
          have hGne' : (if 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y) ∧ x + b.sum = m + 1 + j
              then (1/2:ℝ)^(x + b.sum) else 0) ≠ 0 := by
            rw [ite_eq_left ⟨hx, hb, hpos, hsum⟩]
            positivity
          exact ⟨⟨(x, b), hGne'⟩, rfl⟩
        · exact absurd (ite_eq_right hPc) hne
      have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ =>
          if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1 + p.2.sum = m + 1 + j
            then (1/2:ℝ)^(p.1 + p.2.sum) else 0),
          (if (x.1.1 :: x.1.2).length = m + 1 ∧ (∀ y ∈ x.1.1 :: x.1.2, 1 ≤ y)
            ∧ (x.1.1 :: x.1.2).sum = m + 1 + j then (1/2:ℝ)^(x.1.1 :: x.1.2).sum else 0)
          = (if 1 ≤ x.1.1 ∧ x.1.2.length = m ∧ (∀ y ∈ x.1.2, 1 ≤ y)
            ∧ x.1.1 + x.1.2.sum = m + 1 + j then (1/2:ℝ)^(x.1.1 + x.1.2.sum) else 0) := by
        intro ⟨p, hp⟩
        have hc := hGne p hp
        have hcond : (p.1 :: p.2).length = m + 1 ∧ (∀ y ∈ p.1 :: p.2, 1 ≤ y)
            ∧ (p.1 :: p.2).sum = m + 1 + j := by
          refine ⟨by simp [hc.2.1], ?_, by simp [hc.2.2]⟩
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hc.1
          · exact hc.2.2.1 y hy
        show (if (p.1 :: p.2).length = m + 1 ∧ (∀ y ∈ p.1 :: p.2, 1 ≤ y)
            ∧ (p.1 :: p.2).sum = m + 1 + j then (1/2:ℝ)^(p.1 :: p.2).sum else 0)
          = (if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ y ∈ p.2, 1 ≤ y)
            ∧ p.1 + p.2.sum = m + 1 + j then (1/2:ℝ)^(p.1 + p.2.sum) else 0)
        rw [ite_eq_left hcond, ite_eq_left hc]
        simp [List.sum_cons]
      have hval : (∑' a : List ℕ, (if a.length = m + 1 ∧ (∀ x ∈ a, 1 ≤ x)
            ∧ a.sum = m + 1 + j then (1/2:ℝ)^a.sum else 0))
          = ∑' p : ℕ × List ℕ, (if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x)
            ∧ p.1 + p.2.sum = m + 1 + j then (1/2:ℝ)^(p.1 + p.2.sum) else 0) :=
        tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support (fun p : ℕ × List ℕ =>
          if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1 + p.2.sum = m + 1 + j
            then (1/2:ℝ)^(p.1 + p.2.sum) else 0) => p.1.1 :: p.1.2) hi hf hfg
      -- Step 2: iterate the pair tsum.
      have hGsumm : Summable (fun p : ℕ × List ℕ => if 1 ≤ p.1 ∧ p.2.length = m
          ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.1 + p.2.sum = m + 1 + j
          then (1/2:ℝ)^(p.1 + p.2.sum) else 0) := by
        apply Summable.of_nonneg_of_le
          (f := fun p : ℕ × List ℕ => (1/2:ℝ)^p.1 * (if p.2.length = m then (1/2:ℝ)^p.2.sum else 0))
          (fun p => by
            by_cases h : 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x)
                ∧ p.1 + p.2.sum = m + 1 + j
            · rw [ite_eq_left h]; positivity
            · rw [ite_eq_right h])
          (fun p => by
            by_cases h : 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x)
                ∧ p.1 + p.2.sum = m + 1 + j
            · rw [ite_eq_left h, pow_add, ite_eq_left h.2.1]
            · rw [ite_eq_right h]
              positivity)
          (by
            apply summable_mul_of_summable_norm
              (f := fun x : ℕ => (1/2:ℝ)^x)
              (g := fun b : List ℕ => if b.length = m then (1/2:ℝ)^b.sum else 0)
            · have heq : (fun x : ℕ => ‖(1/2:ℝ)^x‖) = (fun x : ℕ => (1/2:ℝ)^x) := by
                funext x
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]
              rw [heq]
              exact summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
                (show (1/2:ℝ) < 1 by norm_num)
            · have heq : (fun b : List ℕ => ‖if b.length = m then (1/2:ℝ)^b.sum else 0‖)
                = (fun b : List ℕ => if b.length = m then (1/2:ℝ)^b.sum else 0) := by
                funext b
                by_cases hb : b.length = m
                · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) _)]
                · rw [ite_eq_right hb, norm_zero]
              rw [heq]
              exact loc_summable m)
      have hGinner : ∀ x : ℕ, Summable (fun b : List ℕ => if 1 ≤ x ∧ b.length = m
          ∧ (∀ y ∈ b, 1 ≤ y) ∧ x + b.sum = m + 1 + j
          then (1/2:ℝ)^(x + b.sum) else 0) := by
        intro x
        apply Summable.of_nonneg_of_le
          (f := fun b : List ℕ => (1/2:ℝ)^x * (if b.length = m then (1/2:ℝ)^b.sum else 0))
          (fun b => by
            by_cases h : 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y) ∧ x + b.sum = m + 1 + j
            · rw [ite_eq_left h]; positivity
            · rw [ite_eq_right h])
          (fun b => by
            by_cases h : 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y) ∧ x + b.sum = m + 1 + j
            · rw [ite_eq_left h, pow_add]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [ite_eq_left h.2.1]
            · rw [ite_eq_right h]
              positivity)
          (Summable.mul_left _ (loc_summable m))
      have hprod : (∑' p : ℕ × List ℕ, (if 1 ≤ p.1 ∧ p.2.length = m ∧ (∀ x ∈ p.2, 1 ≤ x)
            ∧ p.1 + p.2.sum = m + 1 + j then (1/2:ℝ)^(p.1 + p.2.sum) else 0))
          = ∑' x : ℕ, ∑' b : List ℕ, (if 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y)
            ∧ x + b.sum = m + 1 + j then (1/2:ℝ)^(x + b.sum) else 0) :=
        Summable.tsum_prod' hGsumm hGinner
      -- Step 3: identify the inner sum.
      have hinner : ∀ x : ℕ, (∑' b : List ℕ, (if 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y)
            ∧ x + b.sum = m + 1 + j then (1/2:ℝ)^(x + b.sum) else 0))
          = if 1 ≤ x ∧ x ≤ j + 1 then (1/2:ℝ)^x *
              (∑' a : List ℕ, if a.length = m ∧ (∀ y ∈ a, 1 ≤ y) ∧ a.sum = m + (j + 1 - x)
                then (1/2:ℝ)^a.sum else 0) else 0 := by
        intro x
        by_cases hx : 1 ≤ x ∧ x ≤ j + 1
        · rw [ite_eq_left hx]
          have heq : (fun b : List ℕ => (if 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y)
                ∧ x + b.sum = m + 1 + j then (1/2:ℝ)^(x + b.sum) else 0))
              = fun b => (1/2:ℝ)^x * (if b.length = m ∧ (∀ y ∈ b, 1 ≤ y)
                  ∧ b.sum = m + (j + 1 - x) then (1/2:ℝ)^b.sum else 0) := by
            funext b
            by_cases hb : b.length = m ∧ (∀ y ∈ b, 1 ≤ y) ∧ b.sum = m + (j + 1 - x)
            · have hb2 : 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y) ∧ x + b.sum = m + 1 + j := by
                refine ⟨hx.1, hb.1, hb.2.1, by omega⟩
              rw [ite_eq_left hb2, ite_eq_left hb, pow_add]
            · have hb2 : ¬ (1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y) ∧ x + b.sum = m + 1 + j) := by
                intro h
                apply hb
                refine ⟨h.2.1, h.2.2.1, by omega⟩
              rw [ite_eq_right hb2, ite_eq_right hb, mul_zero]
          rw [heq, tsum_mul_left]
        · rw [ite_eq_right hx]
          have hz : ∀ b : List ℕ, (if 1 ≤ x ∧ b.length = m ∧ (∀ y ∈ b, 1 ≤ y)
              ∧ x + b.sum = m + 1 + j then (1/2:ℝ)^(x + b.sum) else 0) = 0 := by
            intro b
            rw [ite_eq_right]
            intro hb
            apply hx
            refine ⟨hb.1, ?_⟩
            by_contra hle
            push Not at hle
            have hsum := loc_sum_ge_len b hb.2.2.1
            rw [hb.2.1] at hsum
            omega
          rw [tsum_congr hz, tsum_zero]
      rw [hval, hprod, tsum_congr hinner]
      -- Step 4: outer sum is finite; substitute the induction hypothesis.
      have hfin : (∑' x : ℕ, (if 1 ≤ x ∧ x ≤ j + 1 then (1/2:ℝ)^x *
              (∑' a : List ℕ, if a.length = m ∧ (∀ y ∈ a, 1 ≤ y) ∧ a.sum = m + (j + 1 - x)
                then (1/2:ℝ)^a.sum else 0) else 0))
          = ∑ x ∈ Finset.Icc 1 (j + 1), (1/2:ℝ)^x *
              (∑' a : List ℕ, if a.length = m ∧ (∀ y ∈ a, 1 ≤ y) ∧ a.sum = m + (j + 1 - x)
                then (1/2:ℝ)^a.sum else 0) := by
        have h1 : (∑' x : ℕ, (if 1 ≤ x ∧ x ≤ j + 1 then (1/2:ℝ)^x *
                (∑' a : List ℕ, if a.length = m ∧ (∀ y ∈ a, 1 ≤ y) ∧ a.sum = m + (j + 1 - x)
                  then (1/2:ℝ)^a.sum else 0) else 0))
            = ∑ x ∈ Finset.Icc 1 (j + 1), (if 1 ≤ x ∧ x ≤ j + 1 then (1/2:ℝ)^x *
                (∑' a : List ℕ, if a.length = m ∧ (∀ y ∈ a, 1 ≤ y) ∧ a.sum = m + (j + 1 - x)
                  then (1/2:ℝ)^a.sum else 0) else 0) := by
          apply tsum_eq_sum
          intro x hx
          by_cases hxc : 1 ≤ x ∧ x ≤ j + 1
          · exfalso
            apply hx
            exact Finset.mem_Icc.mpr hxc
          · rw [ite_eq_right hxc]
        rw [h1]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_Icc] at hx
        rw [ite_eq_left hx]
      rw [hfin, loc_sum_Icc_shift]
      have hsub : ∀ y : ℕ, y ∈ Finset.range (j + 1) →
          (1/2:ℝ)^(y + 1) * (∑' a : List ℕ, if a.length = m ∧ (∀ z ∈ a, 1 ≤ z)
              ∧ a.sum = m + (j + 1 - (y + 1)) then (1/2:ℝ)^a.sum else 0)
            = (Nat.choose (m + (j - y) - 1) (m - 1) : ℝ) * (1/2:ℝ)^(m + 1 + j) := by
        intro y hy
        have hyj : y ≤ j := by
          rw [Finset.mem_range] at hy
          omega
        have h1 : j + 1 - (y + 1) = j - y := by omega
        rw [h1, ih (j - y)]
        have h3 : (1/2:ℝ)^(y + 1) * ((1/2:ℝ)^(m + (j - y))) = (1/2:ℝ)^(m + 1 + j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_left_comm, h3]
      rw [Finset.sum_congr rfl hsub]
      rw [← Finset.sum_mul]
      have hsum : ∑ y ∈ Finset.range (j + 1), (Nat.choose (m + (j - y) - 1) (m - 1) : ℝ)
          = (Nat.choose (m + j) m : ℝ) := by
        have h1 : ∑ y ∈ Finset.range (j + 1), (Nat.choose (m + (j - y) - 1) (m - 1) : ℝ)
            = ∑ t ∈ Finset.range (j + 1), (Nat.choose (m + t - 1) (m - 1) : ℝ) := by
          have h := Finset.sum_range_reflect (fun t => (Nat.choose (m + t - 1) (m - 1) : ℝ)) (j + 1)
          rw [show j + 1 - 1 = j by omega] at h
          exact h
        rw [h1]
        have h2 : ∀ t : ℕ, (Nat.choose (m + t - 1) (m - 1) : ℝ)
            = (Nat.choose (t + (m - 1)) (m - 1) : ℝ) := by
          intro t
          congr 2
          omega
        rw [Finset.sum_congr rfl (fun t _ => h2 t), ← Nat.cast_sum, loc_hockey,
          show j + (m - 1) + 1 = m + j by omega, show m - 1 + 1 = m by omega]
      rw [hsum]
      have hfin2 : (Nat.choose (m + j) m : ℝ) * (1/2:ℝ)^(m + 1 + j)
          = (Nat.choose (m + 1 + j - 1) (m + 1 - 1) : ℝ) * (1/2:ℝ)^(m + 1 + j) := by
        rw [show m + 1 + j - 1 = m + j by omega, show m + 1 - 1 = m by omega]
      exact hfin2


  -- Peak bound: the central mass `C(2m-1,m-1) * 2^{-(2m-1)} ≤ 1/√m`.
  have loc_peak (m : ℕ) (hm : 1 ≤ m) :
      (Nat.choose (2 * m - 1) (m - 1) : ℝ) * (1/2:ℝ)^(2 * m - 1) ≤ 1 / Real.sqrt m := by
    have hC : (Nat.choose (2 * m) m : ℝ) = 2 * Nat.choose (2 * m - 1) (m - 1) := by
      have h1 := Nat.choose_succ_succ (2 * m - 1) (m - 1)
      rw [show (2 * m - 1).succ = 2 * m by omega, show (m - 1).succ = m by omega] at h1
      have hsym := Nat.choose_symm (show m ≤ 2 * m - 1 by omega)
      rw [show 2 * m - 1 - m = m - 1 by omega] at hsym
      rw [← hsym] at h1
      exact_mod_cast (by omega : Nat.choose (2 * m) m = 2 * Nat.choose (2 * m - 1) (m - 1))
    have hpow : (1/2:ℝ)^(2 * m) = (1/2:ℝ)^(2 * m - 1) * (1/2) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    have hmass : (Nat.choose (2 * m - 1) (m - 1) : ℝ) * (1/2:ℝ)^(2 * m - 1)
        = (Nat.choose (2 * m) m : ℝ) * (1/2:ℝ)^(2 * m) := by
      rw [hC, hpow]
      ring
    rw [hmass]
    have h4 : (1/2:ℝ)^(2 * m) = 1 / 4 ^ m := by
      rw [div_pow, one_pow]
      congr 1
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h2 : (Nat.choose (2 * m) m : ℝ) * (1/2:ℝ)^(2 * m)
        ≤ 1 / Real.sqrt (3 * (m:ℝ) + 1) := by
      have h4ne : (4:ℝ)^m ≠ 0 := by positivity
      have hsne : Real.sqrt (3 * (m:ℝ) + 1) ≠ 0 := by
        apply ne_of_gt
        apply Real.sqrt_pos.mpr
        have hmp : (0:ℝ) < m := by exact_mod_cast hm
        linarith
      calc (Nat.choose (2 * m) m : ℝ) * (1/2:ℝ)^(2 * m)
          ≤ (4 ^ m / Real.sqrt (3 * (m:ℝ) + 1)) * (1/2:ℝ)^(2 * m) :=
            mul_le_mul_of_nonneg_right (loc_central m) (by positivity)
        _ = 1 / Real.sqrt (3 * (m:ℝ) + 1) := by
            rw [h4]
            field_simp
    calc (Nat.choose (2 * m) m : ℝ) * (1/2:ℝ)^(2 * m)
        ≤ 1 / Real.sqrt (3 * (m:ℝ) + 1) := h2
      _ ≤ 1 / Real.sqrt m := by
          apply one_div_le_one_div_of_le
          · exact Real.sqrt_pos.mpr (by exact_mod_cast hm)
          · exact Real.sqrt_le_sqrt (by
              have h0 : (0:ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
              linarith)


  -- Single-step ratio between consecutive masses.
  have loc_step (m k' : ℕ) (hm : 1 ≤ m) :
      (Nat.choose (m + (k' + 1) - 1) (k' + 1) : ℝ) * (1/2:ℝ)^(m + (k' + 1))
        = ((Nat.choose (m + k' - 1) k' : ℝ) * (1/2:ℝ)^(m + k'))
          * (((m + k' : ℕ) : ℝ) / (2 * ((k' + 1 : ℕ) : ℝ))) := by
    have key : Nat.choose (m + (k' + 1) - 1) (k' + 1) * (k' + 1)
        = Nat.choose (m + k' - 1) k' * (m + k') := by
      have s1 : Nat.choose (m + (k' + 1) - 1) (k' + 1)
          = Nat.choose (m + (k' + 1) - 1) (m - 1) := by
        rw [← Nat.choose_symm (show k' + 1 ≤ m + (k' + 1) - 1 by omega)]
        congr 1
        omega
      have s2 : Nat.choose (m + k' - 1) k' = Nat.choose (m + k' - 1) (m - 1) := by
        rw [← Nat.choose_symm (show k' ≤ m + k' - 1 by omega)]
        congr 1
        omega
      rw [s1, s2]
      have h := Nat.choose_mul_succ_eq (m + k' - 1) (m - 1)
      rw [show m + k' - 1 + 1 = m + k' by omega,
        show m + k' - (m - 1) = k' + 1 by omega] at h
      exact h.symm
    have keyR : (Nat.choose (m + (k' + 1) - 1) (k' + 1) : ℝ) * ((k':ℝ) + 1)
        = (Nat.choose (m + k' - 1) k' : ℝ) * ((m:ℝ) + (k':ℝ)) := by exact_mod_cast key
    have hpow : (1/2:ℝ)^(m + (k' + 1)) = (1/2:ℝ)^(m + k') * (1/2) := by
      conv_lhs => rw [show m + (k' + 1) = (m + k') + 1 by omega, pow_succ]
    have hC : (Nat.choose (m + (k' + 1) - 1) (k' + 1) : ℝ)
        = (Nat.choose (m + k' - 1) k' : ℝ) * (((m + k' : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) := by
      have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k'
      rw [← mul_div_assoc, eq_div_iff hk1]
      push_cast
      exact keyR
    rw [hpow, hC]
    ring


  -- Product identity: mass(b) = mass(a) * ∏ ratios, for a ≤ b.
  have loc_prod_fwd (m : ℕ) (hm : 1 ≤ m) : ∀ b a : ℕ, a ≤ b →
      (Nat.choose (m + b - 1) b : ℝ) * (1/2:ℝ)^(m + b)
        = ((Nat.choose (m + a - 1) a : ℝ) * (1/2:ℝ)^(m + a))
          * ∏ j ∈ Finset.Icc (a + 1) b, ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ))) := by
    intro b
    induction b with
    | zero =>
      intro a ha
      have h0 : a = 0 := by omega
      subst h0
      rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0)]
      simp
    | succ b ih =>
      intro a ha
      by_cases hab : a = b + 1
      · subst hab
        rw [Finset.Icc_eq_empty (by omega : ¬ b + 2 ≤ b + 1)]
        simp
      · have ha' : a ≤ b := by omega
        have h1 := ih a ha'
        rw [Finset.prod_Icc_succ_top (by omega : a + 1 ≤ b + 1)]
        conv_lhs => rw [loc_step m b hm]
        rw [show (m + (b + 1) - 1 : ℕ) = m + b by omega, h1]
        ring


  -- Arithmetic sum for the right-decay exponent: ∑_{j=m+1}^{k} (j - m + 1) = d(d+3)/2.
  have loc_sumA (m : ℕ) : ∀ k : ℕ, m ≤ k →
      ∑ j ∈ Finset.Icc (m + 1) k, ((j:ℝ) - (m:ℝ) + 1)
        = (((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m)]
      simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ k + 1), ih]
      have h1 : (((k + 1 : ℕ) : ℝ) - (m:ℝ) + 1) = (((k:ℝ) - (m:ℝ)) + 2) := by
        push_cast; ring
      have h2 : (((k + 1 : ℕ) : ℝ) - (m:ℝ)) = (((k:ℝ) - (m:ℝ)) + 1) := by
        push_cast; ring
      rw [h1, h2]
      ring


  -- Arithmetic sum for the left-decay exponent: ∑_{j=k+1}^{k+d} (m - j - 1) = (d-1)d/2
  -- where m = k+1+d.
  have loc_sumB : ∀ d k : ℕ,
      ∑ j ∈ Finset.Icc (k + 1) (k + d), (((k + 1 + d : ℕ):ℝ) - (j:ℝ) - 1)
        = (((d:ℝ) - 1) * (d:ℝ)) / 2 := by
    intro d
    induction d with
    | zero =>
      intro k
      rw [Finset.Icc_eq_empty (by omega : ¬ k + 1 ≤ k + 0)]
      simp
    | succ d ih =>
      intro k
      rw [show k + (d + 1) = k + d + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : k + 1 ≤ k + d + 1)]
      have htop : (((k + 1 + (d + 1) : ℕ):ℝ) - ((k + d + 1 : ℕ):ℝ) - 1) = 0 := by
        push_cast; ring
      rw [htop]
      have hterm : ∀ j ∈ Finset.Icc (k + 1) (k + d),
          (((k + 1 + (d + 1) : ℕ):ℝ) - (j:ℝ) - 1)
            = (((k + 1 + d : ℕ):ℝ) - (j:ℝ) - 1) + 1 := by
        intro j _
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih k,
        Finset.sum_const, Nat.card_Icc]
      rw [show k + d + 1 - (k + 1) = d by omega]
      simp only [nsmul_eq_mul, mul_one, add_zero]
      push_cast
      ring


  -- Right-decay product bound: ∏_{j=m+1}^{k} (m+j-1)/(2j) ≤ exp(-d(d+3)/(4k)), d = k-m.
  have loc_prodR (m : ℕ) (hm : 1 ≤ m) : ∀ k : ℕ, m ≤ k →
      ∏ j ∈ Finset.Icc (m + 1) k, ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
        ≤ Real.exp (-((((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / (4 * k))) := by
    intro k hk
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 1 ≤ k)
    have hkne : (k:ℝ) ≠ 0 := ne_of_gt hkpos
    have hk2 : (2:ℝ) * (k:ℝ) ≠ 0 := by positivity
    have hk4 : (4:ℝ) * (k:ℝ) ≠ 0 := by positivity
    calc ∏ j ∈ Finset.Icc (m + 1) k, ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
        ≤ ∏ j ∈ Finset.Icc (m + 1) k, Real.exp (-(((j:ℝ) - (m:ℝ) + 1) / (2 * k))) := by
          apply Finset.prod_le_prod₀
          · intro j hj
            apply div_nonneg _ (by positivity)
            positivity
          · intro j hj
            have hj1 : m + 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hj2 : j ≤ k := (Finset.mem_Icc.mp hj).2
            have hjpos : (0:ℝ) < (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
            have h2j : (2:ℝ) * (j:ℝ) ≠ 0 := by positivity
            have hfac : (((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ))
                = 1 - ((j:ℝ) - (m:ℝ) + 1) / (2 * (j : ℝ)) := by
              have e : ((m + j - 1 : ℕ) : ℝ) = (m:ℝ) + (j:ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ m + j), Nat.cast_add, Nat.cast_one]
              rw [e]
              field_simp
              ring
            rw [hfac]
            have h1 : (1:ℝ) - ((j:ℝ) - (m:ℝ) + 1) / (2 * (j : ℝ))
                ≤ Real.exp (-(((j:ℝ) - (m:ℝ) + 1) / (2 * (j : ℝ)))) := by
              have h := Real.add_one_le_exp (-(((j:ℝ) - (m:ℝ) + 1) / (2 * (j : ℝ))))
              linarith
            refine le_trans h1 (Real.exp_le_exp.mpr ?_)
            have hnum : (0:ℝ) ≤ (j:ℝ) - (m:ℝ) + 1 := by
              have hjm : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast (by omega : m ≤ j)
              linarith
            have hle : ((j:ℝ) - (m:ℝ) + 1) / (2 * k)
                ≤ ((j:ℝ) - (m:ℝ) + 1) / (2 * (j : ℝ)) := by
              apply div_le_div_of_nonneg_left hnum (by positivity : (0:ℝ) < 2 * (j:ℝ)) _
              have hjk : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hj2
              linarith
            linarith
      _ = Real.exp (-(∑ j ∈ Finset.Icc (m + 1) k, ((j:ℝ) - (m:ℝ) + 1) / (2 * k))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ = Real.exp (-((((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / (4 * k))) := by
          rw [← Finset.sum_div, loc_sumA m k hk]
          congr 1
          field_simp
          ring


  -- Left-decay product bound: ∏_{j=k+1}^{m-1} (m+j-1)/(2j) ≥ exp(∑ (m-j-1)/(2m)).
  have loc_prodL (m : ℕ) (hm : 1 ≤ m) : ∀ k : ℕ, k < m →
      ∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
        ≥ Real.exp (∑ j ∈ Finset.Icc (k + 1) (m - 1),
            (((m:ℝ) - (j:ℝ) - 1) / (2 * m))) := by
    intro k hk
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro j hj
      positivity
    · intro j hj
      have hj1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
      have hjpos : (0:ℝ) < (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have hjm : (j:ℝ) ≤ (m:ℝ) - 1 := by exact_mod_cast hj2
      have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
      have ecast : ((m + j - 1 : ℕ) : ℝ) = (m:ℝ) + (j:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m + j), Nat.cast_add, Nat.cast_one]
      have hfpos : (0:ℝ) < (((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)) := by
        apply div_pos _ (by positivity)
        have h1 : (1:ℝ) ≤ ((m + j - 1 : ℕ) : ℝ) := by
          have h : 1 ≤ m + j - 1 := by omega
          exact_mod_cast h
        linarith
      have hlog : ((m:ℝ) - (j:ℝ) - 1) / (2 * m)
          ≤ Real.log ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ))) := by
        have hx : (0:ℝ) ≤ ((m:ℝ) - (j:ℝ) - 1) / (2 * (j:ℝ)) := by
          apply div_nonneg _ (by positivity)
          linarith
        have h1 := loc_log_one_add_ge hx
        have h2 : (1:ℝ) + ((m:ℝ) - (j:ℝ) - 1) / (2 * (j:ℝ))
            = (((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)) := by
          have h2j : (2:ℝ) * (j:ℝ) ≠ 0 := by positivity
          rw [ecast]
          field_simp
          ring
        have h3 : (((m:ℝ) - (j:ℝ) - 1) / (2 * (j:ℝ)))
              / ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
            = ((m:ℝ) - (j:ℝ) - 1) / (((m + j - 1 : ℕ) : ℝ)) := by
          have h2j : (2:ℝ) * (j:ℝ) ≠ 0 := by positivity
          have hmj : (((m + j - 1 : ℕ) : ℝ)) ≠ 0 := by
            apply ne_of_gt
            have h1 : (1:ℝ) ≤ ((m + j - 1 : ℕ) : ℝ) := by
              have h : 1 ≤ m + j - 1 := by omega
              exact_mod_cast h
            linarith
          rw [ecast]
          field_simp
        rw [h2] at h1
        rw [h3] at h1
        have h4 : ((m:ℝ) - (j:ℝ) - 1) / (2 * m)
            ≤ ((m:ℝ) - (j:ℝ) - 1) / (((m + j - 1 : ℕ) : ℝ)) := by
          apply div_le_div_of_nonneg_left _ _ _
          · linarith
          · have h1 : (1:ℝ) ≤ ((m + j - 1 : ℕ) : ℝ) := by
              have h : 1 ≤ m + j - 1 := by omega
              exact_mod_cast h
            linarith
          · linarith
        exact le_trans h4 h1
      calc Real.exp (((m:ℝ) - (j:ℝ) - 1) / (2 * m))
          ≤ Real.exp (Real.log ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))) :=
            Real.exp_le_exp.mpr hlog
        _ = (((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)) := Real.exp_log hfpos


  -- Peak mass at k = m: C(2m-1,m) * 2^{-(2m)} ≤ 1/√m.
  have loc_peak_mass (m : ℕ) (hm : 1 ≤ m) :
      (Nat.choose (m + m - 1) m : ℝ) * (1/2:ℝ)^(m + m) ≤ 1 / Real.sqrt m := by
    have hsym : Nat.choose (2 * m - 1) m = Nat.choose (2 * m - 1) (m - 1) := by
      rw [← Nat.choose_symm (show m ≤ 2 * m - 1 by omega)]
      congr 1
      omega
    have h1 : (Nat.choose (m + m - 1) m : ℝ) * (1/2:ℝ)^(m + m)
        = (1/2) * ((Nat.choose (2 * m - 1) (m - 1) : ℝ) * (1/2:ℝ)^(2 * m - 1)) := by
      rw [show m + m - 1 = 2 * m - 1 by omega, show m + m = 2 * m by omega, hsym]
      have hpow : (1/2:ℝ)^(2 * m) = (1/2:ℝ)^(2 * m - 1) * (1/2) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
      rw [hpow]
      ring
    rw [h1]
    calc (1/2) * ((Nat.choose (2 * m - 1) (m - 1) : ℝ) * (1/2:ℝ)^(2 * m - 1))
        ≤ (1/2) * (1 / Real.sqrt m) := by
          apply mul_le_mul_of_nonneg_left (loc_peak m hm) (by norm_num)
      _ ≤ 1 / Real.sqrt m := by
          have hpos : (0:ℝ) ≤ 1 / Real.sqrt m := by positivity
          linarith


  -- The mass bound: C(m+k-1,k) * 2^{-(m+k)} ≤ 4 * exp(-min((k-m)²/(100m), |k-m|/10)) / √m.
  have loc_mass_bound_right (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hkm : m ≤ k) :
      (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
        ≤ 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m)) (|(k:ℝ) - (m:ℝ)| / 10))
          / Real.sqrt m := by
    have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
    have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hsqrtpos : (0:ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have hmass_nn : ∀ t : ℕ, 0 ≤ (Nat.choose (m + t - 1) t : ℝ) * (1/2:ℝ)^(m + t) := by
      intro t
      positivity
    have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hd0 : (0:ℝ) ≤ (k:ℝ) - (m:ℝ) := by
      have h : (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkm
      linarith
    have hprod := loc_prod_fwd m hm k m hkm
    have hprodR := loc_prodR m hm k hkm
    have hpeak := loc_peak_mass m hm
    have hmk_le : (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
        ≤ (1 / Real.sqrt m)
          * Real.exp (-((((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / (4 * k))) := by
      rw [hprod]
      apply mul_le_mul hpeak hprodR _ _
      · apply Finset.prod_nonneg
        intro j _
        apply div_nonneg _ (by positivity)
        positivity
      · positivity
    have hminS : min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m)) (|(k:ℝ) - (m:ℝ)| / 10)
        ≤ (((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / (4 * k) := by
      have h1 : ((k:ℝ) - (m:ℝ))^2 / (4 * k)
          ≤ ((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3) / (4 * k) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h3 : (0:ℝ) ≤ 3 * ((k:ℝ) - (m:ℝ)) := by positivity
        nlinarith [h3]
      have habs : |(k:ℝ) - (m:ℝ)| = (k:ℝ) - (m:ℝ) := abs_of_nonneg hd0
      by_cases hd : (k:ℝ) - (m:ℝ) ≤ 10 * m
      · rw [habs, min_eq_left]
        · have h2 : ((k:ℝ) - (m:ℝ))^2 / (100 * m) ≤ ((k:ℝ) - (m:ℝ))^2 / (4 * k) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 4 * k) _
            have hkk : (k:ℝ) ≤ 11 * m := by
              have e : (k:ℝ) = (m:ℝ) + ((k:ℝ) - (m:ℝ)) := by ring
              linarith [hd]
            linarith [hkk]
          exact le_trans h2 h1
        · rw [div_le_iff₀ (by positivity : (0:ℝ) < 100 * m)]
          have h10 : (0:ℝ) ≤ (10 * m - ((k:ℝ) - (m:ℝ))) := by linarith [hd]
          nlinarith [mul_nonneg hd0 h10]
      · push Not at hd
        rw [habs, min_eq_right]
        · have h3 : ((k:ℝ) - (m:ℝ)) / 10 ≤ ((k:ℝ) - (m:ℝ))^2 / (4 * k) := by
            have hdpos : (0:ℝ) < (k:ℝ) - (m:ℝ) := by linarith [hd]
            have e : ((k:ℝ) - (m:ℝ)) / 10
                = ((k:ℝ) - (m:ℝ))^2 / (10 * ((k:ℝ) - (m:ℝ))) := by
              have hdne : (k:ℝ) - (m:ℝ) ≠ 0 := ne_of_gt hdpos
              have h10d : (10:ℝ) * ((k:ℝ) - (m:ℝ)) ≠ 0 := by positivity
              field_simp
            rw [e]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 4 * k) _
            have e2 : (k:ℝ) = (m:ℝ) + ((k:ℝ) - (m:ℝ)) := by ring
            linarith [hd]
          exact le_trans h3 h1
        · have hdpos : (0:ℝ) < (k:ℝ) - (m:ℝ) := by linarith [hd]
          have e : ((k:ℝ) - (m:ℝ)) / 10
              = ((k:ℝ) - (m:ℝ))^2 / (10 * ((k:ℝ) - (m:ℝ))) := by
            have hdne : (k:ℝ) - (m:ℝ) ≠ 0 := ne_of_gt hdpos
            have h10d : (10:ℝ) * ((k:ℝ) - (m:ℝ)) ≠ 0 := by positivity
            field_simp
          rw [e]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 100 * m) _
          linarith [hd]
    have hexp : Real.exp (-((((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / (4 * k)))
        ≤ 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
            (|(k:ℝ) - (m:ℝ)| / 10)) := by
      have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have e4 : (4:ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      conv_rhs => rw [e4, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hminS, hlog4]
    calc (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
        ≤ (1 / Real.sqrt m)
          * Real.exp (-((((k:ℝ) - (m:ℝ)) * (((k:ℝ) - (m:ℝ)) + 3)) / (4 * k))) := hmk_le
      _ ≤ (1 / Real.sqrt m) * (4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
            (|(k:ℝ) - (m:ℝ)| / 10))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
            (|(k:ℝ) - (m:ℝ)| / 10)) / Real.sqrt m := by ring

  have loc_mass_bound_left (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hkm : k < m) :
      (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
        ≤ 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m)) (|(k:ℝ) - (m:ℝ)| / 10))
          / Real.sqrt m := by
    have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
    have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hsqrtpos : (0:ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have hmass_nn : ∀ t : ℕ, 0 ≤ (Nat.choose (m + t - 1) t : ℝ) * (1/2:ℝ)^(m + t) := by
      intro t
      positivity
    have hdk : 1 ≤ m - k := by omega
    have hD : ((m - k : ℕ) : ℝ) = (m:ℝ) - (k:ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ m)]
    have hprod := loc_prod_fwd m hm m k (by omega : k ≤ m)
    have hIcc : Finset.Icc (k + 1) m = Finset.Icc (k + 1) ((m - 1) + 1) := by
      congr 1
      omega
    rw [hIcc] at hprod
    have hfacm : ((((m + ((m - 1) + 1) - 1 : ℕ) : ℝ)) / (2 * (((m - 1) + 1 : ℕ) : ℝ)))
        = ((2 * (m:ℝ) - 1)) / (2 * m) := by
      have e1 : ((m + ((m - 1) + 1) - 1 : ℕ) : ℝ) = 2 * (m:ℝ) - 1 := by
        rw [show m + ((m - 1) + 1) - 1 = 2 * m - 1 by omega,
          Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        ring
      have e2 : (((m - 1) + 1 : ℕ) : ℝ) = (m:ℝ) := by
        rw [show (m - 1) + 1 = m by omega]
      rw [e1, e2]
    have hsplit : ∏ j ∈ Finset.Icc (k + 1) ((m - 1) + 1),
          ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
        = (∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ))))
          * (((2 * (m:ℝ) - 1)) / (2 * m)) := by
      rw [Finset.prod_Icc_succ_top (by omega : k + 1 ≤ m - 1 + 1)]
      rw [hfacm]
    rw [hsplit] at hprod
    have h2m1 : (0:ℝ) < 2 * (m:ℝ) - 1 := by linarith [hm1]
    have h2m1nn : (0:ℝ) ≤ 2 * (m:ℝ) - 1 := h2m1.le
    have hr : ((2 * (m:ℝ) - 1) / (2 * (m:ℝ))) * ((2 * (m:ℝ)) / (2 * (m:ℝ) - 1)) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq]
      · ring
      · exact mul_ne_zero (by positivity : (2:ℝ) * (m:ℝ) ≠ 0) (ne_of_gt h2m1)
    have hmk2 : (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
          * ∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
        = ((Nat.choose (m + m - 1) m : ℝ) * (1/2:ℝ)^(m + m))
          * ((2 * (m:ℝ)) / (2 * (m:ℝ) - 1)) := by
      calc (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            * ∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))
          = ((Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            * ∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ)))) * 1 := by
            rw [mul_one]
        _ = ((Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            * ∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ))))
            * ((((2 * (m:ℝ) - 1) / (2 * (m:ℝ)))) * ((2 * (m:ℝ)) / (2 * (m:ℝ) - 1))) := by
            rw [hr]
        _ = ((Nat.choose (m + m - 1) m : ℝ) * (1/2:ℝ)^(m + m))
            * ((2 * (m:ℝ)) / (2 * (m:ℝ) - 1)) := by
            rw [hprod]
            ring
    have hsumB : ∑ j ∈ Finset.Icc (k + 1) (m - 1), (((m:ℝ) - (j:ℝ) - 1) / (2 * m))
        = ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m)) := by
      rw [← Finset.sum_div]
      have hsum := loc_sumB (m - k - 1) k
      have hIcc2 : Finset.Icc (k + 1) (m - 1) = Finset.Icc (k + 1) (k + (m - k - 1)) := by
        congr 1
        omega
      have hsum2 : ∀ j ∈ Finset.Icc (k + 1) (m - 1),
          ((m:ℝ) - (j:ℝ) - 1) = (((k + 1 + (m - k - 1) : ℕ):ℝ) - (j:ℝ) - 1) := by
        intro j _
        have e : ((k + 1 + (m - k - 1) : ℕ):ℝ) = (m:ℝ) := by
          rw [show k + 1 + (m - k - 1) = m by omega]
        rw [e]
      rw [Finset.sum_congr rfl hsum2, hIcc2, hsum]
      have eD : ((m - k - 1 : ℕ) : ℝ) = (m:ℝ) - (k:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m - k), Nat.cast_sub (by omega : k ≤ m)]
        push_cast
        ring
      rw [eD]
      have h2m : (2:ℝ) * (m:ℝ) ≠ 0 := by positivity
      have h4m : (4:ℝ) * (m:ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hprodL := loc_prodL m hm k hkm
    have hpeak := loc_peak_mass m hm
    have hkey : (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
          * Real.exp ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m))
        ≤ 2 / Real.sqrt m := by
      calc (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            * Real.exp ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m))
          ≤ (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            * ∏ j ∈ Finset.Icc (k + 1) (m - 1), ((((m + j - 1 : ℕ) : ℝ)) / (2 * (j : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (hmass_nn k)
            rw [← hsumB]
            exact hprodL
        _ = ((Nat.choose (m + m - 1) m : ℝ) * (1/2:ℝ)^(m + m))
            * ((2 * (m:ℝ)) / (2 * (m:ℝ) - 1)) := hmk2
        _ ≤ (1 / Real.sqrt m) * 2 := by
            apply mul_le_mul hpeak _ _ _
            · rw [div_le_iff₀ h2m1]
              linarith [hm1]
            · exact div_nonneg (by positivity) h2m1nn
            · positivity
        _ = 2 / Real.sqrt m := by ring
    have hmkL : (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
        ≤ (2 / Real.sqrt m)
          * Real.exp (-((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m))) := by
      have h1 : (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            * Real.exp ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m))
            * Real.exp (-((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m)))
          ≤ (2 / Real.sqrt m)
            * Real.exp (-((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m))) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
      exact h1
    by_cases hD3 : (m:ℝ) - (k:ℝ) ≤ 3
    · -- crude case: mass k ≤ 2/√m and min ≤ log 2
      have hS'nn : (0:ℝ) ≤ ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m)) := by
        rw [← hD]
        have hdn1 : 1 ≤ m - k := hdk
        have hdn3 : m - k ≤ 3 := by
          have h : ((m - k : ℕ) : ℝ) ≤ 3 := by rw [hD]; linarith [hD3]
          exact_mod_cast h
        interval_cases m - k <;> positivity
      have hexp1 : (1:ℝ) ≤ Real.exp ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m)) :=
        Real.one_le_exp_iff.mpr hS'nn
      have hmass2 : (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k) ≤ 2 / Real.sqrt m := by
        calc (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
            = (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k) * 1 := by rw [mul_one]
          _ ≤ (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
              * Real.exp ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m)) := by
              apply mul_le_mul_of_nonneg_left hexp1 (hmass_nn k)
          _ ≤ 2 / Real.sqrt m := hkey
      have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
        have h := loc_log_one_add_ge (show (0:ℝ) ≤ 1 by norm_num)
        norm_num at h
        exact h
      have hminlog : min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m)) (|(k:ℝ) - (m:ℝ)| / 10)
          ≤ Real.log 2 := by
        apply le_trans (min_le_left _ _)
        have hDnn : (0:ℝ) ≤ (m:ℝ) - (k:ℝ) := by
          have h : (k:ℝ) < (m:ℝ) := by exact_mod_cast hkm
          linarith
        have hDsq : ((k:ℝ) - (m:ℝ))^2 ≤ 9 := by
          have h1 : ((k:ℝ) - (m:ℝ))^2 = ((m:ℝ) - (k:ℝ))^2 := by ring
          rw [h1]
          nlinarith [mul_nonneg (show (0:ℝ) ≤ 3 - ((m:ℝ) - (k:ℝ)) by linarith [hD3])
            (show (0:ℝ) ≤ 3 + ((m:ℝ) - (k:ℝ)) by linarith [hDnn])]
        have h1 : ((k:ℝ) - (m:ℝ))^2 / (100 * m) ≤ 9 / (100 * m) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_right hDsq (by positivity)
        have h2 : (9:ℝ) / (100 * m) ≤ 9 / 100 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 100) _
          linarith [hm1]
        have h3 : (9:ℝ) / 100 ≤ 1 / 2 := by norm_num
        linarith [h1, h2, h3, hlog2]
      have hexp2 : (2:ℝ) ≤ 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
          (|(k:ℝ) - (m:ℝ)| / 10)) := by
        have h : (1/2:ℝ) ≤ Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
            (|(k:ℝ) - (m:ℝ)| / 10)) := by
          have e : (1/2:ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]
          rw [e]
          apply Real.exp_le_exp.mpr
          linarith [hminlog]
        linarith [h]
      calc (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
          ≤ 2 / Real.sqrt m := hmass2
        _ = (1 / Real.sqrt m) * 2 := by ring
        _ ≤ (1 / Real.sqrt m) * (4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
              (|(k:ℝ) - (m:ℝ)| / 10))) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
              (|(k:ℝ) - (m:ℝ)| / 10)) / Real.sqrt m := by ring
    · -- D ≥ 4: min ≤ S'
      push Not at hD3
      have hD4 : (4:ℝ) ≤ (m:ℝ) - (k:ℝ) := by
        have h : ((m - k : ℕ) : ℝ) > 3 := by rw [hD]; linarith [hD3]
        have h2 : 3 < m - k := by
          have h3 : ((3:ℕ):ℝ) < ((m - k : ℕ) : ℝ) := by
            push_cast
            exact h
          exact_mod_cast h3
        have h' : (4:ℝ) ≤ ((m - k : ℕ) : ℝ) := by
          have h4 : 4 ≤ m - k := by omega
          exact_mod_cast h4
        rw [hD] at h'
        exact h'
      have hsq : (4:ℝ) ≤ ((m:ℝ) - (k:ℝ) - 2)^2 := by
        have h : (2:ℝ)^2 ≤ ((m:ℝ) - (k:ℝ) - 2)^2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ (m:ℝ) - (k:ℝ) - 2) 2
        norm_num at h
        linarith [h]
      have hkey2 : ((m:ℝ) - (k:ℝ))^2 / 4
          ≤ ((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1) := by
        have hpoly : ((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1) - ((m:ℝ) - (k:ℝ))^2 / 4
            = (3 * ((m:ℝ) - (k:ℝ) - 2)^2 - 4) / 4 := by ring
        linarith [hsq]
      have hminS' : min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m)) (|(k:ℝ) - (m:ℝ)| / 10)
          ≤ ((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m)) := by
        have hS'1 : ((m:ℝ) - (k:ℝ))^2 / (16 * m)
            ≤ ((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1) / (4 * m) := by
          have e : ((m:ℝ) - (k:ℝ))^2 / (16 * m)
              = (((m:ℝ) - (k:ℝ))^2 / 4) / (4 * m) := by
            rw [div_div]
            congr 1
            ring
          rw [e]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_right hkey2 (by positivity)
        have habs : |(k:ℝ) - (m:ℝ)| = (m:ℝ) - (k:ℝ) := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (by
            have h : (k:ℝ) < (m:ℝ) := by exact_mod_cast hkm
            linarith)
        by_cases hd : (m:ℝ) - (k:ℝ) ≤ 10 * m
        · rw [habs, min_eq_left]
          · have h2 : ((k:ℝ) - (m:ℝ))^2 / (100 * m) ≤ ((m:ℝ) - (k:ℝ))^2 / (16 * m) := by
              have e : ((k:ℝ) - (m:ℝ))^2 = ((m:ℝ) - (k:ℝ))^2 := by ring
              rw [e]
              apply div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 16 * m) _
              linarith [hm1]
            exact le_trans h2 hS'1
          · have e : ((k:ℝ) - (m:ℝ))^2 = ((m:ℝ) - (k:ℝ))^2 := by ring
            rw [e, div_le_iff₀ (by positivity : (0:ℝ) < 100 * m)]
            have hDnn : (0:ℝ) ≤ (m:ℝ) - (k:ℝ) := by
              have h : (k:ℝ) < (m:ℝ) := by exact_mod_cast hkm
              linarith
            nlinarith [mul_nonneg hDnn (show (0:ℝ) ≤ 10 * m - ((m:ℝ) - (k:ℝ)) by linarith [hd])]
        · push Not at hd
          rw [habs, min_eq_right]
          · have h2 : ((m:ℝ) - (k:ℝ)) / 10 ≤ ((m:ℝ) - (k:ℝ))^2 / (16 * m) := by
              have hDpos : (0:ℝ) < (m:ℝ) - (k:ℝ) := by
                have h : (k:ℝ) < (m:ℝ) := by exact_mod_cast hkm
                linarith
              have e : ((m:ℝ) - (k:ℝ)) / 10
                  = ((m:ℝ) - (k:ℝ))^2 / (10 * ((m:ℝ) - (k:ℝ))) := by
                have hDne : (m:ℝ) - (k:ℝ) ≠ 0 := ne_of_gt hDpos
                have h10D : (10:ℝ) * ((m:ℝ) - (k:ℝ)) ≠ 0 := by positivity
                field_simp
              rw [e]
              apply div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 16 * m) _
              linarith [hd]
            exact le_trans h2 hS'1
          · have e : ((k:ℝ) - (m:ℝ))^2 = ((m:ℝ) - (k:ℝ))^2 := by ring
            rw [e]
            have hDpos : (0:ℝ) < (m:ℝ) - (k:ℝ) := by
              have h : (k:ℝ) < (m:ℝ) := by exact_mod_cast hkm
              linarith
            have e2 : ((m:ℝ) - (k:ℝ)) / 10
                = ((m:ℝ) - (k:ℝ))^2 / (10 * ((m:ℝ) - (k:ℝ))) := by
              have hDne : (m:ℝ) - (k:ℝ) ≠ 0 := ne_of_gt hDpos
              have h10D : (10:ℝ) * ((m:ℝ) - (k:ℝ)) ≠ 0 := by positivity
              field_simp
            rw [e2]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 100 * m) _
            linarith [hd]
      calc (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
          ≤ (2 / Real.sqrt m)
            * Real.exp (-((((m:ℝ) - (k:ℝ) - 2) * ((m:ℝ) - (k:ℝ) - 1)) / (4 * m))) := hmkL
        _ ≤ (2 / Real.sqrt m) * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
              (|(k:ℝ) - (m:ℝ)| / 10)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            linarith [hminS']
        _ = (1 / Real.sqrt m) * (2 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
              (|(k:ℝ) - (m:ℝ)| / 10))) := by ring
        _ ≤ (1 / Real.sqrt m) * (4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
              (|(k:ℝ) - (m:ℝ)| / 10))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hpos : (0:ℝ) ≤ Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
                (|(k:ℝ) - (m:ℝ)| / 10)) := (Real.exp_pos _).le
            linarith [hpos]
        _ = 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m))
              (|(k:ℝ) - (m:ℝ)| / 10)) / Real.sqrt m := by ring


  have loc_mass_bound (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
      (Nat.choose (m + k - 1) k : ℝ) * (1/2:ℝ)^(m + k)
        ≤ 4 * Real.exp (-min ((((k:ℝ) - (m:ℝ)) ^ 2) / (100 * m)) (|(k:ℝ) - (m:ℝ)| / 10))
          / Real.sqrt m := by
    by_cases hkm : m ≤ k
    · exact loc_mass_bound_right m hm k hkm
    · exact loc_mass_bound_left m hm k (by omega)


  refine ⟨4, 1 / 10, by norm_num, by norm_num, ?_⟩
  intro m hm L
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hsqrtpos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  by_cases hL : L < (m : ℤ)
  · have hzero : (∑' a : List ℕ,
        if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ (a.sum : ℤ) = L
        then (1 / 2 : ℝ) ^ a.sum
        else 0) = 0 := by
      have hterm : ∀ a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ (a.sum : ℤ) = L
          then (1 / 2 : ℝ) ^ a.sum else 0) = 0 := by
        intro a
        by_cases ha : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ (a.sum : ℤ) = L
        · obtain ⟨h1, h2, h3⟩ := ha
          have hge : m ≤ a.sum := by
            have hle := loc_sum_ge_len a h2
            omega
          have hgeZ : (m : ℤ) ≤ (a.sum : ℤ) := by exact_mod_cast hge
          rw [h3] at hgeZ
          omega
        · rw [ite_eq_right ha]
      rw [tsum_congr (fun a => hterm a), tsum_zero]
    rw [hzero]
    have henv_nn : 0 ≤ chernoffEnv (m : ℝ) ((1 / 10 : ℝ) * ((L : ℝ) - 2 * (m : ℝ))) := by
      unfold chernoffEnv
      exact (Real.exp_pos _).le
    exact div_nonneg (mul_nonneg (by norm_num) henv_nn) hsqrtpos.le
  · push Not at hL
    obtain ⟨k, hk⟩ : ∃ k : ℕ, L = (m : ℤ) + (k : ℤ) := ⟨(L - (m : ℤ)).toNat, by omega⟩
    rw [hk]
    have hiff : ∀ a : List ℕ,
        (a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ (a.sum : ℤ) = (m : ℤ) + (k : ℤ))
          ↔ (a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum = m + k) := by
      intro a
      constructor
      · intro h
        refine ⟨h.1, h.2.1, ?_⟩
        have hcast : (a.sum : ℤ) = ((m + k : ℕ) : ℤ) := by
          rw [Nat.cast_add]
          exact h.2.2
        exact_mod_cast hcast
      · intro h
        refine ⟨h.1, h.2.1, ?_⟩
        rw [← Nat.cast_add]
        exact_mod_cast h.2.2
    have hcong : (∑' a : List ℕ,
        if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ (a.sum : ℤ) = (m : ℤ) + (k : ℤ)
        then (1 / 2 : ℝ) ^ a.sum else 0)
        = (∑' a : List ℕ,
          if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum = m + k
          then (1 / 2 : ℝ) ^ a.sum else 0) := by
      apply tsum_congr
      intro a
      simp only [hiff a]
    rw [hcong, loc_closed m hm k]
    have hchoose : Nat.choose (m + k - 1) k = Nat.choose (m + k - 1) (m - 1) := by
      rw [← Nat.choose_symm (show k ≤ m + k - 1 by omega)]
      congr 1
      omega
    have henv : chernoffEnv (m : ℝ) ((1 / 10 : ℝ) * (((((m : ℤ) + (k : ℤ)) : ℤ) : ℝ) - 2 * (m : ℝ)))
        = Real.exp (-min ((((k : ℝ) - (m : ℝ)) ^ 2) / (100 * (m : ℝ)))
          (|(k : ℝ) - (m : ℝ)| / 10)) := by
      unfold chernoffEnv
      have h1 : (1 / 10 : ℝ) * (((((m : ℤ) + (k : ℤ)) : ℤ) : ℝ) - 2 * (m : ℝ))
          = ((k : ℝ) - (m : ℝ)) / 10 := by
        push_cast
        ring
      rw [h1]
      have hA : (((k : ℝ) - (m : ℝ)) / 10) ^ 2 / (m : ℝ)
          = ((k : ℝ) - (m : ℝ)) ^ 2 / (100 * (m : ℝ)) := by
        rw [div_pow, div_div]
        congr 1
        ring
      have hB : |((k : ℝ) - (m : ℝ)) / 10| = |(k : ℝ) - (m : ℝ)| / 10 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (10 : ℝ))]
      rw [hA, hB]
    rw [← hchoose, henv]
    exact loc_mass_bound m hm k

lemma exp_taylor_bound (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - 1 - x| ≤ x ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hx)
  have h3 : (Complex.exp (x : ℂ) - 1 - (x : ℂ)) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]; push_cast; ring
  rw [h3, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h
  exact h

/-- MGF ratio bound, positive side: for `0 ≤ s ≤ 1/5`,
`e^{-s}/(2 - e^s) ≤ e^{3s^2}`. -/
lemma mgf_ratio_pos (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 5) :
    Real.exp (-s) / (2 - Real.exp s) ≤ Real.exp (3 * s ^ 2) := by
  have hE := exp_taylor_bound s (by rw [abs_of_nonneg hs0]; linarith)
  have hE' : Real.exp s ≤ 1 + s + s ^ 2 := by
    have := abs_le.mp hE
    linarith [this.2]
  have hA : Real.exp (-s) ≤ 1 / (1 + s) := by
    have h1 : (1:ℝ) + s ≤ Real.exp s := by
      have := Real.add_one_le_exp s
      linarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (show (0:ℝ) < 1 + s by linarith) h1
  have hB : (1:ℝ) - s - s ^ 2 ≤ 2 - Real.exp s := by linarith
  have hC : (0:ℝ) < 1 - s - s ^ 2 := by nlinarith [hs0, hs, sq_nonneg s]
  have hD : (0:ℝ) < 2 - Real.exp s := by linarith
  have hE1 : (0:ℝ) < 1 + s := by linarith
  have step1 : Real.exp (-s) / (2 - Real.exp s) ≤ (1 / (1 + s)) / (1 - s - s ^ 2) := by
    gcongr
  have step2 : (1 / (1 + s)) / (1 - s - s ^ 2) = 1 / ((1 + s) * (1 - s - s ^ 2)) := by
    rw [div_div]
  have step3 : (1:ℝ) / ((1 + s) * (1 - s - s ^ 2)) ≤ 1 + 3 * s ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (1 + s) * (1 - s - s ^ 2))]
    have h2 : s ^ 3 ≤ s ^ 2 / 5 := by
      have h := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
      nlinarith [h]
    have h3 : s ^ 4 ≤ s ^ 2 / 25 := by
      have h1 : s ^ 2 ≤ s / 5 := by
        have h := mul_le_mul_of_nonneg_right hs hs0
        nlinarith [h]
      have h : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      rw [h]
      have h' := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      nlinarith [h']
    have h4 : s ^ 5 ≤ s ^ 2 / 125 := by
      have h : s ^ 5 = s ^ 2 * s ^ 3 := by ring
      rw [h]
      have h' := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
      nlinarith [h']
    have hexp : (1 + 3 * s ^ 2) * ((1 + s) * (1 - s - s ^ 2))
        = 1 + (s ^ 2 - s ^ 3 - 6 * s ^ 4 - 3 * s ^ 5) := by ring
    rw [hexp]
    linarith [h2, h3, h4, sq_nonneg s]
  have step4 : (1:ℝ) + 3 * s ^ 2 ≤ Real.exp (3 * s ^ 2) := by
    have := Real.add_one_le_exp (3 * s ^ 2)
    linarith
  rw [step2] at step1
  exact le_trans (le_trans step1 step3) step4

/-- MGF ratio bound, negative side: for `0 ≤ u ≤ 1/5`,
`e^u/(2 - e^{-u}) ≤ e^{3u^2}`. -/
lemma mgf_ratio_neg (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 5) :
    Real.exp u / (2 - Real.exp (-u)) ≤ Real.exp (3 * u ^ 2) := by
  have hE := exp_taylor_bound u (by rw [abs_of_nonneg hu0]; linarith)
  have hE1 : Real.exp u ≤ 1 + u + u ^ 2 := by
    have := abs_le.mp hE
    linarith [this.2]
  have hE2 := exp_taylor_bound (-u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith)
  have hE3 : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
    have h := (abs_le.mp hE2).2
    rw [neg_sq] at h
    linarith
  have hB : (1:ℝ) + u - u ^ 2 ≤ 2 - Real.exp (-u) := by linarith
  have hC : (0:ℝ) < 1 + u - u ^ 2 := by nlinarith [hu0, hu, sq_nonneg u]
  have hD : (0:ℝ) < 2 - Real.exp (-u) := by linarith
  have step1 : Real.exp u / (2 - Real.exp (-u)) ≤ (1 + u + u ^ 2) / (1 + u - u ^ 2) := by
    gcongr
  have step2 : (1 + u + u ^ 2) / (1 + u - u ^ 2) ≤ 1 + 3 * u ^ 2 := by
    rw [div_le_iff₀ hC]
    have h1 : u ^ 4 ≤ u ^ 3 := by
      calc u ^ 4 = u ^ 3 * u := by ring
        _ ≤ u ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (by linarith : u ≤ 1) (pow_nonneg hu0 3)
        _ = u ^ 3 := mul_one _
    have hexp : (1 + 3 * u ^ 2) * (1 + u - u ^ 2)
        = (1 + u + u ^ 2) + (u ^ 2 + 3 * u ^ 3 - 3 * u ^ 4) := by ring
    rw [hexp]
    linarith [h1, pow_nonneg hu0 3, sq_nonneg u]
  have step3 : (1:ℝ) + 3 * u ^ 2 ≤ Real.exp (3 * u ^ 2) := by
    have := Real.add_one_le_exp (3 * u ^ 2)
    linarith
  exact le_trans (le_trans step1 step2) step3

/-- Generalised `hQ`: for `0 < r < 1`, the `∑'` of `r ^ b.sum` over lists of
length `k` is `(1 - r)⁻¹ ^ k`. -/
lemma list_tsum_pow (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ k : ℕ, Summable (fun b : List ℕ => if b.length = k then r ^ b.sum else 0) ∧
      (∑' b : List ℕ, (if b.length = k then r ^ b.sum else 0)) = (1 - r)⁻¹ ^ k := by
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
    have hsumG : Summable (fun p : ℕ × List ℕ => r ^ p.1 *
        (if p.2.length = k then r ^ p.2.sum else 0)) := by
      apply summable_mul_of_summable_norm
        (f := fun x : ℕ => r ^ x)
        (g := fun b : List ℕ => if b.length = k then r ^ b.sum else 0)
      · have heq : (fun x : ℕ => ‖r ^ x‖) = (fun x : ℕ => r ^ x) := by
          funext x
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0.le _)]
        rw [heq]
        exact summable_geometric_of_lt_one hr0.le hr1
      · have heq : (fun b : List ℕ => ‖if b.length = k then r ^ b.sum else 0‖)
            = (fun b : List ℕ => if b.length = k then r ^ b.sum else 0) := by
          funext b
          by_cases hb : b.length = k
          · rw [ite_eq_left hb, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0.le _)]
          · rw [ite_eq_right hb, norm_zero]
        rw [heq]
        exact ih.1
    have hi : Function.Injective
        (fun p : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
      intro ⟨p, hp⟩ ⟨q, hq⟩ h
      dsimp only at h
      injection h with h1 h2
      exact Subtype.ext (Prod.ext h1 h2)
    have hf : Function.support (fun a : List ℕ => if a.length = k + 1 then r ^ a.sum else 0) ⊆
        Set.range (fun p : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) => p.1.1 :: p.1.2) := by
      intro a ha
      have hne : (if a.length = k + 1 then r ^ a.sum else 0) ≠ 0 := ha
      by_cases hlen : a.length = k + 1
      · obtain ⟨x, b, rfl⟩ : ∃ x b, a = x :: b := by
          cases a with
          | nil => simp at hlen
          | cons x b => exact ⟨x, b, rfl⟩
        have hb : b.length = k := by
          have h2 : (x :: b).length = k + 1 := hlen
          simpa using h2
        have hGne : r ^ x *
            (if b.length = k then r ^ b.sum else 0) ≠ 0 := by
          rw [ite_eq_left hb]
          exact mul_ne_zero (pow_ne_zero _ hr0.ne') (pow_ne_zero _ hr0.ne')
        exact ⟨⟨(x, b), hGne⟩, rfl⟩
      · exact absurd (ite_eq_right hlen) hne
    have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)),
        (if ((fun p : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).length = k + 1
          then r ^ ((fun p : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) => p.1.1 :: p.1.2) x).sum else 0)
        = r ^ x.1.1 *
          (if x.1.2.length = k then r ^ x.1.2.sum else 0) := by
      intro ⟨p, hp⟩
      have hpne : r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0) ≠ 0 := hp
      have hplen : p.2.length = k := by
        by_contra hcon
        apply hpne
        rw [ite_eq_right hcon, mul_zero]
      show (if (p.1 :: p.2).length = k + 1 then r ^ (p.1 :: p.2).sum else 0) =
        r ^ p.1 * (if p.2.length = k then r ^ p.2.sum else 0)
      rw [ite_eq_left (by simp [hplen]), ite_eq_left hplen, List.sum_cons, pow_add]
    have hval : (∑' a : List ℕ, (if a.length = k + 1 then r ^ a.sum else 0))
        = ∑' p : ℕ × List ℕ, (r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) :=
      tsum_eq_tsum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg
    have hsumF : Summable (fun a : List ℕ => if a.length = k + 1 then r ^ a.sum else 0) := by
      obtain ⟨s, hs⟩ := hsumG
      exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
        (fun p : Function.support (fun p : ℕ × List ℕ => r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0)) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
    have hprod : (∑' p : ℕ × List ℕ, (r ^ p.1 *
          (if p.2.length = k then r ^ p.2.sum else 0))) = (1 - r)⁻¹ * (1 - r)⁻¹ ^ k := by
      have htsum : (∑' p : ℕ × List ℕ, (r ^ p.1 *
            (if p.2.length = k then r ^ p.2.sum else 0)))
          = (∑' x : ℕ, r ^ x) *
            (∑' b : List ℕ, (if b.length = k then r ^ b.sum else 0)) :=
        (Summable.tsum_mul_tsum (summable_geometric_of_lt_one hr0.le hr1) ih.1 hsumG).symm
      rw [htsum, tsum_geometric_of_lt_one hr0.le hr1, ih.2]
    refine ⟨hsumF, ?_⟩
    rw [hval, hprod, pow_succ]
    ring

/-- Shift helper: `(b.map (·+1)).sum = b.sum + b.length`. -/
lemma hsum_map' (b : List ℕ) : (b.map (·+1)).sum = b.sum + b.length := by
  induction b with
  | nil => simp
  | cons x b ih =>
    show (x + 1) + (b.map (·+1)).sum = (x + b.sum) + (b.length + 1)
    rw [ih]
    omega

/-- Shift helper: `(b.map (·+1)).map (·-1) = b`. -/
lemma hmap_inv' (b : List ℕ) : (b.map (·+1)).map (·-1) = b := by
  induction b with
  | nil => rfl
  | cons x b ih => simp only [List.map_cons, Nat.add_sub_cancel, ih]

/-- Shift helper: for positive `a`, `(a.map (·-1)).map (·+1) = a`. -/
lemma hmap_pos' (a : List ℕ) (ha : ∀ x ∈ a, 1 ≤ x) : (a.map (·-1)).map (·+1) = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hx : 1 ≤ x := ha x (by simp)
    have ha' : ∀ y ∈ a, 1 ≤ y := fun y hy => ha y (by simp [hy])
    simp only [List.map_cons, Nat.sub_add_cancel hx, ih ha']



/-- The moment generating function of the `Geom(2)^m` sum: for `e^t < 2`,
`∑'_{a positive, |a|=m} (1/2)^{a.sum} e^{t(a.sum - 2m)} = (e^{-t}/(2-e^t))^m`. -/
lemma geom_mgf (t : ℝ) (ht : Real.exp t < 2) :
    ∀ m : ℕ, Summable (fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        then (1/2:ℝ)^a.sum * Real.exp (t * ((a.sum:ℝ) - 2*(m:ℝ))) else 0) ∧
      (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        then (1/2:ℝ)^a.sum * Real.exp (t * ((a.sum:ℝ) - 2*(m:ℝ))) else 0))
        = (Real.exp (-t) / (2 - Real.exp t))^m := by
  have ht0 : (0:ℝ) < Real.exp t / 2 := by positivity
  have ht1 : Real.exp t / 2 < 1 := by linarith
  have hA := list_tsum_pow (Real.exp t / 2) ht0 ht1
  intro m
  have hsumG : Summable (fun b : List ℕ => (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
      (if b.length = m then (Real.exp t / 2)^b.sum else 0)) := by
    apply Summable.mul_left
    exact (hA m).1
  have hvalG : (∑' b : List ℕ, ((1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
      (if b.length = m then (Real.exp t / 2)^b.sum else 0)))
      = (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) * (1 - Real.exp t / 2)⁻¹ ^ m := by
    rw [tsum_mul_left, (hA m).2]
  have hi : Function.Injective (fun b : Function.support (fun b : List ℕ =>
      (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
        (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) := by
    intro ⟨b, hb⟩ ⟨c, hc⟩ h
    dsimp only at h
    have hbc : b = c := by
      have h1 := congrArg (List.map (·-1)) h
      rwa [hmap_inv', hmap_inv'] at h1
    exact Subtype.ext hbc
  have hf : Function.support (fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        then (1/2:ℝ)^a.sum * Real.exp (t * ((a.sum:ℝ) - 2*(m:ℝ))) else 0) ⊆
      Set.range (fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) := by
    intro a ha
    have hne : (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        then (1/2:ℝ)^a.sum * Real.exp (t * ((a.sum:ℝ) - 2*(m:ℝ))) else 0) ≠ 0 := ha
    by_cases hPc : a.length = m ∧ ∀ x ∈ a, 1 ≤ x
    · refine ⟨⟨a.map (·-1), ?_⟩, ?_⟩
      · show (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
            (if (a.map (·-1)).length = m then (Real.exp t / 2)^(a.map (·-1)).sum else 0) ≠ 0
        have hlen : (a.map (·-1)).length = m := by
          rw [List.length_map]; exact hPc.1
        rw [ite_eq_left hlen]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Real.exp_pos _).ne') (pow_ne_zero _ ht0.ne')
      · exact hmap_pos' a hPc.2
    · exact absurd (ite_eq_right hPc) hne
  have hfg : ∀ x : Function.support (fun b : List ℕ =>
      (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
        (if b.length = m then (Real.exp t / 2)^b.sum else 0)),
      (if ((fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) x).length = m ∧
          ∀ y ∈ ((fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) x), 1 ≤ y
        then (1/2:ℝ)^((fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) x).sum *
          Real.exp (t * (((((fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) x) : List ℕ).sum : ℝ) - 2*(m:ℝ))) else 0)
      = (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
        (if x.1.length = m then (Real.exp t / 2)^x.1.sum else 0) := by
    intro ⟨b, hb⟩
    have hplen : b.length = m := by
      by_contra hcon
      apply hb
      show (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0) = 0
      rw [ite_eq_right hcon, mul_zero]
    have hcond : (b.map (·+1)).length = m ∧ ∀ y ∈ b.map (·+1), 1 ≤ y := by
      constructor
      · rw [List.length_map]; exact hplen
      · intro y hy
        rw [List.mem_map] at hy
        obtain ⟨z, _, hz⟩ := hy
        rw [← hz]; exact Nat.le_add_left 1 z
    have hsum1 : (b.map (·+1)).sum = b.sum + m := by rw [hsum_map', hplen]
    show (if (b.map (·+1)).length = m ∧ ∀ y ∈ b.map (·+1), 1 ≤ y
        then (1/2:ℝ)^(b.map (·+1)).sum *
          Real.exp (t * ((((b.map (·+1) : List ℕ).sum : ℝ)) - 2*(m:ℝ))) else 0)
        = (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)
    rw [ite_eq_left hcond, ite_eq_left hplen, hsum1, Nat.cast_add]
    have hexp : t * (((b.sum : ℝ) + (m : ℝ)) - 2 * (m : ℝ))
        = t * (b.sum : ℝ) + (-t * (m : ℝ)) := by ring
    rw [hexp, Real.exp_add]
    have hpow1 : (1/2:ℝ)^(b.sum + m) = (1/2:ℝ)^m * (1/2:ℝ)^b.sum := by
      rw [pow_add, mul_comm]
    rw [hpow1]
    have hpow2 : (Real.exp t / 2)^b.sum = Real.exp (t * (b.sum : ℝ)) * (1/2:ℝ)^b.sum := by
      rw [div_pow, ← Real.exp_nat_mul, one_div_pow, div_eq_mul_one_div, mul_comm (↑b.sum : ℝ) t]
    rw [hpow2]
    ring
  have hval : (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        then (1/2:ℝ)^a.sum * Real.exp (t * ((a.sum:ℝ) - 2*(m:ℝ))) else 0))
      = ∑' b : List ℕ, ((1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
        (if b.length = m then (Real.exp t / 2)^b.sum else 0)) :=
    tsum_eq_tsum_of_ne_zero_bij
      (fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) hi hf hfg
  have hsumF : Summable (fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
      then (1/2:ℝ)^a.sum * Real.exp (t * ((a.sum:ℝ) - 2*(m:ℝ))) else 0) := by
    obtain ⟨s, hs⟩ := hsumG
    exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
      (fun b : Function.support (fun b : List ℕ =>
        (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) *
          (if b.length = m then (Real.exp t / 2)^b.sum else 0)) => b.1.map (·+1)) hi hf hfg).mpr hs⟩
  refine ⟨hsumF, ?_⟩
  rw [hval, hvalG]
  have hfinal : (1/2:ℝ)^m * Real.exp (-t * (m:ℝ)) * (1 - Real.exp t / 2)⁻¹ ^ m
      = (Real.exp (-t) / (2 - Real.exp t))^m := by
    have he1 : Real.exp (-t * (m:ℝ)) = (Real.exp (-t))^m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have he2 : (1 - Real.exp t / 2)⁻¹ = 2 / (2 - Real.exp t) := by
      rw [show (1:ℝ) - Real.exp t / 2 = (2 - Real.exp t) / 2 by ring, inv_div]
    have hbase : (1/2:ℝ) * Real.exp (-t) * (2 / (2 - Real.exp t))
        = Real.exp (-t) / (2 - Real.exp t) := by
      have hne : (2:ℝ) - Real.exp t ≠ 0 := ne_of_gt (by linarith)
      field_simp
    rw [he1, he2, ← mul_pow, ← mul_pow, hbase]
  exact hfinal

/-- One-sided tail bound via the MGF: for `s = ±1`, the `s`-directed tail is at most
`e^{-t·lam}` times the `s*t` MGF ratio. -/
lemma tail_one_sided (m : ℕ) (lam : ℝ) (t s : ℝ) (ht0 : 0 ≤ t)
    (hst : Real.exp (s * t) < 2) :
    Summable (fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) ∧
    (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
    ≤ Real.exp (-t * lam) * (Real.exp (-(s * t)) / (2 - Real.exp (s * t)))^m := by
  have hmgf := geom_mgf (s * t) hst m
  have hF_nonneg : ∀ a : List ℕ, (0:ℝ) ≤ (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
      s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
    intro a
    by_cases h : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam
    · rw [ite_eq_left h]; positivity
    · rw [ite_eq_right h]
  have hF_le : ∀ a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
      s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)
      ≤ Real.exp (-t * lam) * (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        then (1/2:ℝ)^a.sum * Real.exp ((s * t) * ((a.sum:ℝ) - 2*(m:ℝ))) else 0) := by
    intro a
    by_cases h : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
      have hw : (0:ℝ) < (1/2:ℝ)^a.sum := by positivity
      have hexp : (1:ℝ) ≤ Real.exp (-t * lam) * Real.exp ((s * t) * ((a.sum:ℝ) - 2*(m:ℝ))) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have h1 : s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam := h.2.2
        have h2 : (s * t) * ((a.sum:ℝ) - 2*(m:ℝ)) = t * (s * ((a.sum:ℝ) - 2*(m:ℝ))) := by ring
        rw [h2]
        have h3 : t * lam ≤ t * (s * ((a.sum:ℝ) - 2*(m:ℝ))) :=
          mul_le_mul_of_nonneg_left h1 ht0
        linarith
      calc (1/2:ℝ)^a.sum = (1/2:ℝ)^a.sum * 1 := by rw [mul_one]
        _ ≤ (1/2:ℝ)^a.sum * (Real.exp (-t * lam) * Real.exp ((s * t) * ((a.sum:ℝ) - 2*(m:ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp hw.le
        _ = Real.exp (-t * lam) * ((1/2:ℝ)^a.sum * Real.exp ((s * t) * ((a.sum:ℝ) - 2*(m:ℝ)))) := by ring
    · rw [ite_eq_right h]
      exact mul_nonneg (Real.exp_pos _).le (by
        by_cases hg2 : a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
        · rw [ite_eq_left hg2]; positivity
        · rw [ite_eq_right hg2])
  have hF_sum : Summable (fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
      s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
    apply Summable.of_nonneg_of_le hF_nonneg hF_le
    exact Summable.mul_left _ hmgf.1
  refine ⟨hF_sum, ?_⟩
  calc (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
          s * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
      ≤ ∑' a : List ℕ, (Real.exp (-t * lam) * (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
          then (1/2:ℝ)^a.sum * Real.exp ((s * t) * ((a.sum:ℝ) - 2*(m:ℝ))) else 0)) :=
        Summable.tsum_le_tsum hF_le hF_sum (Summable.mul_left _ hmgf.1)
    _ = Real.exp (-t * lam) * (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
          then (1/2:ℝ)^a.sum * Real.exp ((s * t) * ((a.sum:ℝ) - 2*(m:ℝ))) else 0)) := tsum_mul_left
    _ = Real.exp (-t * lam) * (Real.exp (-(s * t)) / (2 - Real.exp (s * t)))^m := by
        rw [hmgf.2]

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
  refine ⟨2, 1/10, by norm_num, by norm_num, ?_⟩
  intro m hm lam hlam
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hexp5 : Real.exp (1/5 : ℝ) < 2 := by
    have h := exp_taylor_bound (1/5 : ℝ) (by norm_num)
    have h2 : Real.exp (1/5:ℝ) - 1 - 1/5 ≤ (1/5:ℝ)^2 := le_trans (le_abs_self _) h
    norm_num at h2
    linarith
  set t : ℝ := min (1/5) (lam / (6 * (m:ℝ))) with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact le_min (by norm_num) (by positivity)
  have ht5 : t ≤ 1/5 := by rw [ht]; exact min_le_left _ _
  have hexpt : Real.exp t < 2 := by
    calc Real.exp t ≤ Real.exp (1/5) := Real.exp_le_exp.mpr ht5
      _ < 2 := hexp5
  have hexp_neg : Real.exp (-t) < 2 := by
    have h1 : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    calc Real.exp (-t) ≤ 1 := h1
      _ < 2 := by norm_num
  obtain ⟨hsumP, hboundP⟩ := tail_one_sided m lam t 1 ht0 (by simpa using hexpt)
  obtain ⟨hsumM, hboundM⟩ := tail_one_sided m lam t (-1) ht0 (by simpa using hexp_neg)
  have hboundP' : (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
      (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
      ≤ Real.exp (-t * lam) * (Real.exp (-t) / (2 - Real.exp t))^m := by
    simpa using hboundP
  have hboundM' : (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
      (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
      ≤ Real.exp (-t * lam) * (Real.exp t / (2 - Real.exp (-t)))^m := by
    simpa using hboundM
  have hRP : (Real.exp (-t) / (2 - Real.exp t))^m ≤ Real.exp (3 * (m:ℝ) * t^2) := by
    have hbase : (0:ℝ) ≤ Real.exp (-t) / (2 - Real.exp t) := by
      apply div_nonneg (Real.exp_pos _).le
      linarith
    calc (Real.exp (-t) / (2 - Real.exp t))^m ≤ (Real.exp (3 * t^2))^m :=
          pow_le_pow_left₀ hbase (mgf_ratio_pos t ht0 ht5) m
      _ = Real.exp ((m:ℝ) * (3 * t^2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (3 * (m:ℝ) * t^2) := by congr 1; ring
  have hRM : (Real.exp t / (2 - Real.exp (-t)))^m ≤ Real.exp (3 * (m:ℝ) * t^2) := by
    have hbase : (0:ℝ) ≤ Real.exp t / (2 - Real.exp (-t)) := by
      apply div_nonneg (Real.exp_pos _).le
      have h1 : Real.exp (-t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      linarith
    calc (Real.exp t / (2 - Real.exp (-t)))^m ≤ (Real.exp (3 * t^2))^m :=
          pow_le_pow_left₀ hbase (mgf_ratio_neg t ht0 ht5) m
      _ = Real.exp ((m:ℝ) * (3 * t^2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (3 * (m:ℝ) * t^2) := by congr 1; ring
  have hsplit : (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0))
      ≤ (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
          (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
        + (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
          (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)) := by
    have hpt : ∀ a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0)
        ≤ (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
            (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)
          + (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
            (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
      intro a
      by_cases hlen : a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
      · by_cases habs : |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam
        · have hdisj : (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam ∨
              (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam := by
            rcases abs_choice ((a.sum:ℝ) - 2*(m:ℝ)) with h | h
            · left
              rw [one_mul, ← h]; exact habs
            · right
              rw [neg_one_mul, ← h]
              exact habs
          rcases hdisj with h1 | h1
          · have hFp : (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)
              = (1/2:ℝ)^a.sum := ite_eq_left ⟨hlen.1, hlen.2, h1⟩
            rw [ite_eq_left ⟨hlen.1, hlen.2, habs⟩, hFp]
            have hnn : (0:ℝ) ≤ (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
              by_cases h2 : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                  (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam
              · rw [ite_eq_left h2]; positivity
              · rw [ite_eq_right h2]
            linarith
          · have hFm : (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)
              = (1/2:ℝ)^a.sum := ite_eq_left ⟨hlen.1, hlen.2, h1⟩
            rw [ite_eq_left ⟨hlen.1, hlen.2, habs⟩, hFm]
            have hnn : (0:ℝ) ≤ (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
              by_cases h2 : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                  (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam
              · rw [ite_eq_left h2]; positivity
              · rw [ite_eq_right h2]
            linarith
        · rw [ite_eq_right (fun h => habs h.2.2)]
          have hnn1 : (0:ℝ) ≤ (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
              (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
            by_cases h2 : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam
            · rw [ite_eq_left h2]; positivity
            · rw [ite_eq_right h2]
          have hnn2 : (0:ℝ) ≤ (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
              (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0) := by
            by_cases h2 : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
                (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam
            · rw [ite_eq_left h2]; positivity
            · rw [ite_eq_right h2]
          linarith
      · rw [ite_eq_right (fun h => hlen ⟨h.1, h.2.1⟩),
          ite_eq_right (fun h => hlen ⟨h.1, h.2.1⟩),
          ite_eq_right (fun h => hlen ⟨h.1, h.2.1⟩)]
        norm_num
    have hsumF : Summable (fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0) :=
      Summable.of_nonneg_of_le (fun a => by
        by_cases h : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam
        · rw [ite_eq_left h]; positivity
        · rw [ite_eq_right h]) hpt (hsumP.add hsumM)
    calc (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0))
        ≤ ∑' a : List ℕ, ((if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
              (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)
            + (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
              (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)) :=
          Summable.tsum_le_tsum hpt hsumF (hsumP.add hsumM)
      _ = (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
            (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
          + (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
            (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)) :=
          Summable.tsum_add hsumP hsumM
  have hT : (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
        |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0))
      ≤ 2 * Real.exp (-t * lam + 3 * (m:ℝ) * t^2) := by
    calc (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
            |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0))
        ≤ (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
              (1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0))
            + (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
              (-1:ℝ) * ((a.sum:ℝ) - 2*(m:ℝ)) ≥ lam then (1/2:ℝ)^a.sum else 0)) := hsplit
      _ ≤ Real.exp (-t * lam) * (Real.exp (-t) / (2 - Real.exp t))^m
            + Real.exp (-t * lam) * (Real.exp t / (2 - Real.exp (-t)))^m :=
          add_le_add hboundP' hboundM'
      _ ≤ Real.exp (-t * lam) * Real.exp (3 * (m:ℝ) * t^2)
            + Real.exp (-t * lam) * Real.exp (3 * (m:ℝ) * t^2) :=
          add_le_add (mul_le_mul_of_nonneg_left hRP (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hRM (Real.exp_pos _).le)
      _ = 2 * Real.exp (-t * lam + 3 * (m:ℝ) * t^2) := by
          rw [← Real.exp_add]; ring
  -- final comparison against the envelope
  have henv : Real.exp (-t * lam + 3 * (m:ℝ) * t^2) ≤ chernoffEnv m ((1/10) * lam) := by
    unfold chernoffEnv
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/10) * lam)]
    apply Real.exp_le_exp.mpr
    have hkey : t * lam - 3 * (m:ℝ) * t^2 ≥
        min (((1/10) * lam)^2 / (m:ℝ)) ((1/10) * lam) := by
      by_cases hcase : lam ≤ 6 * (m:ℝ) / 5
      · have ht_eq : t = lam / (6 * (m:ℝ)) := by
          rw [ht]
          apply min_eq_right
          rw [div_le_iff₀ (by positivity : (0:ℝ) < 6 * (m:ℝ))]
          linarith
        have hval : t * lam - 3 * (m:ℝ) * t^2 = lam^2 / (12 * (m:ℝ)) := by
          rw [ht_eq]
          field_simp
          ring
        have hmin1 : min (((1/10) * lam)^2 / (m:ℝ)) ((1/10) * lam)
            ≤ ((1/10) * lam)^2 / (m:ℝ) := min_le_left _ _
        have hform : ((1/10) * lam)^2 / (m:ℝ) = lam^2 / (100 * (m:ℝ)) := by
          field_simp
          ring
        have hle : lam^2 / (100 * (m:ℝ)) ≤ lam^2 / (12 * (m:ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith
        rw [hval]
        exact le_trans (le_trans hmin1 (hform ▸ le_refl _)) hle
      · have ht_eq : t = 1/5 := by
          rw [ht]
          apply min_eq_left
          rw [le_div_iff₀ (by positivity : (0:ℝ) < 6 * (m:ℝ))]
          have hgt : 6 * (m:ℝ) / 5 < lam := lt_of_not_ge hcase
          linarith
        have hval : t * lam - 3 * (m:ℝ) * t^2 = lam / 5 - 3 * (m:ℝ) / 25 := by
          rw [ht_eq]; ring
        have hmin2 : min (((1/10) * lam)^2 / (m:ℝ)) ((1/10) * lam) ≤ (1/10) * lam :=
          min_le_right _ _
        have hgt : 6 * (m:ℝ) / 5 < lam := lt_of_not_ge hcase
        rw [hval]
        have hge : (1/10) * lam ≤ lam / 5 - 3 * (m:ℝ) / 25 := by linarith
        exact le_trans hmin2 hge
    linarith
  calc (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧
          |(a.sum:ℝ) - 2*(m:ℝ)| ≥ lam then (1/2:ℝ)^a.sum else 0))
      ≤ 2 * Real.exp (-t * lam + 3 * (m:ℝ) * t^2) := hT
    _ ≤ 2 * chernoffEnv m ((1/10) * lam) :=
        mul_le_mul_of_nonneg_left henv (by norm_num)

end Collatz.TaoChernoff

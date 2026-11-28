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

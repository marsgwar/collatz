import Collatz.TaoFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Tao 2019, slice 4: stabilisation of first passage (§5, Proposition 1.11)

Skeleton: definitions and the statement of Proposition 1.11, proof pending
(`sorry`). Design approved 2026-12-07 (`~/workspace/prop111-design.md`).
Check with `lake build Collatz.TaoFirstPassage` — 0 errors, only the
skeleton `sorry` warning(s).

## What this is

The fourth slice of Tao's "Almost all orbits of the Collatz map attain almost
bounded values" (arXiv:1909.03562): Proposition 1.11, the stabilisation of
the first-passage distribution `Pass_x(N_y)` as the log-uniform sampling
scale `y` moves from `x^α` to `x^{α²}` (`α = 1.001`). It consumes
Proposition 1.9 (§4, `Collatz.TaoSyracuse`) and Proposition 1.14 (§6/§7,
`Collatz.TaoFourier`), and is consumed by Theorem 3.1 (§3, later slice).

## Paper references (arXiv v7)

- §1.3: `T_x(N) = inf{n : Syr^n(N) ≤ x}`, `Pass_x(N) = Syr^{T_x(N)}(N)`
  (convention `Pass_x(N) = 1` if `T_x(N) = ∞`); `N_y ~ Log(2ℕ+1 ∩ [y, y^α])`.
- (1.18): `α = 1.001`. Proposition 1.11: (1.19) `P(T_x(N_y) = ∞) ≪ x^{-c}`
  for `y = x^α, x^{α²}`; (1.20)
  `d_TV(Pass_x(N_{x^α}), Pass_x(N_{x^{α²}})) ≪ log^{-c} x`, where `d_TV`
  is (1.9), `Σ_r |P(X=r) − P(Y=r)|` — no factor `1/2`.
- (1.10): event probabilities are controlled by `d_TV` (`tv_event_le`).
- §5 proof: bridge `N_y` to Proposition 1.9 (log-weights over residue
  classes), Chernoff for (1.19), Proposition 5.2 orbit tracking, Lemma 5.3
  CRT/harmonic bound, Proposition 1.14 assembly. See design doc.

## Statement-design notes

- `∃ C c X₀` quantified **before** `∀ x`: §3's telescope applies
  Proposition 1.11 at `x^{α^{-j}}` for all `j`, so uniformity in `x` is
  the entire content. `X₀` ("sufficiently large `x`") rather than
  `∀ x ≥ 2`: for small `x` the interval `[x^α, x^{α²}]` can contain no
  odd integer at all, making the log-uniform law degenerate.
- `x, y : ℝ` throughout (paper thresholds are real; §3 telescopes through
  real powers). `y ^ alpha` is `Real.rpow`.
- `passLoc x N ≤ max ⌊x⌋₊ 1` always, so the TV distance in (1.20) is a
  finite sum over `Finset.range (⌊x⌋₊ + 2)`, not a `∑'`.
- The `Pass = 1` convention on `T_x = ∞` is the paper's; §3 separates
  `T_x < ∞` explicitly because `1` would otherwise contaminate its event.
- `logProb` is general over `Finset ℕ`: §3/Theorem 1.3 need
  `Log(2ℕ+1 ∩ [1,x])` and `Log(ℕ+1 ∩ [1,x])`, same def, different `R`.
- Independence: formalised from Tao's paper + Mathlib only.
-/

open Classical
open Collatz.TaoSyracuse
open Collatz.TaoMixing
open Collatz.TaoChernoff
open Collatz.TaoFourier
open scoped BigOperators

namespace Collatz.TaoFirstPassage

/-- `α = 1.001` (1.18), as an exact rational-valued real. -/
noncomputable def alpha : ℝ := 1001 / 1000

lemma alpha_gt_one : 1 < alpha := by
  unfold alpha
  norm_num

/-- First passage time `T_x(N) ∈ ℕ∞` (`⊤` = the Syracuse orbit of `N`
never drops to `≤ x`). Paper §1.3. -/
noncomputable def firstPassTime (x : ℝ) (N : ℕ) : ℕ∞ :=
  if h : ∃ n : ℕ, (Syr^[n] N : ℝ) ≤ x then (Nat.find h : ℕ∞) else ⊤

/-- First passage location `Pass_x(N) = Syr^{T_x(N)}(N)`, with the paper
convention `Pass_x(N) = 1` if `T_x(N) = ∞`. Paper §1.3. -/
noncomputable def passLoc (x : ℝ) (N : ℕ) : ℕ :=
  if h : ∃ n : ℕ, (Syr^[n] N : ℝ) ≤ x then Syr^[Nat.find h] N else 1

/-- Log-uniform weights on a finset `R` of positive integers (paper
Definition 1.2): `P(N) ∝ 1/N` for `N ∈ R`, `0` outside. Degenerate
(identically `0`) if `R` is empty. -/
noncomputable def logProb (R : Finset ℕ) (N : ℕ) : ℝ :=
  if N ∈ R then (N : ℝ)⁻¹ / ∑ M ∈ R, (M : ℝ)⁻¹ else 0

/-- Odd integers in `[y, y^α]`: the support of `N_y`. -/
noncomputable def logInterval (y : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈y⌉₊ ⌊y ^ alpha⌋₊).filter Odd

/-- Event probability `P(P(N_y))` under the log-uniform law `N_y` on
`logInterval y`. Classical decidability, so no `DecidablePred` burden
downstream. -/
noncomputable def logEventProb (y : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ N ∈ logInterval y, if P N then logProb (logInterval y) N else 0

/-- Distribution of `Pass_x(N_y)` as a mass function on `ℕ`. -/
noncomputable def passProb (x y : ℝ) (M : ℕ) : ℝ :=
  logEventProb y (fun N => passLoc x N = M)

/-- Skeleton sanity lemma: `logProb` is a genuine probability law on any
nonempty finset of positive integers (pins down non-degeneracy of `N_y`
once `logInterval y` is nonempty, which holds for large `y`). -/
lemma logProb_sum_eq_one {R : Finset ℕ} (hR : R.Nonempty) (h0 : 0 ∉ R) :
    ∑ N ∈ R, logProb R N = 1 := by
  have hsum_pos : 0 < ∑ M ∈ R, (M : ℝ)⁻¹ := by
    apply Finset.sum_pos
    · intro M hM
      have hM0 : M ≠ 0 := fun h => h0 (h ▸ hM)
      positivity
    · exact hR
  have : (∑ N ∈ R, logProb R N)
      = ∑ N ∈ R, (N : ℝ)⁻¹ / ∑ M ∈ R, (M : ℝ)⁻¹ :=
    Finset.sum_congr rfl (fun N hN => by simp [logProb, hN])
  rw [this, ← Finset.sum_div]
  exact div_self (ne_of_gt hsum_pos)

/-- (1.10), left half: an event probability difference is controlled by
the TV sum (paper normalisation, no factor `1/2`). Stated generally over
mass functions `p q` on a finset `s`; §3 applies it to `passProb` at the
two scales with the single event `E_{N₀}`. -/
lemma tv_event_le (p q : ℕ → ℝ) (s : Finset ℕ) (E : Set ℕ) :
    |∑ M ∈ s, (if M ∈ E then p M - q M else 0)| ≤ ∑ M ∈ s, |p M - q M| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro M _
  split_ifs with hM
  · exact le_rfl
  · simp [abs_nonneg]

/-! ### Proposition 1.11, part (1.19) (proved in scratch_119.lean, transplanted 2026-12-07) -/


/-- Offset bound: for positive entries, `F_n(a) ≤ (3/2)^n`. -/
lemma syrOffset_le (a : List ℕ) (hpos : ∀ x ∈ a, 1 ≤ x) :
    syrOffset a ≤ (3 / 2 : ℚ) ^ a.length := by
  induction a with
  | nil => simp [syrOffset]
  | cons b l ih =>
    have hb : 1 ≤ b := hpos b (by simp)
    have hl : ∀ x ∈ l, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    have hsum : l.length ≤ l.sum := by
      have h : (l.map (fun _ => 1)).sum ≤ (l.map id).sum :=
        List.sum_le_sum (fun x hx => hl x hx)
      simpa using h
    rw [syrOffset_cons, List.length_cons]
    have h1 : (3 : ℚ) ^ l.length / (2 : ℚ) ^ (b + l.sum)
        ≤ (1 / 2) * (3 / 2 : ℚ) ^ l.length := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (b + l.sum))]
      have h2 : (2 : ℚ) ^ (b + l.sum) ≥ (2 : ℚ) ^ (l.length + 1) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      calc (3 : ℚ) ^ l.length
          = (1 / 2) * (3 / 2 : ℚ) ^ l.length * (2 : ℚ) ^ (l.length + 1) := by
            rw [div_pow]; field_simp; ring
        _ ≤ (1 / 2) * (3 / 2 : ℚ) ^ l.length * (2 : ℚ) ^ (b + l.sum) := by
            apply mul_le_mul_of_nonneg_left h2
            positivity
    calc (3 : ℚ) ^ l.length / (2 : ℚ) ^ (b + l.sum) + syrOffset l
        ≤ (1 / 2) * (3 / 2 : ℚ) ^ l.length + (3 / 2 : ℚ) ^ l.length :=
          add_le_add h1 (ih hl)
      _ = (3 / 2 : ℚ) ^ (l.length + 1) := by ring

/-- Harmonic sum over `[A, B]`: `Σ 1/k ≤ 1/A + log (B/A)`. -/
lemma harmonic_Icc_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, (1 : ℝ) / k ≤ 1 / A + Real.log (B / A) := by
  have hterm : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / (k + 1)
      ≤ Real.log (k + 1) - Real.log k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < k / (k + 1) by positivity)
    rw [Real.log_div (ne_of_gt hk0) (by positivity)] at h
    have h2 : (k : ℝ) / (k + 1) - 1 = -(1 / (k + 1)) := by
      field_simp; ring
    rw [h2] at h
    linarith
  have hsplit : ∑ k ∈ Finset.Icc A B, (1 : ℝ) / k
      = 1 / A + ∑ k ∈ Finset.Ico A B, (1 : ℝ) / (k + 1) := by
    have hIcc : Finset.Icc A B = Finset.Ico A (B + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range]
    have hlen : B + 1 - A = (B - A) + 1 := by omega
    rw [hlen, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring
  rw [hsplit]
  have hle : ∑ k ∈ Finset.Ico A B, (1 : ℝ) / (k + 1)
      ≤ ∑ k ∈ Finset.Ico A B, (Real.log (k + 1) - Real.log k) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hterm k (by omega)
  have htele : ∑ k ∈ Finset.Ico A B, (Real.log (k + 1) - Real.log k)
      = Real.log B - Real.log A := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub' (fun k => -Real.log ((A + k : ℕ) : ℝ)) (B - A)
    rw [show A + (B - A) = B by omega, Nat.add_zero] at h
    have hsum : (∑ k ∈ Finset.range (B - A),
          (Real.log (((A + k : ℕ) : ℝ) + 1) - Real.log ((A + k : ℕ) : ℝ)))
        = ∑ i ∈ Finset.range (B - A),
          (-Real.log ((A + i : ℕ) : ℝ) - -Real.log ((A + (i + 1) : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    linarith [h, hsum.le, hsum.ge]
  have hlog : Real.log B - Real.log A = Real.log (B / A) := by
    have hB : ((B : ℝ)) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
    have hA' : ((A : ℝ)) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
    exact (Real.log_div hB hA').symm
  linarith [hle, htele.le, hlog.le]

/-- At least half (minus a half) of `[a, b]` is odd. -/
lemma card_odd_Icc (a b : ℕ) :
    ((b : ℝ) - a) / 2 ≤ ((Finset.Icc a b).filter Odd).card := by
  by_cases hab : a ≤ b
  · have htotal : (Finset.Icc a b).card = b + 1 - a := Nat.card_Icc a b
    have hsplit : (Finset.Icc a b).filter Odd ∪ (Finset.Icc a b).filter Even
        = Finset.Icc a b := by
      ext N
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Nat.even_or_odd N with he | ho
        · exact Or.inr ⟨h, he⟩
        · exact Or.inl ⟨h, ho⟩
    have hdisj : Disjoint ((Finset.Icc a b).filter Odd)
        ((Finset.Icc a b).filter Even) := by
      rw [Finset.disjoint_filter]
      intro N _ ho he
      exact Nat.not_even_iff_odd.mpr ho he
    have hcard : ((Finset.Icc a b).filter Odd).card
        + ((Finset.Icc a b).filter Even).card = b + 1 - a := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hsplit, htotal] at h
      omega
    have hinj : ((Finset.Icc a b).filter Even).card
        ≤ ((Finset.Icc a b).filter Odd).card + 1 := by
      have hmap : ((Finset.Icc a b).filter Even).image (· + 1)
          ⊆ insert (b + 1) ((Finset.Icc a b).filter Odd) := by
        intro M hM
        rw [Finset.mem_image] at hM
        obtain ⟨N, hN, rfl⟩ := hM
        rw [Finset.mem_filter, Finset.mem_Icc] at hN
        by_cases hNb : N = b
        · simp [hNb]
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hN.2.add_one⟩
      have h1 := Finset.card_le_card hmap
      have h2 : (((Finset.Icc a b).filter Even).image (· + 1)).card
          = ((Finset.Icc a b).filter Even).card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      have h3 := Finset.card_insert_le (b + 1) ((Finset.Icc a b).filter Odd)
      omega
    have hcast : ((b : ℝ) + 1 - a)
        ≤ 2 * ((Finset.Icc a b).filter Odd).card + 1 := by
      have h : b + 1 - a ≤ 2 * ((Finset.Icc a b).filter Odd).card + 1 := by
        omega
      have h' : ((b + 1 - a : ℕ) : ℝ)
          ≤ ((2 * ((Finset.Icc a b).filter Odd).card + 1 : ℕ) : ℝ) := by
        exact_mod_cast h
      have hcast2 : ((b + 1 - a : ℕ) : ℝ) = b + 1 - a := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast2] at h'
      push_cast at h'
      linarith
    linarith
  · push Not at hab
    have : (Finset.Icc a b) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]
    simp
    have : (b : ℝ) ≤ a := by exact_mod_cast (le_of_lt hab)
    linarith

/-- `K * log x ≤ x^β` eventually. -/
lemma eventually_const_mul_log_le_rpow (K β : ℝ) (hβ : 0 < β) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → K * Real.log x ≤ x ^ β := by
  have htend : Filter.Tendsto (fun x : ℝ => x ^ (β / 2))
      Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually_ge_atTop (|K| * (2 / β)))
  refine ⟨max X₀ 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hK : |K| * (2 / β) ≤ x ^ (β / 2) := hX₀ x (le_trans (le_max_left _ _) hx)
  have hlog : Real.log x ≤ (2 / β) * x ^ (β / 2) := by
    have h1 : Real.log (x ^ (β / 2)) ≤ x ^ (β / 2) := by
      have h := Real.log_le_sub_one_of_pos (x := x ^ (β / 2)) (Real.rpow_pos_of_pos hx0 _)
      linarith
    rw [Real.log_rpow hx0] at h1
    have hβ' : (0 : ℝ) < β / 2 := by linarith
    have h2 : Real.log x = (2 / β) * ((β / 2) * Real.log x) := by
      field_simp
    rw [h2]
    apply mul_le_mul_of_nonneg_left h1 (by positivity)
  calc K * Real.log x ≤ |K| * Real.log x :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (Real.log_nonneg hx1)
    _ ≤ |K| * ((2 / β) * x ^ (β / 2)) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg K)
    _ = (|K| * (2 / β)) * x ^ (β / 2) := by ring
    _ ≤ x ^ (β / 2) * x ^ (β / 2) :=
        mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hx0.le _)
    _ = x ^ β := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring

/-- `K ≤ x^β` eventually. -/
lemma eventually_const_le_rpow (K β : ℝ) (hβ : 0 < β) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → K ≤ x ^ β := by
  have htend : Filter.Tendsto (fun x : ℝ => x ^ β)
      Filter.atTop Filter.atTop := tendsto_rpow_atTop hβ
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually_ge_atTop K)
  exact ⟨X₀, hX₀⟩

/-- Valuation tuple is determined by `N mod 2^(3n)` when `|a| < 3n`. -/
lemma syrValList_mod {N n : ℕ} (hN : Odd N)
    (hsum : (syrValList N n).sum < 3 * n) :
    syrValList (N % 2 ^ (3 * n)) n = syrValList N n := by
  set a := syrValList N n with ha
  have hlen : a.length = n := syrValList_length N n
  have hpos : ∀ x ∈ a, 1 ≤ x := syrValList_pos hN n
  have hcong := (syrValList_eq_cong a hlen hpos N).mp ⟨hN, rfl⟩
  have hdvd : (2 : ℕ) ^ (a.sum + 1) ∣ 2 ^ (3 * n) :=
    pow_dvd_pow 2 (by omega)
  have hmod : N % 2 ^ (3 * n) ≡ N [MOD 2 ^ (a.sum + 1)] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hdvd]
  have hodd : Odd (N % 2 ^ (3 * n)) := by
    have h1 : N % 2 ^ (3 * n) % 2 = N % 2 := by
      have h := Nat.mod_mod_of_dvd N (pow_dvd_pow 2 (by omega : 1 ≤ 3 * n))
      simpa using h
    have h2 : N % 2 = 1 := Nat.odd_iff.mp hN
    exact Nat.odd_iff.mpr (by rw [h1, h2])
  have hcong' : 3 ^ n * (N % 2 ^ (3 * n)) + offsetNum a
      ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] :=
    ((hmod.mul_left (3 ^ n)).add_right (offsetNum a)).trans hcong
  exact ((syrValList_eq_cong a hlen hpos _).mpr hcong').2

/-- Bad residues are exponentially rare: exact count + Chernoff. -/
lemma badResidues_div_le :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ n : ℕ, 1 ≤ n →
      (((Finset.range (2 ^ (3 * n))).filter
        (fun r => Odd r ∧ 10 * (syrValList r n).sum ≤ 19 * n)).card : ℝ)
        / (2 : ℝ) ^ (3 * n) ≤ K * Real.exp (-κ * n) := by
  obtain ⟨C, c, hC, hc, hcher⟩ := geomChernoffTail
  refine ⟨C / 2, min (c ^ 2 / 100) (c / 10), by linarith,
    lt_min (by positivity) (by linarith), fun n hn => ?_⟩
  set B := (Finset.range (2 ^ (3 * n))).filter
    (fun r => Odd r ∧ 10 * (syrValList r n).sum ≤ 19 * n) with hB
  set A := B.image (fun r => syrValList r n) with hA
  have hAprop : ∀ a ∈ A, a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
      ∧ 10 * a.sum ≤ 19 * n := by
    intro a ha
    rw [hA, Finset.mem_image] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    rw [hB, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨syrValList_length r n, syrValList_pos hr.2.1 n, hr.2.2⟩
  have hcard : B.card = ∑ a ∈ A, countValList n (3 * n) a := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun r => syrValList r n) (s := B) (t := A)
      (fun r hr => Finset.mem_image_of_mem _ hr)]
    apply Finset.sum_congr rfl
    intro a ha
    have hbad := (hAprop a ha).2.2
    unfold countValList
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, hB]
    constructor
    · rintro ⟨⟨hr1, hr2, -⟩, hr3⟩
      exact ⟨hr1, hr2, hr3⟩
    · rintro ⟨hr1, hr2, hr3⟩
      refine ⟨⟨hr1, hr2, ?_⟩, hr3⟩
      rw [hr3]
      exact hbad
  have hterm : ∀ a ∈ A, (countValList n (3 * n) a : ℝ) / (2 : ℝ) ^ (3 * n)
      = (1 / 2) * (1 / 2 : ℝ) ^ a.sum := by
    intro a ha
    obtain ⟨hlen, hpos, hbad⟩ := hAprop a ha
    have hsum : a.sum < 3 * n := by omega
    rw [count_syrValList (by omega) a hlen hpos hsum]
    have h1 : (3 * n - 1 - a.sum) + (a.sum + 1) = 3 * n := by omega
    have h2 : ((2 ^ (3 * n - 1 - a.sum) : ℕ) : ℝ)
        = (2 : ℝ) ^ (3 * n) / (2 : ℝ) ^ (a.sum + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity),
        ← pow_add, h1]
    rw [h2, div_pow, one_pow, pow_succ]
    field_simp
  have hdiv : (B.card : ℝ) / (2 : ℝ) ^ (3 * n)
      = (1 / 2) * ∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum := by
    rw [hcard, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hcher' := hcher n hn (n / 10 : ℝ) (by positivity)
  have hsumm : Summable (fun a : List ℕ =>
      if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ |(a.sum : ℝ) - 2 * n| ≥ (n : ℝ) / 10
      then (1 / 2 : ℝ) ^ a.sum else 0) := by
    apply Summable.of_nonneg_of_le
      (f := fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
        then (1 / 2 : ℝ) ^ a.sum else 0)
    · intro a
      split_ifs <;> positivity
    · intro a
      by_cases h : a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
          ∧ |(a.sum : ℝ) - 2 * n| ≥ (n : ℝ) / 10
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
      · rw [ite_eq_right h]
        split_ifs <;> positivity
    · have hmgf := (geom_mgf 0 (by simp) n).1
      simp only [Real.exp_zero, zero_mul, Real.exp_zero, mul_one] at hmgf
      exact hmgf
  have hsum_le : ∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum
      ≤ ∑' a : List ℕ,
        if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ |(a.sum : ℝ) - 2 * n| ≥ (n : ℝ) / 10
        then (1 / 2 : ℝ) ^ a.sum else 0 := by
    have h := hsumm.sum_le_tsum A (fun a _ => by
      split_ifs <;> positivity)
    refine le_trans ?_ h
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨hlen, hpos, hbad⟩ := hAprop a ha
    have hge : |(a.sum : ℝ) - 2 * n| ≥ (n : ℝ) / 10 := by
      have h1 : (a.sum : ℝ) ≤ 19 * n / 10 := by
        have h2 : (10 : ℝ) * a.sum ≤ 19 * n := by exact_mod_cast hbad
        linarith
      have hn0 : (0 : ℝ) ≤ n := by positivity
      rw [ge_iff_le, le_abs]
      right
      linarith
    rw [ite_eq_left ⟨hlen, hpos, hge⟩]
  have henv : chernoffEnv (n : ℝ) (c * ((n : ℝ) / 10))
      ≤ Real.exp (-(min (c ^ 2 / 100) (c / 10)) * n) := by
    unfold chernoffEnv
    apply Real.exp_le_exp.mpr
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (c * ((n : ℝ) / 10)) ^ 2 / n = (c ^ 2 / 100) * n := by
      field_simp
      ring
    have h2 : |c * ((n : ℝ) / 10)| = (c / 10) * n := by
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [h1, h2]
    have h3 : min ((c ^ 2 / 100) * n) ((c / 10) * n)
        = (min (c ^ 2 / 100) (c / 10)) * n := by
      rw [← min_mul_of_nonneg _ _ hn0.le]
    rw [h3, neg_mul]
  calc (B.card : ℝ) / (2 : ℝ) ^ (3 * n)
      = (1 / 2) * ∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum := hdiv
    _ ≤ (1 / 2) * (C * chernoffEnv (n : ℝ) (c * ((n : ℝ) / 10))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_trans hsum_le hcher'
    _ ≤ (C / 2) * Real.exp (-(min (c ^ 2 / 100) (c / 10)) * n) := by
        have h := mul_le_mul_of_nonneg_left henv (le_of_lt hC)
        linarith [h]

/-- Harmonic mass of the bad event in `[y, y^α]`, via quotient fibers
mod `2^(3n)` and the harmonic bound. Requires `2 * 2^(3n) ≤ y`. -/
lemma badMass_le {y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hy : 1 ≤ y)
    (hm : 2 * (2 : ℝ) ^ (3 * n) ≤ y) :
    ∑ N ∈ (logInterval y).filter (fun N => 10 * (syrValList N n).sum ≤ 19 * n),
        (1 : ℝ) / N
      ≤ ((((Finset.range (2 ^ (3 * n))).filter
          (fun r => Odd r ∧ 10 * (syrValList r n).sum ≤ 19 * n)).card : ℝ)
          / (2 : ℝ) ^ (3 * n))
        * (2 + Real.log 2 + (alpha - 1) * Real.log y) := by
  set m : ℕ := 2 ^ (3 * n) with hmdef
  set B := (Finset.range m).filter
    (fun r => Odd r ∧ 10 * (syrValList r n).sum ≤ 19 * n) with hB
  set E := (logInterval y).filter
    (fun N => 10 * (syrValList N n).sum ≤ 19 * n) with hE
  have hmpos : 0 < m := by positivity
  have hmR : (m : ℝ) = (2 : ℝ) ^ (3 * n) := by
    rw [hmdef]; push_cast; ring
  have hEprop : ∀ N ∈ E, Odd N ∧ y ≤ N ∧ (N : ℝ) ≤ y ^ alpha
      ∧ 10 * (syrValList N n).sum ≤ 19 * n := by
    intro N hN
    rw [hE, Finset.mem_filter] at hN
    obtain ⟨hNint, hNbad⟩ := hN
    rw [logInterval, Finset.mem_filter, Finset.mem_Icc] at hNint
    refine ⟨hNint.2, ?_, ?_, hNbad⟩
    · exact le_trans (Nat.le_ceil y) (by exact_mod_cast hNint.1.1)
    · exact le_trans (by exact_mod_cast hNint.1.2) (Nat.floor_le (by positivity))
  set A0 : ℕ := ⌊y / m⌋₊ with hA0
  set B0 : ℕ := ⌊y ^ alpha / m⌋₊ with hB0
  have hmle : (2 : ℝ) * m ≤ y := by rw [hmR]; exact hm
  have hA0ge : 1 ≤ A0 := by
    rw [hA0]
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by exact_mod_cast hmpos : (0:ℝ) < m)]
    linarith [hmle, hy]
  have hA0lb : y / (2 * m) ≤ A0 := by
    have h1 : y / m - 1 ≤ A0 := by
      have h := Nat.floor_le (show (0:ℝ) ≤ y / m by positivity)
      have h2 : (A0 : ℝ) ≤ y / m := h
      have h3 : y / m < A0 + 1 := Nat.lt_floor_add_one _
      linarith
    have h4 : y / (2 * m) ≤ y / m - 1 := by
      have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
      have heq : y / (2 * m) = (y / m) / 2 := by field_simp
      have hym : (2:ℝ) ≤ y / m := by
        rw [le_div_iff₀ hm0]
        linarith [hmle]
      rw [heq]
      linarith
    linarith
  have hmaps : ∀ N ∈ E, N / m ∈ Finset.Icc A0 B0 := by
    intro N hN
    obtain ⟨-, hNy, hNya, -⟩ := hEprop N hN
    rw [Finset.mem_Icc]
    constructor
    · rw [hA0]
      have h1 : ⌊y / m⌋₊ ≤ ⌊(N : ℝ) / m⌋₊ :=
        Nat.floor_mono (by gcongr)
      have h2 : ⌊(N : ℝ) / m⌋₊ = N / m := Nat.floor_div_eq_div N m
      omega
    · rw [hB0]
      have h1 : ⌊(N : ℝ) / m⌋₊ ≤ ⌊y ^ alpha / m⌋₊ :=
        Nat.floor_mono (by gcongr)
      have h2 : ⌊(N : ℝ) / m⌋₊ = N / m := Nat.floor_div_eq_div N m
      omega
  have hfiber : ∀ k ∈ Finset.Icc A0 B0,
      ∑ N ∈ E.filter (fun N => N / m = k), (1 : ℝ) / N
        ≤ (B.card : ℝ) / (k * m) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : 1 ≤ k := le_trans hA0ge hk.1
    have hcard : (E.filter (fun N => N / m = k)).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun N => N % m)
      · intro N hN
        rw [Finset.mem_coe, Finset.mem_filter] at hN
        obtain ⟨hNodd, -, -, hNbad⟩ := hEprop N hN.1
        rw [Finset.mem_coe, hB, Finset.mem_filter, Finset.mem_range]
        have hsum : (syrValList N n).sum < 3 * n := by omega
        have hdet : syrValList (N % m) n = syrValList N n := by
          rw [hmdef]
          exact syrValList_mod hNodd hsum
        refine ⟨Nat.mod_lt N hmpos, ?_, ?_⟩
        · have h1 : N % m % 2 = N % 2 := by
            have h := Nat.mod_mod_of_dvd N
              (show (2:ℕ) ∣ m by rw [hmdef]; exact dvd_pow_self 2 (by omega))
            simpa using h
          exact Nat.odd_iff.mpr (by rw [h1]; exact Nat.odd_iff.mp hNodd)
        · rw [hdet]; exact hNbad
      · intro N₁ hN₁ N₂ hN₂ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
        have e1 := Nat.div_add_mod N₁ m
        have e2 := Nat.div_add_mod N₂ m
        rw [hN₁.2] at e1
        rw [hN₂.2] at e2
        simp only [] at hEq
        omega
    calc ∑ N ∈ E.filter (fun N => N / m = k), (1 : ℝ) / N
        ≤ ∑ _N ∈ E.filter (fun N => N / m = k), (1 : ℝ) / (k * m) := by
          apply Finset.sum_le_sum
          intro N hN
          rw [Finset.mem_filter] at hN
          obtain ⟨hNodd, hNy, -, -⟩ := hEprop N hN.1
          have hNpos : (0:ℝ) < N := by
            have : (0:ℝ) < y := by linarith
            linarith
          apply one_div_le_one_div_of_le (by positivity)
          have h1 : N / m * m ≤ N := Nat.div_mul_le_self N m
          rw [hN.2] at h1
          have h2 : ((k * m : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
          push_cast at h2
          linarith [h2]
      _ = (E.filter (fun N => N / m = k)).card / (k * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
      _ ≤ (B.card : ℝ) / (k * m) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  have hsum_eq : ∑ N ∈ E, (1 : ℝ) / N
      = ∑ k ∈ Finset.Icc A0 B0,
          ∑ N ∈ E.filter (fun N => N / m = k), (1 : ℝ) / N :=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun N => (1 : ℝ) / N)).symm
  have hA0B0 : A0 ≤ B0 := by
    rw [hA0, hB0]
    apply Nat.floor_mono
    have hyya : y ≤ y ^ alpha := by
      have h := Real.rpow_le_rpow_of_exponent_le hy alpha_gt_one.le
      rwa [Real.rpow_one] at h
    have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
    exact div_le_div_of_nonneg_right hyya hm0.le
  have hlogbound : Real.log (B0 / A0)
      ≤ Real.log 2 + (alpha - 1) * Real.log y := by
    have hA0pos : (0:ℝ) < A0 := by exact_mod_cast hA0ge
    have hB0le : (B0 : ℝ) ≤ y ^ alpha / m :=
      Nat.floor_le (by positivity)
    have hratio : (B0 : ℝ) / A0 ≤ 2 * y ^ (alpha - 1) := by
      rw [div_le_iff₀ hA0pos]
      have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
      have hy0 : (0:ℝ) < y := by linarith
      calc (B0 : ℝ) ≤ y ^ alpha / m := hB0le
        _ = (2 * y ^ (alpha - 1)) * (y / (2 * m)) := by
            rw [Real.rpow_sub hy0, Real.rpow_one]
            field_simp
        _ ≤ (2 * y ^ (alpha - 1)) * A0 := by
            apply mul_le_mul_of_nonneg_left hA0lb
            positivity
    calc Real.log (B0 / A0) ≤ Real.log (2 * y ^ (alpha - 1)) :=
          Real.log_le_log (by
            have hB0pos : (0:ℝ) < B0 := by
              exact_mod_cast (lt_of_lt_of_le (by omega : 0 < A0) hA0B0)
            positivity) hratio
      _ = Real.log 2 + (alpha - 1) * Real.log y := by
          rw [Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow (by linarith)]
  calc ∑ N ∈ E, (1 : ℝ) / N
      = ∑ k ∈ Finset.Icc A0 B0,
          ∑ N ∈ E.filter (fun N => N / m = k), (1 : ℝ) / N := hsum_eq
    _ ≤ ∑ k ∈ Finset.Icc A0 B0, (B.card : ℝ) / (k * m) :=
        Finset.sum_le_sum hfiber
    _ = ((B.card : ℝ) / m) * ∑ k ∈ Finset.Icc A0 B0, (1 : ℝ) / k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        field_simp
    _ ≤ ((B.card : ℝ) / m) * (1 / A0 + Real.log (B0 / A0)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact harmonic_Icc_le hA0ge hA0B0
    _ ≤ ((B.card : ℝ) / (2 : ℝ) ^ (3 * n))
          * (2 + Real.log 2 + (alpha - 1) * Real.log y) := by
        rw [← hmR]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (1 : ℝ) / A0 ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hA0ge : (0:ℝ) < A0)]
          exact_mod_cast hA0ge
        linarith [hlogbound, h1]

/-- Normaliser lower bound: `Σ_{odd N ∈ [y, y^α]} 1/N ≥ 1/8` for large `y`. -/
lemma logInterval_harmonic_ge :
    ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y →
      (1 : ℝ) / 8 ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N := by
  obtain ⟨Y₁, hY₁⟩ := eventually_const_le_rpow 3 (alpha - 1)
    (by unfold alpha; norm_num)
  refine ⟨max Y₁ 8, fun y hy => ?_⟩
  have hy8 : (8 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hpow : (3 : ℝ) ≤ y ^ (alpha - 1) := hY₁ y (le_trans (le_max_left _ _) hy)
  have hya : 3 * y ≤ y ^ alpha := by
    have h : y ^ alpha = y * y ^ (alpha - 1) := by
      conv_lhs => rw [show alpha = 1 + (alpha - 1) by ring]
      rw [Real.rpow_add hy0, Real.rpow_one]
    rw [h]
    nlinarith [hpow, hy0]
  have hcard : (y ^ alpha - y - 2) / 2 ≤ (logInterval y).card := by
    have h := card_odd_Icc ⌈y⌉₊ ⌊y ^ alpha⌋₊
    have hfloor : y ^ alpha - 1 ≤ ⌊y ^ alpha⌋₊ := by
      have h1 := Nat.lt_floor_add_one (y ^ alpha)
      linarith
    have hceil : (⌈y⌉₊ : ℝ) ≤ y + 1 := by
      have h1 := Nat.ceil_lt_add_one hy0.le
      linarith
    unfold logInterval
    linarith [h, hfloor, hceil]
  have hterm : ∀ N ∈ logInterval y, (1 : ℝ) / y ^ alpha ≤ 1 / N := by
    intro N hN
    rw [logInterval, Finset.mem_filter, Finset.mem_Icc] at hN
    have hNle : (N : ℝ) ≤ y ^ alpha :=
      le_trans (by exact_mod_cast hN.1.2) (Nat.floor_le (by positivity))
    have hNpos : (0 : ℝ) < N := by
      have : 0 < N := by
        rcases hN.2 with ⟨k, hk⟩
        omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le hNpos hNle
  calc (1 : ℝ) / 8 ≤ ((y ^ alpha - y - 2) / 2) / y ^ alpha := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hya, hy8, Real.rpow_pos_of_pos hy0 alpha]
    _ ≤ (logInterval y).card / y ^ alpha := by
        apply div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ _N ∈ logInterval y, (1 : ℝ) / y ^ alpha := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N :=
        Finset.sum_le_sum hterm

/-- Descent formula bound in `ℝ`: `Syr^n(N) ≤ 3^n N / 2^{|a|} + (3/2)^n`. -/
lemma syr_iterate_le {N n : ℕ} (hN : Odd N) :
    (Syr^[n] N : ℝ) ≤ (3 : ℝ) ^ n * N / (2 : ℝ) ^ (syrValList N n).sum
      + (3 / 2 : ℝ) ^ n := by
  have hform := syr_iterate_formula hN n
  have hoff := syrOffset_le (syrValList N n) (syrValList_pos hN n)
  rw [syrValList_length] at hoff
  have hle : (Syr^[n] N : ℚ) ≤ (3 : ℚ) ^ n * N / (2 : ℚ) ^ (syrValList N n).sum
      + (3 / 2 : ℚ) ^ n := by
    rw [hform]
    linarith [hoff]
  have hcast : ((Syr^[n] N : ℚ) : ℝ)
      ≤ (((3 : ℚ) ^ n * N / (2 : ℚ) ^ (syrValList N n).sum
        + (3 / 2 : ℚ) ^ n : ℚ) : ℝ) := by exact_mod_cast hle
  push_cast at hcast
  convert hcast using 2

lemma pow_eq_exp {a : ℝ} (ha : 0 < a) (k : ℕ) :
    a ^ k = Real.exp (k * Real.log a) := by
  rw [Real.exp_nat_mul, Real.exp_log ha]

lemma pow_le_rpow_of_log_le {a x t : ℝ} {n : ℕ} (ha : 0 < a) (hx : 0 < x)
    (h : n * Real.log a ≤ t * Real.log x) : a ^ n ≤ x ^ t := by
  rw [pow_eq_exp ha, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have hcomm : t * Real.log x = Real.log x * t := mul_comm _ _
  linarith [h, hcomm.le, hcomm.ge]

set_option maxHeartbeats 1600000 in
/-- (1.19): first passage below `x` fails with probability `≪ x^{-c}`. -/
theorem prop_1_19 : ∃ C c X₀ : ℝ, 0 < c ∧ 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      logEventProb y (fun N => firstPassTime x N = ⊤) ≤ C * x ^ (-c) := by
  obtain ⟨K, κ, hK, hκ, hbad⟩ := badResidues_div_le
  obtain ⟨Y₀, hY₀⟩ := logInterval_harmonic_ge
  set β : ℝ := κ / (10 * Real.log 2) with hβdef
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β := by positivity
  obtain ⟨Xa, ha⟩ := eventually_const_le_rpow 2 (7 / 10) (by norm_num)
  obtain ⟨Xb, hb⟩ := eventually_const_le_rpow 8 (19 / 1000) (by norm_num)
  obtain ⟨Xc, hc⟩ := eventually_const_le_rpow 2 (15 / 16) (by norm_num)
  obtain ⟨Xd, hd⟩ := eventually_const_mul_log_le_rpow
    (40 * K * Real.exp κ) (β / 2) (by linarith)
  refine ⟨1, β / 2, max (max (max Xa Xb) (max Xc Xd)) (max Y₀ 1024),
    by linarith, by
      have : (1024:ℝ) ≤ max (max (max Xa Xb) (max Xc Xd)) (max Y₀ 1024) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith, fun x hx y hy => ?_⟩
  have hx1024 : (1024:ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : (0:ℝ) < x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hlogx : 10 * Real.log 2 ≤ Real.log x := by
    have h : Real.log (1024:ℝ) ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx1024
    have h2 : Real.log (1024:ℝ) = 10 * Real.log 2 := by
      rw [show (1024:ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlogx1 : (1:ℝ) ≤ Real.log x := by
    have h := Real.log_two_gt_d9
    linarith
  set n : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊ with hndef
  have hn1 : 1 ≤ n := by
    rw [hndef]
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith [hlogx]
  have hn_le : (n:ℝ) ≤ Real.log x / (10 * Real.log 2) :=
    Nat.floor_le (by positivity)
  have hn_gt : Real.log x / (10 * Real.log 2) - 1 < n := by
    have h := Nat.lt_floor_add_one (Real.log x / (10 * Real.log 2))
    rw [← hndef] at h
    linarith
  -- y bounds
  have halpha : alpha = 1001 / 1000 := rfl
  have hy_ge : x ≤ y := by
    rcases hy with rfl | rfl
    · have h := Real.rpow_le_rpow_of_exponent_le hx1 alpha_gt_one.le
      rwa [Real.rpow_one] at h
    · have h : (1:ℝ) ≤ alpha ^ 2 := by
        rw [halpha]; norm_num
      have h2 := Real.rpow_le_rpow_of_exponent_le hx1 h
      rwa [Real.rpow_one] at h2
  have hy_le : y ≤ x ^ (alpha ^ 2) := by
    rcases hy with rfl | rfl
    · apply Real.rpow_le_rpow_of_exponent_le hx1
      rw [halpha]; norm_num
    · exact le_rfl
  have hlogy : Real.log y ≤ 2 * Real.log x := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
      have : alpha ≤ 2 := by rw [halpha]; norm_num
      nlinarith [hlogx1, this]
    · rw [Real.log_rpow hx0]
      have : alpha ^ 2 ≤ 2 := by rw [halpha]; norm_num
      nlinarith [hlogx1, this]
  have hy1 : (1:ℝ) ≤ y := le_trans hx1 hy_ge
  have hyY₀ : Y₀ ≤ y :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hy_ge
  -- power bounds in n
  have h2n : (2:ℝ) ^ n ≤ x ^ (1 / 10 : ℝ) := by
    apply pow_le_rpow_of_log_le (by norm_num) hx0
    have hn_le' := hn_le
    rw [le_div_iff₀ (by positivity)] at hn_le'
    linarith [hn_le']
  have h3n : (3:ℝ) ^ n ≤ x ^ (1 / 6 : ℝ) := by
    apply pow_le_rpow_of_log_le (by norm_num) hx0
    have hlog3 : 6 * Real.log 3 ≤ 10 * Real.log 2 := by
      have h : Real.log (729:ℝ) ≤ Real.log (1024:ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [show (729:ℝ) = 3 ^ 6 by norm_num, show (1024:ℝ) = 2 ^ 10 by norm_num,
        Real.log_pow, Real.log_pow] at h
      push_cast at h
      linarith
    have hn_le' := hn_le
    rw [le_div_iff₀ (by positivity)] at hn_le'
    nlinarith [hn_le', hlog3, hlogx]
  have h32n : (3 / 2 : ℝ) ^ n ≤ x ^ (1 / 16 : ℝ) := by
    apply pow_le_rpow_of_log_le (by norm_num) hx0
    have hlog32 : 16 * Real.log (3 / 2) ≤ 10 * Real.log 2 := by
      have h : Real.log ((3:ℝ) ^ 16) ≤ Real.log ((2:ℝ) ^ 26) := by
        apply Real.log_le_log (by positivity)
        norm_num
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    have hn_le' := hn_le
    rw [le_div_iff₀ (by positivity)] at hn_le'
    nlinarith [hn_le', hlog32, hlogx]
  have hm_le_y : 2 * (2:ℝ) ^ (3 * n) ≤ y := by
    have h1 : (2:ℝ) ^ (3 * n) ≤ x ^ (3 / 10 : ℝ) := by
      have h2 : ((2:ℝ) ^ n) ^ 3 ≤ (x ^ (1 / 10 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h2n 3
      have h3 : (x ^ (1 / 10 : ℝ)) ^ 3 = x ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        norm_num
      have h4 : ((2:ℝ) ^ n) ^ 3 = (2:ℝ) ^ (3 * n) := by
        rw [← pow_mul]
        congr 1
        ring
      linarith [h2, h3.le, h4.le]
    have hXa : (2:ℝ) ≤ x ^ (7 / 10 : ℝ) :=
      ha x (le_trans (le_trans (le_max_left Xa Xb) (le_trans (le_max_left _ _) (le_max_left _ _))) hx)
    calc 2 * (2:ℝ) ^ (3 * n) ≤ x ^ (7 / 10 : ℝ) * x ^ (3 / 10 : ℝ) := by
          apply mul_le_mul hXa h1 (by positivity) (by positivity)
      _ = x := by
          rw [← Real.rpow_add hx0]
          norm_num
      _ ≤ y := hy_ge

  -- descent for good N
  have hdescent : ∀ N : ℕ, N ∈ logInterval y →
      19 * n < 10 * (syrValList N n).sum → (Syr^[n] N : ℝ) ≤ x := by
    intro N hN hgood
    rw [logInterval, Finset.mem_filter, Finset.mem_Icc] at hN
    have hNodd : Odd N := hN.2
    have hNle : (N : ℝ) ≤ x ^ (251 / 250 : ℝ) := by
      have h1 : (N : ℝ) ≤ y ^ alpha :=
        le_trans (by exact_mod_cast hN.1.2) (Nat.floor_le (by positivity))
      have h2 : y ^ alpha ≤ x ^ (251 / 250 : ℝ) := by
        calc y ^ alpha ≤ (x ^ (alpha ^ 2)) ^ alpha :=
              Real.rpow_le_rpow (by linarith [hy1]) hy_le (by
                unfold alpha; norm_num)
          _ = x ^ (alpha ^ 2 * alpha) := by
              rw [← Real.rpow_mul hx0.le]
          _ ≤ x ^ (251 / 250 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le hx1
              rw [halpha]; norm_num
      linarith
    have h2sum : x ^ (19 / 100 : ℝ) / 4 ≤ (2 : ℝ) ^ (syrValList N n).sum := by
      have hsum_gt : (19 : ℝ) * n / 10 < (syrValList N n).sum := by
        have h : (19 : ℝ) * n < 10 * (syrValList N n).sum := by
          exact_mod_cast hgood
        linarith
      have h1 : Real.exp ((19 : ℝ) * n / 10 * Real.log 2)
          ≤ (2 : ℝ) ^ (syrValList N n).sum := by
        rw [pow_eq_exp (by norm_num : (0:ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have h2 : ((syrValList N n).sum : ℝ) * Real.log 2
            ≥ (19 : ℝ) * n / 10 * Real.log 2 :=
          mul_le_mul_of_nonneg_right hsum_gt.le hlog2.le
        linarith [h2]
      have h2 : x ^ (19 / 100 : ℝ) / 4
          ≤ Real.exp ((19 : ℝ) * n / 10 * Real.log 2) := by
        have hn_gt' : Real.log x / (10 * Real.log 2) - 1 < n := hn_gt
        have h3 : (19 : ℝ) / 100 * Real.log x - 2 * Real.log 2
            ≤ (19 : ℝ) * n / 10 * Real.log 2 := by
          have h4 : (19 : ℝ) / 10 * (Real.log x / (10 * Real.log 2) - 1)
              < (19 : ℝ) * n / 10 := by linarith [hn_gt']
          have h5 := mul_lt_mul_of_pos_right h4 hlog2
          have h6 : (19 : ℝ) / 10 * (Real.log x / (10 * Real.log 2) - 1)
              * Real.log 2
              = (19 : ℝ) / 100 * Real.log x - (19 : ℝ) / 10 * Real.log 2 := by
            field_simp
            ring
          rw [h6] at h5
          linarith [h5, hlog2]
        calc x ^ (19 / 100 : ℝ) / 4
            = Real.exp ((19 : ℝ) / 100 * Real.log x - 2 * Real.log 2) := by
              rw [Real.rpow_def_of_pos hx0, Real.exp_sub]
              congr 1
              · congr 1; ring
              · rw [show (4:ℝ) = Real.exp (2 * Real.log 2) by
                  rw [show (2:ℝ) * Real.log 2 = Real.log (2 ^ 2) by
                    rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
                  norm_num]
          _ ≤ Real.exp ((19 : ℝ) * n / 10 * Real.log 2) :=
              Real.exp_le_exp.mpr h3
      linarith [h1, h2]
    have hmain : (3 : ℝ) ^ n * N / (2 : ℝ) ^ (syrValList N n).sum ≤ x / 2 := by
      have hNpos : (0:ℝ) ≤ N := by positivity
      have h1 : (3 : ℝ) ^ n * N ≤ x ^ (1 / 6 : ℝ) * x ^ (251 / 250 : ℝ) :=
        mul_le_mul h3n hNle hNpos (by positivity)
      have h2 : (3 : ℝ) ^ n * N / (2 : ℝ) ^ (syrValList N n).sum
          ≤ (x ^ (1 / 6 : ℝ) * x ^ (251 / 250 : ℝ)) / (x ^ (19 / 100 : ℝ) / 4) := by
        refine le_trans (div_le_div_of_nonneg_right h1 (by positivity)) ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2sum
      have h3 : (x ^ (1 / 6 : ℝ) * x ^ (251 / 250 : ℝ))
            / (x ^ (19 / 100 : ℝ) / 4)
          = 4 * x ^ (1471 / 1500 : ℝ) := by
        have hexp : (1 / 6 : ℝ) + 251 / 250 - 19 / 100 = 1471 / 1500 := by
          norm_num
        rw [← Real.rpow_add hx0, ← hexp, Real.rpow_sub hx0]
        field_simp
      have h4 : (4 : ℝ) * x ^ (1471 / 1500 : ℝ) ≤ x / 2 := by
        have hXb : (8 : ℝ) ≤ x ^ (19 / 1000 : ℝ) :=
          hb x (le_trans (le_trans (le_max_right Xa Xb)
            (le_trans (le_max_left _ _) (le_max_left _ _))) hx)
        have h5 : x ^ (1471 / 1500 : ℝ) ≤ x ^ (981 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h6 : x = x ^ (981 / 1000 : ℝ) * x ^ (19 / 1000 : ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
        nlinarith [hXb, h5, Real.rpow_pos_of_pos hx0 (981 / 1000 : ℝ),
          Real.rpow_pos_of_pos hx0 (1471 / 1500 : ℝ), h6.le, h6.ge]
      linarith [h2, h3.le, h4]
    have hF : (3 / 2 : ℝ) ^ n ≤ x / 2 := by
      have hXc : (2 : ℝ) ≤ x ^ (15 / 16 : ℝ) :=
        hc x (le_trans (le_trans (le_max_left Xc Xd)
          (le_trans (le_max_right _ _) (le_max_left _ _))) hx)
      have h6 : x = x ^ (1 / 16 : ℝ) * x ^ (15 / 16 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
      nlinarith [h32n, hXc, Real.rpow_pos_of_pos hx0 (1 / 16 : ℝ),
        h6.le, h6.ge]
    have h := syr_iterate_le hNodd (n := n)
    linarith [h, hmain, hF]
  -- event probability bound
  set S : ℝ := ∑ N ∈ logInterval y, (1 : ℝ) / N with hSdef
  have hS : (1 : ℝ) / 8 ≤ S := hY₀ y hyY₀
  have hSpos : (0 : ℝ) < S := by linarith
  have hevent : logEventProb y (fun N => firstPassTime x N = ⊤)
      ≤ 8 * ∑ N ∈ (logInterval y).filter
          (fun N => 10 * (syrValList N n).sum ≤ 19 * n), (1 : ℝ) / N := by
    have h1 : logEventProb y (fun N => firstPassTime x N = ⊤)
        ≤ ∑ N ∈ (logInterval y).filter
            (fun N => 10 * (syrValList N n).sum ≤ 19 * n),
            ((1 : ℝ) / N) / S := by
      rw [logEventProb, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro N hN
      by_cases hP : firstPassTime x N = ⊤
      · rw [ite_eq_left hP]
        have hbad : 10 * (syrValList N n).sum ≤ 19 * n := by
          by_contra hcon
          push Not at hcon
          have hle := hdescent N hN hcon
          unfold firstPassTime at hP
          rw [dite_eq_left ⟨n, hle⟩] at hP
          exact ENat.natCast_ne_top _ hP
        rw [ite_eq_left hbad, logProb, ite_eq_left hN, hSdef]
        simp only [one_div]
        exact le_rfl
      · rw [ite_eq_right hP]
        split_ifs
        · exact div_nonneg (one_div_nonneg.mpr (by positivity)) hSpos.le
        · exact le_rfl
    have h2 : ∑ N ∈ (logInterval y).filter
          (fun N => 10 * (syrValList N n).sum ≤ 19 * n), ((1 : ℝ) / N) / S
        = (∑ N ∈ (logInterval y).filter
            (fun N => 10 * (syrValList N n).sum ≤ 19 * n), (1 : ℝ) / N) / S :=
      (Finset.sum_div ..).symm
    have h3 : (∑ N ∈ (logInterval y).filter
          (fun N => 10 * (syrValList N n).sum ≤ 19 * n), (1 : ℝ) / N) / S
        ≤ 8 * ∑ N ∈ (logInterval y).filter
            (fun N => 10 * (syrValList N n).sum ≤ 19 * n), (1 : ℝ) / N := by
      have hnn : (0:ℝ) ≤ ∑ N ∈ (logInterval y).filter
          (fun N => 10 * (syrValList N n).sum ≤ 19 * n), (1 : ℝ) / N :=
        Finset.sum_nonneg (fun N _ => one_div_nonneg.mpr (by positivity))
      have hle := div_le_div_of_nonneg_left hnn (by norm_num : (0:ℝ) < 1 / 8) hS
      convert hle using 1
      ring
    linarith [h1, h2.le, h3]
  -- combine
  have hmass := badMass_le hn1 hy1 hm_le_y
  have hcard := hbad n hn1
  have hexp : Real.exp (-κ * n) ≤ Real.exp κ * x ^ (-β) := by
    have h1 : -κ * (n : ℝ) ≤ κ - β * Real.log x := by
      have h2 : κ * (Real.log x / (10 * Real.log 2) - 1) < κ * n :=
        mul_lt_mul_of_pos_left hn_gt hκ
      have h3 : κ * (Real.log x / (10 * Real.log 2) - 1)
          = β * Real.log x - κ := by
        rw [hβdef]
        field_simp
      linarith [h2, h3.le, h3.ge]
    calc Real.exp (-κ * n) ≤ Real.exp (κ - β * Real.log x) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp κ * x ^ (-β) := by
          rw [Real.exp_sub, Real.rpow_def_of_pos hx0, div_eq_mul_inv,
            ← Real.exp_neg]
          congr 1
          congr 1
          ring
  have hbracket : 2 + Real.log 2 + (alpha - 1) * Real.log y
      ≤ 5 * Real.log x := by
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_two_lt_d9
      linarith
    have halpha1 : alpha - 1 ≤ 1 := by rw [halpha]; norm_num
    have hlogy0 : (0:ℝ) ≤ Real.log y := Real.log_nonneg hy1
    nlinarith [hlogy, hlogx1, hlog2le, halpha1, hlogy0]
  have hXd : 40 * K * Real.exp κ * Real.log x ≤ x ^ (β / 2) :=
    hd x (le_trans (le_trans (le_max_right Xc Xd)
      (le_trans (le_max_right _ _) (le_max_left _ _))) hx)
  calc logEventProb y (fun N => firstPassTime x N = ⊤)
      ≤ 8 * ∑ N ∈ (logInterval y).filter
          (fun N => 10 * (syrValList N n).sum ≤ 19 * n), (1 : ℝ) / N := hevent
    _ ≤ 8 * ((K * Real.exp (-κ * n))
          * (2 + Real.log 2 + (alpha - 1) * Real.log y)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine le_trans hmass ?_
        apply mul_le_mul_of_nonneg_right hcard
        have hlogy0 : (0:ℝ) ≤ Real.log y := Real.log_nonneg hy1
        have : (0:ℝ) ≤ alpha - 1 := by rw [halpha]; norm_num
        positivity
    _ ≤ 8 * ((K * (Real.exp κ * x ^ (-β))) * (5 * Real.log x)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul _ hbracket (by
          have hlogy0 : (0:ℝ) ≤ Real.log y := Real.log_nonneg hy1
          have : (0:ℝ) ≤ alpha - 1 := by rw [halpha]; norm_num
          positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hexp hK.le
    _ = (40 * K * Real.exp κ * Real.log x) * x ^ (-β) := by ring
    _ ≤ x ^ (β / 2) * x ^ (-β) :=
        mul_le_mul_of_nonneg_right hXd (by positivity)
    _ = 1 * x ^ (-(β / 2)) := by
        rw [← Real.rpow_add hx0, one_mul]
        congr 1
        ring

/-! ### Proposition 1.11 (1.20), Chunk 1: parameters and good event (scratch_120a.lean, transplanted 2026-12-07) -/


/-! Chunk 1 of (1.20): parameters, good tuple event (5.11), and the
good-event probability bound (5.12), both Geom and log-uniform forms.
Plan: `~/workspace/prop120-plan.md` Step 1, route (b). -/

/-- `n₀ = ⌊log x / (10 log 2)⌋` (5.1). -/
noncomputable def n₀ (x : ℝ) : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊

/-- `m₀ = ⌊(α-1)/100 · log x⌋` (5.2). -/
noncomputable def m₀ (x : ℝ) : ℕ := ⌊(alpha - 1) / 100 * Real.log x⌋₊

/-- Good tuple (5.11): positive length-`k`, all prefix sums within
`(log x)^(3/5)` of their mean `2j`. (`fp` prefix: `goodTuple` is the
§6 interval version in TaoMixing.) -/
def fpGoodTuple (x : ℝ) (k : ℕ) (a : List ℕ) : Prop :=
  a.length = k ∧ (∀ j ∈ a, 1 ≤ j) ∧
    ∀ j ≤ k, |((a.take j).sum : ℝ) - 2 * j| < (Real.log x) ^ (3 / 5 : ℝ)

/-- Passage-time window `I_y` (5.9), integer points. -/
noncomputable def Iy (x y : ℝ) : Finset ℕ :=
  Finset.Icc
    ⌈Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ (4 / 5 : ℝ)⌉₊
    ⌊Real.log (y ^ alpha / x) / Real.log (4 / 3)
      - (Real.log x) ^ (4 / 5 : ℝ)⌋₊

/-- The stepped-back event set `E'` (5.10), independent of `y`. -/
noncomputable def E' (x : ℝ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1
    ⌊Real.exp ((Real.log x) ^ (7 / 10 : ℝ)) * (4 / 3) ^ (m₀ x) * x⌋₊).filter
    (fun M => Odd M ∧ firstPassTime x M = m₀ x ∧ passLoc x M ∈ E ∧
      Real.exp (-(Real.log x) ^ (7 / 10 : ℝ)) * (4 / 3) ^ (m₀ x) * x ≤ M)

/-- `c_n(X)` of Lemma 5.3: `3^(n-m₀)` times the harmonic mass of
`E'` in the class `X mod 3^(n-m₀)`. -/
noncomputable def cN (x : ℝ) (E : Finset ℕ) (n : ℕ)
    (X : ZMod (3 ^ (n - m₀ x))) : ℝ :=
  3 ^ (n - m₀ x) *
    ∑ M ∈ (E' x E).filter (fun M : ℕ => ((M : ZMod (3 ^ (n - m₀ x))) = X)),
      (M : ℝ)⁻¹

/-- Residue of the offset `F_k(a)` mod `3^k`:
`(offsetNum a) · invTwo^(a.sum) = syracVal a.reverse k`. -/
noncomputable def syrOffsetResidue (a : List ℕ) (k : ℕ) : ZMod (3 ^ k) :=
  (offsetNum a : ZMod (3 ^ k)) * invTwo k ^ a.sum

lemma m₀_le_n₀ {x : ℝ} (hx : 1 ≤ x) : m₀ x ≤ n₀ x := by
  unfold m₀ n₀
  apply Nat.floor_mono
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have ha : (alpha - 1) / 100 = 1 / 100000 := by unfold alpha; norm_num
  rw [ha]
  have hcoeff : (1 : ℝ) / 100000 ≤ 1 / (10 * Real.log 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hlog2' : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith [hlog2, hlog2']
  calc (1 : ℝ) / 100000 * Real.log x
      ≤ (1 / (10 * Real.log 2)) * Real.log x :=
        mul_le_mul_of_nonneg_right hcoeff hlog
    _ = Real.log x / (10 * Real.log 2) := by ring

lemma n₀_le_log {x : ℝ} (hx : 1 ≤ x) : (n₀ x : ℝ) ≤ Real.log x := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  calc (n₀ x : ℝ) ≤ Real.log x / (10 * Real.log 2) :=
        Nat.floor_le (by positivity)
    _ ≤ Real.log x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hlog, hlog2]

lemma log_le_n₀_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 7 * (n₀ x : ℝ) + 7 := by
  have hlog2 : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h := Nat.lt_floor_add_one (Real.log x / (10 * Real.log 2))
  unfold n₀ at h ⊢
  rw [div_lt_iff₀ (by positivity)] at h
  nlinarith [h, hlog2, hlog2pos, Nat.cast_nonneg (α := ℝ) ⌊Real.log x / (10 * Real.log 2)⌋₊]

/-- `firstPassTime x N = n` iff `n` is the first index with
`Syr^[n] N ≤ x`. -/
lemma firstPassTime_eq_nat_iff {x : ℝ} {N n : ℕ} :
    firstPassTime x N = n ↔
      (Syr^[n] N : ℝ) ≤ x ∧ ∀ m < n, x < (Syr^[m] N : ℝ) := by
  unfold firstPassTime
  by_cases h : ∃ m : ℕ, (Syr^[m] N : ℝ) ≤ x
  · rw [dif_pos h]
    constructor
    · intro heq
      have hn : Nat.find h = n := by exact_mod_cast heq
      refine ⟨hn ▸ Nat.find_spec h, fun m hm => ?_⟩
      by_contra hle
      push_neg at hle
      exact absurd (Nat.find_min' h hle) (by omega)
    · rintro ⟨hn, hmin⟩
      have hle : Nat.find h ≤ n := Nat.find_min' h hn
      have hge : n ≤ Nat.find h := by
        by_contra hc
        push_neg at hc
        exact absurd (Nat.find_spec h) (not_le.mpr (hmin _ hc))
      have : Nat.find h = n := le_antisymm hle hge
      rw [this]
  · rw [dif_neg h]
    constructor
    · intro heq
      exact absurd heq (by simp)
    · rintro ⟨hn, -⟩
      exact absurd ⟨n, hn⟩ h

lemma passLoc_eq_of_firstPassTime {x : ℝ} {N n : ℕ}
    (h : firstPassTime x N = n) : passLoc x N = Syr^[n] N := by
  have hn := (firstPassTime_eq_nat_iff.mp h).1
  unfold passLoc
  rw [dif_pos ⟨n, hn⟩]
  have hfind : Nat.find (⟨n, hn⟩ : ∃ m : ℕ, (Syr^[m] N : ℝ) ≤ x) = n := by
    have := h
    unfold firstPassTime at this
    rw [dif_pos ⟨n, hn⟩] at this
    exact_mod_cast this
  rw [hfind]


/-- Geom summability with an arbitrary extra condition. -/
lemma geom_summable (m : ℕ) (Q : List ℕ → Prop) [DecidablePred Q] :
    Summable (fun a : List ℕ =>
      if a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a
      then (1 / 2 : ℝ) ^ a.sum else 0) := by
  apply Summable.of_nonneg_of_le
    (f := fun a : List ℕ => if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
      then (1 / 2 : ℝ) ^ a.sum else 0)
  · intro a; split_ifs <;> positivity
  · intro a
    by_cases h : a.length = m ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
    · rw [ite_eq_right h]; split_ifs <;> positivity
  · have h := (geom_mgf 0 (by simp) m).1
    simpa using h

/-- Total Geom mass is `1`. -/
lemma geom_total (m : ℕ) :
    (∑' a : List ℕ, (if a.length = m ∧ (∀ x ∈ a, 1 ≤ x)
      then (1 / 2 : ℝ) ^ a.sum else 0)) = 1 := by
  have h := (geom_mgf 0 (by simp) m).2
  norm_num at h ⊢
  exact h

/-- Prefix marginal: mass of length-`k` tuples whose length-`j`
prefix satisfies `P` equals mass of length-`j` tuples satisfying `P`. -/
lemma geom_prefix_mass {k j : ℕ} (hj : j ≤ k) (P : List ℕ → Prop) :
    (∑' a : List ℕ, (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ P (a.take j)
        then (1 / 2 : ℝ) ^ a.sum else 0))
      = ∑' p : List ℕ, (if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
          then (1 / 2 : ℝ) ^ p.sum else 0) := by
  have hG : Summable (fun p : List ℕ =>
      if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
      then (1 / 2 : ℝ) ^ p.sum else 0) := geom_summable j P
  have hH : Summable (fun q : List ℕ =>
      if q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
      then (1 / 2 : ℝ) ^ q.sum else 0) :=
    geom_summable (k - j) (fun _ => True) |>.congr (fun q => by
      by_cases h : q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
      · rw [ite_eq_left ⟨h.1, h.2, trivial⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1⟩), ite_eq_right h])
  have hprod : Summable (fun t : List ℕ × List ℕ =>
      (if t.1.length = j ∧ (∀ x ∈ t.1, 1 ≤ x) ∧ P t.1
        then (1 / 2 : ℝ) ^ t.1.sum else 0) *
      (if t.2.length = k - j ∧ (∀ x ∈ t.2, 1 ≤ x)
        then (1 / 2 : ℝ) ^ t.2.sum else 0)) := by
    apply summable_mul_of_summable_norm
      (f := fun p : List ℕ => if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
        then (1 / 2 : ℝ) ^ p.sum else 0)
      (g := fun q : List ℕ => if q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
        then (1 / 2 : ℝ) ^ q.sum else 0)
    · have heq : (fun p : List ℕ => ‖if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
            then (1 / 2 : ℝ) ^ p.sum else 0‖)
          = (fun p : List ℕ => if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
            then (1 / 2 : ℝ) ^ p.sum else 0) := by
        funext p; split_ifs <;> simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ) ^ p.sum)]
      rw [heq]; exact hG
    · have heq : (fun q : List ℕ => ‖if q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
            then (1 / 2 : ℝ) ^ q.sum else 0‖)
          = (fun q : List ℕ => if q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
            then (1 / 2 : ℝ) ^ q.sum else 0) := by
        funext q; split_ifs <;> simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2:ℝ) ^ q.sum)]
      rw [heq]; exact hH
  have hbij : (∑' a : List ℕ, (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ P (a.take j)
        then (1 / 2 : ℝ) ^ a.sum else 0))
      = ∑' t : List ℕ × List ℕ,
          (if t.1.length = j ∧ (∀ x ∈ t.1, 1 ≤ x) ∧ P t.1
            then (1 / 2 : ℝ) ^ t.1.sum else 0) *
          (if t.2.length = k - j ∧ (∀ x ∈ t.2, 1 ≤ x)
            then (1 / 2 : ℝ) ^ t.2.sum else 0) := by
    apply tsum_eq_tsum_of_ne_zero_bij
      (fun t : Function.support (fun t : List ℕ × List ℕ =>
        (if t.1.length = j ∧ (∀ x ∈ t.1, 1 ≤ x) ∧ P t.1
          then (1 / 2 : ℝ) ^ t.1.sum else 0) *
        (if t.2.length = k - j ∧ (∀ x ∈ t.2, 1 ≤ x)
          then (1 / 2 : ℝ) ^ t.2.sum else 0)) => t.1.1 ++ t.1.2)
    · intro ⟨⟨p₁, q₁⟩, h1⟩ ⟨⟨p₂, q₂⟩, h2⟩ h
      dsimp only at h
      have hc : ∀ p q : List ℕ,
          (if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
            then (1 / 2 : ℝ) ^ p.sum else 0) *
          (if q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
            then (1 / 2 : ℝ) ^ q.sum else 0) ≠ 0 →
          (p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p) ∧
          (q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)) := by
        intro p q ht
        rw [mul_ne_zero_iff] at ht
        constructor <;> by_contra hc
        · exact ht.1 (by rw [ite_eq_right hc])
        · exact ht.2 (by rw [ite_eq_right hc])
      obtain ⟨hp₁, hq₁⟩ := hc p₁ q₁ h1
      obtain ⟨hp₂, hq₂⟩ := hc p₂ q₂ h2
      have hp : p₁ = p₂ := by
        have e := congrArg (List.take j) h
        rwa [List.take_left' hp₁.1, List.take_left' hp₂.1] at e
      have hq : q₁ = q₂ := by
        have e := congrArg (List.drop j) h
        rwa [List.drop_left' hp₁.1, List.drop_left' hp₂.1] at e
      exact Subtype.ext (Prod.ext hp hq)
    · intro a ha
      have ha' : (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ P (a.take j)
          then (1 / 2 : ℝ) ^ a.sum else 0) ≠ 0 := ha
      have hcond : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ P (a.take j) := by
        by_contra hc
        exact ha' (by rw [ite_eq_right hc])
      refine ⟨⟨⟨a.take j, a.drop j⟩, ?_⟩, List.take_append_drop j a⟩
      show (if (a.take j).length = j ∧ (∀ x ∈ a.take j, 1 ≤ x) ∧ P (a.take j)
            then (1 / 2 : ℝ) ^ (a.take j).sum else 0) *
          (if (a.drop j).length = k - j ∧ (∀ x ∈ a.drop j, 1 ≤ x)
            then (1 / 2 : ℝ) ^ (a.drop j).sum else 0) ≠ 0
      have hp : (a.take j).length = j := by
        rw [List.length_take, hcond.1]; omega
      have hposp : ∀ x ∈ a.take j, 1 ≤ x :=
        fun x hx => hcond.2.1 x (List.take_subset _ _ hx)
      have hq : (a.drop j).length = k - j := by
        rw [List.length_drop, hcond.1]
      have hposq : ∀ x ∈ a.drop j, 1 ≤ x :=
        fun x hx => hcond.2.1 x (List.drop_subset _ _ hx)
      rw [ite_eq_left ⟨hp, hposp, hcond.2.2⟩, ite_eq_left ⟨hq, hposq⟩]
      positivity
    · intro ⟨⟨p, q⟩, hx⟩
      have hx' : (if p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p
            then (1 / 2 : ℝ) ^ p.sum else 0) *
          (if q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)
            then (1 / 2 : ℝ) ^ q.sum else 0) ≠ 0 := hx
      have hc : (p.length = j ∧ (∀ x ∈ p, 1 ≤ x) ∧ P p) ∧
          (q.length = k - j ∧ (∀ x ∈ q, 1 ≤ x)) := by
        rw [mul_ne_zero_iff] at hx'
        constructor <;> by_contra hcc
        · exact hx'.1 (by rw [ite_eq_right hcc])
        · exact hx'.2 (by rw [ite_eq_right hcc])
      obtain ⟨hp, hq⟩ := hc
      have hlen : (p ++ q).length = k := by
        rw [List.length_append, hp.1, hq.1]; omega
      have hpos : ∀ x ∈ p ++ q, 1 ≤ x := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hp.2.1 x hx
        · exact hq.2 x hx
      rw [ite_eq_left ⟨hlen, hpos, by rw [List.take_left' hp.1]; exact hp.2.2⟩,
        ite_eq_left hp, ite_eq_left hq, List.sum_append, pow_add]
  rw [hbij, ← Summable.tsum_mul_tsum hG hH hprod, geom_total (k - j), mul_one]


/-- `exp(-c (log x)^(1/5))` beats any fixed power of `log x`. -/
lemma eventually_log_pow_mul_exp_neg_le (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (Real.log x) ^ N * Real.exp (-c * (Real.log x) ^ (1 / 5 : ℝ)) ≤ 1 := by
  have hcomp : Filter.Tendsto
      (fun u : ℝ => (c * u) ^ (5 * N) * Real.exp (-(c * u)))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (5 * N)).comp
      (Filter.Tendsto.congr (fun u => mul_comm u c)
        (Filter.Tendsto.atTop_mul_const hc Filter.tendsto_id))
  have hev : ∀ᶠ u : ℝ in Filter.atTop,
      (c * u) ^ (5 * N) * Real.exp (-(c * u)) ≤ c ^ (5 * N) :=
    hcomp.eventually (Iic_mem_nhds (pow_pos hc _))
  have hu : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (1 / 5 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hu.eventually hev)
  refine ⟨max X₀ 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h := hX₀ x (le_trans (le_max_left _ _) hx)
  have hpow : ((Real.log x) ^ (1 / 5 : ℝ)) ^ (5 * N) = (Real.log x) ^ N := by
    rw [← Real.rpow_natCast _ (5 * N), ← Real.rpow_mul hlog]
    have : (1 / 5 : ℝ) * ((5 * N : ℕ) : ℝ) = N := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hcN : (0 : ℝ) < c ^ (5 * N) := pow_pos hc _
  have h2 : c ^ (5 * N) *
      ((Real.log x) ^ N * Real.exp (-c * (Real.log x) ^ (1 / 5 : ℝ)))
      ≤ c ^ (5 * N) := by
    have heq : (c * (Real.log x) ^ (1 / 5 : ℝ)) ^ (5 * N) *
        Real.exp (-(c * (Real.log x) ^ (1 / 5 : ℝ)))
        = c ^ (5 * N) *
          ((Real.log x) ^ N * Real.exp (-c * (Real.log x) ^ (1 / 5 : ℝ))) := by
      rw [mul_pow, hpow]; ring
    rwa [heq] at h
  have h3 : c ^ (5 * N) *
      ((Real.log x) ^ N * Real.exp (-c * (Real.log x) ^ (1 / 5 : ℝ)))
      ≤ c ^ (5 * N) * 1 := by rwa [mul_one]
  exact le_of_mul_le_mul_left h3 hcN


/-- Chernoff envelope at deviation `(log x)^(3/5)`, prefix length
`j ≤ log x`: decays like `exp(-c (log x)^(1/5))`. -/
lemma chernoffEnv_fp_le {c0 x : ℝ} {j : ℕ} (hc0 : 0 < c0)
    (hlog : 1 ≤ Real.log x) (hj1 : 1 ≤ j) (hj : (j : ℝ) ≤ Real.log x) :
    chernoffEnv (j : ℝ) (c0 * (Real.log x) ^ (3 / 5 : ℝ))
      ≤ Real.exp (-(min (c0 ^ 2) c0) * (Real.log x) ^ (1 / 5 : ℝ)) := by
  have hlogpos : 0 < Real.log x := by linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht2 : ((Real.log x) ^ (3 / 5 : ℝ)) ^ 2
      = Real.log x * (Real.log x) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogpos.le]
    have h1 : (3 / 5 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 5 := by norm_num
    rw [h1, Real.rpow_add hlogpos, Real.rpow_one]
  have hu_nonneg : 0 ≤ (Real.log x) ^ (1 / 5 : ℝ) := by positivity
  have hterm1 : min (c0 ^ 2) c0 * (Real.log x) ^ (1 / 5 : ℝ)
      ≤ (c0 * (Real.log x) ^ (3 / 5 : ℝ)) ^ 2 / j := by
    rw [mul_pow, ht2]
    have hdiv : c0 ^ 2 * (Real.log x) ^ (1 / 5 : ℝ)
        ≤ c0 ^ 2 * (Real.log x * (Real.log x) ^ (1 / 5 : ℝ)) / j := by
      rw [le_div_iff₀ hjpos]
      have h1 : (1 : ℝ) ≤ Real.log x / j := by
        rw [le_div_iff₀ hjpos]; linarith [hj]
      nlinarith [mul_nonneg (sq_nonneg c0) hu_nonneg, h1, hjpos,
        mul_le_mul_of_nonneg_left hj (mul_nonneg (sq_nonneg c0) hu_nonneg)]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu_nonneg) hdiv
  have hterm2 : min (c0 ^ 2) c0 * (Real.log x) ^ (1 / 5 : ℝ)
      ≤ |c0 * (Real.log x) ^ (3 / 5 : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    have htu : (Real.log x) ^ (1 / 5 : ℝ) ≤ (Real.log x) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
    calc min (c0 ^ 2) c0 * (Real.log x) ^ (1 / 5 : ℝ)
        ≤ c0 * (Real.log x) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hu_nonneg
      _ ≤ c0 * (Real.log x) ^ (3 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left htu hc0.le
  unfold chernoffEnv
  apply Real.exp_le_exp.mpr
  have hmin : min (c0 ^ 2) c0 * (Real.log x) ^ (1 / 5 : ℝ)
      ≤ min ((c0 * (Real.log x) ^ (3 / 5 : ℝ)) ^ 2 / j)
          |c0 * (Real.log x) ^ (3 / 5 : ℝ)| :=
    le_min hterm1 hterm2
  linarith



/-- Finite union bound for tsums. -/
lemma tsum_le_sum_tsum {ι : Type} (s : Finset ι) (F : ι → List ℕ → ℝ)
    (g : List ℕ → ℝ) (hg : Summable g)
    (hF : ∀ i ∈ s, Summable (F i))
    (hpoint : ∀ a, g a ≤ ∑ i ∈ s, F i a) :
    (∑' a, g a) ≤ ∑ i ∈ s, ∑' a, F i a := by
  have hHas := hasSum_sum (s := s) (f := F)
    (a := fun i => ∑' a, F i a) (fun i hi => (hF i hi).hasSum)
  calc (∑' a, g a) ≤ ∑' a, ∑ i ∈ s, F i a :=
        Summable.tsum_le_tsum hpoint hg hHas.summable
    _ = ∑ i ∈ s, ∑' a, F i a := hHas.tsum_eq

/-- Good-event bound (5.12), Geom form, uniform over `k ≤ n₀ x`. -/
theorem good_event_compl_geom :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x → ∀ k : ℕ, k ≤ n₀ x →
      (∑' a : List ℕ, (if fpGoodTuple x k a then 0 else tupleProb k a))
        ≤ C * (Real.log x) ^ (-11 : ℝ) := by
  obtain ⟨C0, c0, hC0, hc0, htail⟩ := geomChernoffTail
  set c1 : ℝ := min (c0 ^ 2) c0 with hc1def
  have hc1 : 0 < c1 := lt_min (by positivity) hc0
  obtain ⟨X1, hX1⟩ := eventually_log_pow_mul_exp_neg_le c1 hc1 12
  refine ⟨C0, max X1 4, hC0, fun x hx k hk => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hlog : 1 ≤ Real.log x := by
    have h1 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 : (0.69 : ℝ) < Real.log 2 :=
      lt_trans (by norm_num) Real.log_two_gt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  set t : ℝ := (Real.log x) ^ (3 / 5 : ℝ) with htdef
  have htpos : 0 < t := by positivity
  have hklog : (k : ℝ) ≤ Real.log x :=
    le_trans (by exact_mod_cast hk) (n₀_le_log (by linarith))
  -- per-prefix mass bound
  have hprefix : ∀ j ∈ Finset.Icc (1 : ℕ) k,
      (∑' a : List ℕ, (if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
          |((a.take j).sum : ℝ) - 2 * j| ≥ t
        then (1 / 2 : ℝ) ^ a.sum else 0))
        ≤ C0 * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [geom_prefix_mass hj.2 (fun p =>
      |(p.sum : ℝ) - 2 * (j : ℝ)| ≥ t)]
    refine le_trans (htail j hj.1 t htpos.le) ?_
    exact mul_le_mul_of_nonneg_left
      (chernoffEnv_fp_le hc0 hlog hj.1 (le_trans (by exact_mod_cast hj.2) hklog))
      hC0.le
  -- union bound over prefixes
  have hbad_sum : Summable (fun a : List ℕ =>
      if fpGoodTuple x k a then 0 else tupleProb k a) := by
    apply Summable.of_nonneg_of_le
      (f := fun a : List ℕ => if a.length = k ∧ (∀ y ∈ a, 1 ≤ y)
        then (1 / 2 : ℝ) ^ a.sum else 0)
    · intro a
      by_cases h : fpGoodTuple x k a
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        unfold tupleProb; split_ifs <;> positivity
    · intro a
      by_cases h : fpGoodTuple x k a
      · rw [ite_eq_left h]; split_ifs <;> positivity
      · rw [ite_eq_right h]; unfold tupleProb; exact le_refl _
    · have h := (geom_mgf 0 (by simp) k).1
      simpa using h
  have hpoint : ∀ a : List ℕ,
      (if fpGoodTuple x k a then 0 else tupleProb k a)
        ≤ ∑ j ∈ Finset.Icc (1 : ℕ) k,
            (if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
                |((a.take j).sum : ℝ) - 2 * j| ≥ t
              then (1 / 2 : ℝ) ^ a.sum else 0) := by
    intro a
    by_cases hgood : fpGoodTuple x k a
    · rw [ite_eq_left hgood]
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
    · rw [ite_eq_right hgood]
      by_cases hlen : a.length = k ∧ (∀ y ∈ a, 1 ≤ y)
      · have hdev : ∃ j ≤ k, |((a.take j).sum : ℝ) - 2 * j| ≥ t := by
          by_contra hc
          push_neg at hc
          exact hgood ⟨hlen.1, hlen.2, fun j hj => hc j hj⟩
        obtain ⟨j, hjk, hjdev⟩ := hdev
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · simp at hjdev
            linarith [htpos, hjdev]
          · exact hpos
        have hmem : j ∈ Finset.Icc (1 : ℕ) k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
        have hterm : (if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
              |((a.take j).sum : ℝ) - 2 * j| ≥ t
            then (1 / 2 : ℝ) ^ a.sum else 0) = (1 / 2 : ℝ) ^ a.sum :=
          ite_eq_left ⟨hlen.1, hlen.2, hjdev⟩
        have hle := Finset.single_le_sum
          (f := fun j : ℕ => if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
              |((a.take j).sum : ℝ) - 2 * j| ≥ t
            then (1 / 2 : ℝ) ^ a.sum else 0)
          (fun j _ => by split_ifs <;> positivity) hmem
        unfold tupleProb
        rw [ite_eq_left hlen]
        rwa [hterm] at hle
      · unfold tupleProb
        rw [ite_eq_right hlen]
        exact Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hunion : (∑' a : List ℕ, (if fpGoodTuple x k a then 0 else tupleProb k a))
      ≤ ∑ j ∈ (Finset.Icc 1 k : Finset ℕ),
          (∑' a : List ℕ, (if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
              |((a.take j).sum : ℝ) - 2 * j| ≥ t
            then (1 / 2 : ℝ) ^ a.sum else 0)) :=
    tsum_le_sum_tsum (Finset.Icc 1 k)
      (fun j a => if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
          |((a.take j).sum : ℝ) - 2 * j| ≥ t
        then (1 / 2 : ℝ) ^ a.sum else 0)
      (fun a => if fpGoodTuple x k a then 0 else tupleProb k a)
      hbad_sum
      (fun j _ => geom_summable k (fun a =>
        |((a.take j).sum : ℝ) - 2 * j| ≥ t))
      hpoint
  refine le_trans hunion ?_
  calc ∑ j ∈ (Finset.Icc 1 k : Finset ℕ),
        (∑' a : List ℕ, (if a.length = k ∧ (∀ y ∈ a, 1 ≤ y) ∧
            |((a.take j).sum : ℝ) - 2 * j| ≥ t
          then (1 / 2 : ℝ) ^ a.sum else 0))
      ≤ ∑ _j ∈ (Finset.Icc 1 k : Finset ℕ),
          C0 * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ)) :=
        Finset.sum_le_sum hprefix
    _ = (Finset.Icc 1 k).card *
          (C0 * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.log x * (C0 * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : (Finset.Icc 1 k).card ≤ k := by
          rw [Nat.card_Icc]; omega
        exact le_trans (by exact_mod_cast hcard) hklog
    _ ≤ C0 * (Real.log x) ^ (-11 : ℝ) := by
        have hkey := hX1 x (le_trans (le_max_left _ _) hx)
        have hpow10 : (0 : ℝ) < (Real.log x) ^ 11 := by positivity
        have hstep : Real.log x * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ))
            ≤ (Real.log x) ^ (-11 : ℝ) := by
          apply le_of_mul_le_mul_right _ hpow10
          have hrhs : (Real.log x) ^ (-11 : ℝ) * (Real.log x) ^ 11 = 1 := by
            rw [Real.rpow_neg hlogpos.le,
              show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact inv_mul_cancel₀ (ne_of_gt hpow10)
          rw [hrhs]
          have heq : Real.log x * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ)) *
              (Real.log x) ^ 11
              = (Real.log x) ^ 12 *
                Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ)) := by ring
          rw [heq]
          exact hkey
        calc Real.log x * (C0 * Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ)))
            = C0 * (Real.log x *
                Real.exp (-c1 * (Real.log x) ^ (1 / 5 : ℝ))) := by ring
          _ ≤ C0 * (Real.log x) ^ (-11 : ℝ) :=
              mul_le_mul_of_nonneg_left hstep hC0.le


/-- Tuple determined by `N mod 2^(3L)` when its sum is `< 3L`
(generalises `syrValList_mod`, tuple length `k` vs modulus `3L`). -/
lemma syrValList_mod_eq {N k L : ℕ} (hN : Odd N)
    (hsum : (syrValList N k).sum < 3 * L) :
    syrValList (N % 2 ^ (3 * L)) k = syrValList N k := by
  set a := syrValList N k with ha
  have hlen : a.length = k := syrValList_length N k
  have hpos : ∀ x ∈ a, 1 ≤ x := syrValList_pos hN k
  have hcong := (syrValList_eq_cong a hlen hpos N).mp ⟨hN, rfl⟩
  have hdvd : (2 : ℕ) ^ (a.sum + 1) ∣ 2 ^ (3 * L) :=
    pow_dvd_pow 2 (by omega)
  have hmod : N % 2 ^ (3 * L) ≡ N [MOD 2 ^ (a.sum + 1)] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hdvd]
  have hodd : Odd (N % 2 ^ (3 * L)) := by
    have h1 : N % 2 ^ (3 * L) % 2 = N % 2 := by
      have h := Nat.mod_mod_of_dvd N (pow_dvd_pow 2 (by omega : 1 ≤ 3 * L))
      simpa using h
    have h2 : N % 2 = 1 := Nat.odd_iff.mp hN
    exact Nat.odd_iff.mpr (by rw [h1, h2])
  have hcong' : 3 ^ k * (N % 2 ^ (3 * L)) + offsetNum a
      ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] :=
    ((hmod.mul_left (3 ^ k)).add_right (offsetNum a)).trans hcong
  exact ((syrValList_eq_cong a hlen hpos _).mpr hcong').2

/-- Converse: if the residue's tuple has sum `< 3L`, it equals `N`'s. -/
lemma syrValList_eq_mod {N k L : ℕ} (hN : Odd N)
    (hsum : (syrValList (N % 2 ^ (3 * L)) k).sum < 3 * L) :
    syrValList N k = syrValList (N % 2 ^ (3 * L)) k := by
  set r := N % 2 ^ (3 * L) with hr
  set a := syrValList r k with ha
  have hodd : Odd r := by
    have h1 : r % 2 = N % 2 := by
      have h := Nat.mod_mod_of_dvd N (pow_dvd_pow 2 (by omega : 1 ≤ 3 * L))
      simpa [hr] using h
    have h2 : N % 2 = 1 := Nat.odd_iff.mp hN
    exact Nat.odd_iff.mpr (by rw [h1, h2])
  have hlen : a.length = k := syrValList_length r k
  have hpos : ∀ x ∈ a, 1 ≤ x := syrValList_pos hodd k
  have hcong := (syrValList_eq_cong a hlen hpos r).mp ⟨hodd, rfl⟩
  have hdvd : (2 : ℕ) ^ (a.sum + 1) ∣ 2 ^ (3 * L) :=
    pow_dvd_pow 2 (by omega)
  have hmod : N ≡ r [MOD 2 ^ (a.sum + 1)] := by
    unfold Nat.ModEq
    rw [hr, Nat.mod_mod_of_dvd _ hdvd]
  have hcong' : 3 ^ k * N + offsetNum a
      ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] :=
    ((hmod.mul_left (3 ^ k)).add_right (offsetNum a)).trans hcong
  exact ((syrValList_eq_cong a hlen hpos N).mpr hcong').2


/-- Harmonic mass of a tuple event in `[y, y^α]`, via quotient fibers
mod `2^(3L)`: residues either realise the event or have tuple sum
`≥ 3L`. Generalises `badMass_le`. -/
lemma badMass_event_le {y : ℝ} {k L : ℕ} (Q : List ℕ → Prop) [DecidablePred Q]
    (hL : 1 ≤ L) (hy : 1 ≤ y) (hm : 2 * (2 : ℝ) ^ (3 * L) ≤ y) :
    ∑ N ∈ (logInterval y).filter (fun N => Q (syrValList N k)),
        (1 : ℝ) / N
      ≤ ((((Finset.range (2 ^ (3 * L))).filter
          (fun r => Odd r ∧ (Q (syrValList r k) ∨
            3 * L ≤ (syrValList r k).sum))).card : ℝ)
          / (2 : ℝ) ^ (3 * L))
        * (2 + Real.log 2 + (alpha - 1) * Real.log y) := by
  set m : ℕ := 2 ^ (3 * L) with hmdef
  set B := (Finset.range m).filter
    (fun r => Odd r ∧ (Q (syrValList r k) ∨ 3 * L ≤ (syrValList r k).sum)) with hB
  set E := (logInterval y).filter
    (fun N => Q (syrValList N k)) with hE
  have hmpos : 0 < m := by positivity
  have hmR : (m : ℝ) = (2 : ℝ) ^ (3 * L) := by
    rw [hmdef]; push_cast; ring
  have hEprop : ∀ N ∈ E, Odd N ∧ y ≤ N ∧ (N : ℝ) ≤ y ^ alpha
      ∧ Q (syrValList N k) := by
    intro N hN
    rw [hE, Finset.mem_filter] at hN
    obtain ⟨hNint, hNbad⟩ := hN
    rw [logInterval, Finset.mem_filter, Finset.mem_Icc] at hNint
    refine ⟨hNint.2, ?_, ?_, hNbad⟩
    · exact le_trans (Nat.le_ceil y) (by exact_mod_cast hNint.1.1)
    · exact le_trans (by exact_mod_cast hNint.1.2) (Nat.floor_le (by positivity))
  set A0 : ℕ := ⌊y / m⌋₊ with hA0
  set B0 : ℕ := ⌊y ^ alpha / m⌋₊ with hB0
  have hmle : (2 : ℝ) * m ≤ y := by rw [hmR]; exact hm
  have hA0ge : 1 ≤ A0 := by
    rw [hA0]
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by exact_mod_cast hmpos : (0:ℝ) < m)]
    linarith [hmle, hy]
  have hA0lb : y / (2 * m) ≤ A0 := by
    have h1 : y / m - 1 ≤ A0 := by
      have h := Nat.floor_le (show (0:ℝ) ≤ y / m by positivity)
      have h2 : (A0 : ℝ) ≤ y / m := h
      have h3 : y / m < A0 + 1 := Nat.lt_floor_add_one _
      linarith
    have h4 : y / (2 * m) ≤ y / m - 1 := by
      have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
      have heq : y / (2 * m) = (y / m) / 2 := by field_simp
      have hym : (2:ℝ) ≤ y / m := by
        rw [le_div_iff₀ hm0]
        linarith [hmle]
      rw [heq]
      linarith
    linarith
  have hmaps : ∀ N ∈ E, N / m ∈ Finset.Icc A0 B0 := by
    intro N hN
    obtain ⟨-, hNy, hNya, -⟩ := hEprop N hN
    rw [Finset.mem_Icc]
    constructor
    · rw [hA0]
      have h1 : ⌊y / m⌋₊ ≤ ⌊(N : ℝ) / m⌋₊ :=
        Nat.floor_mono (by gcongr)
      have h2 : ⌊(N : ℝ) / m⌋₊ = N / m := Nat.floor_div_eq_div N m
      omega
    · rw [hB0]
      have h1 : ⌊(N : ℝ) / m⌋₊ ≤ ⌊y ^ alpha / m⌋₊ :=
        Nat.floor_mono (by gcongr)
      have h2 : ⌊(N : ℝ) / m⌋₊ = N / m := Nat.floor_div_eq_div N m
      omega
  have hfiber : ∀ q ∈ Finset.Icc A0 B0,
      ∑ N ∈ E.filter (fun N => N / m = q), (1 : ℝ) / N
        ≤ (B.card : ℝ) / (q * m) := by
    intro q hk
    rw [Finset.mem_Icc] at hk
    have hkpos : 1 ≤ q := le_trans hA0ge hk.1
    have hcard : (E.filter (fun N => N / m = q)).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun N => N % m)
      · intro N hN
        rw [Finset.mem_coe, Finset.mem_filter] at hN
        obtain ⟨hNodd, -, -, hNbad⟩ := hEprop N hN.1
        rw [Finset.mem_coe, hB, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt N hmpos, ?_, ?_⟩
        · have h1 : N % m % 2 = N % 2 := by
            have h := Nat.mod_mod_of_dvd N
              (show (2:ℕ) ∣ m by rw [hmdef]; exact dvd_pow_self 2 (by omega))
            simpa using h
          exact Nat.odd_iff.mpr (by rw [h1]; exact Nat.odd_iff.mp hNodd)
        · by_cases hsum : (syrValList N k).sum < 3 * L
          · left
            have hdet : syrValList (N % m) k = syrValList N k := by
              rw [hmdef]
              exact syrValList_mod_eq hNodd hsum
            rw [hdet]; exact hNbad
          · right
            by_contra hlt
            push_neg at hlt
            have hdet : syrValList N k = syrValList (N % m) k := by
              rw [hmdef] at hlt ⊢
              exact syrValList_eq_mod hNodd hlt
            rw [hdet] at hsum
            exact hsum hlt
      · intro N₁ hN₁ N₂ hN₂ hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
        have e1 := Nat.div_add_mod N₁ m
        have e2 := Nat.div_add_mod N₂ m
        rw [hN₁.2] at e1
        rw [hN₂.2] at e2
        simp only [] at hEq
        omega
    calc ∑ N ∈ E.filter (fun N => N / m = q), (1 : ℝ) / N
        ≤ ∑ _N ∈ E.filter (fun N => N / m = q), (1 : ℝ) / (q * m) := by
          apply Finset.sum_le_sum
          intro N hN
          rw [Finset.mem_filter] at hN
          obtain ⟨hNodd, hNy, -, -⟩ := hEprop N hN.1
          have hNpos : (0:ℝ) < N := by
            have : (0:ℝ) < y := by linarith
            linarith
          apply one_div_le_one_div_of_le (by positivity)
          have h1 : N / m * m ≤ N := Nat.div_mul_le_self N m
          rw [hN.2] at h1
          have h2 : ((q * m : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
          push_cast at h2
          linarith [h2]
      _ = (E.filter (fun N => N / m = q)).card / (q * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
      _ ≤ (B.card : ℝ) / (q * m) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  have hsum_eq : ∑ N ∈ E, (1 : ℝ) / N
      = ∑ q ∈ Finset.Icc A0 B0,
          ∑ N ∈ E.filter (fun N => N / m = q), (1 : ℝ) / N :=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun N => (1 : ℝ) / N)).symm
  have hA0B0 : A0 ≤ B0 := by
    rw [hA0, hB0]
    apply Nat.floor_mono
    have hyya : y ≤ y ^ alpha := by
      have h := Real.rpow_le_rpow_of_exponent_le hy alpha_gt_one.le
      rwa [Real.rpow_one] at h
    have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
    exact div_le_div_of_nonneg_right hyya hm0.le
  have hlogbound : Real.log (B0 / A0)
      ≤ Real.log 2 + (alpha - 1) * Real.log y := by
    have hA0pos : (0:ℝ) < A0 := by exact_mod_cast hA0ge
    have hB0le : (B0 : ℝ) ≤ y ^ alpha / m :=
      Nat.floor_le (by positivity)
    have hratio : (B0 : ℝ) / A0 ≤ 2 * y ^ (alpha - 1) := by
      rw [div_le_iff₀ hA0pos]
      have hm0 : (0:ℝ) < m := by exact_mod_cast hmpos
      have hy0 : (0:ℝ) < y := by linarith
      calc (B0 : ℝ) ≤ y ^ alpha / m := hB0le
        _ = (2 * y ^ (alpha - 1)) * (y / (2 * m)) := by
            rw [Real.rpow_sub hy0, Real.rpow_one]
            field_simp
        _ ≤ (2 * y ^ (alpha - 1)) * A0 := by
            apply mul_le_mul_of_nonneg_left hA0lb
            positivity
    calc Real.log (B0 / A0) ≤ Real.log (2 * y ^ (alpha - 1)) :=
          Real.log_le_log (by
            have hB0pos : (0:ℝ) < B0 := by
              exact_mod_cast (lt_of_lt_of_le (by omega : 0 < A0) hA0B0)
            positivity) hratio
      _ = Real.log 2 + (alpha - 1) * Real.log y := by
          rw [Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow (by linarith)]
  calc ∑ N ∈ E, (1 : ℝ) / N
      = ∑ q ∈ Finset.Icc A0 B0,
          ∑ N ∈ E.filter (fun N => N / m = q), (1 : ℝ) / N := hsum_eq
    _ ≤ ∑ q ∈ Finset.Icc A0 B0, (B.card : ℝ) / (q * m) :=
        Finset.sum_le_sum hfiber
    _ = ((B.card : ℝ) / m) * ∑ q ∈ Finset.Icc A0 B0, (1 : ℝ) / q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        field_simp
    _ ≤ ((B.card : ℝ) / m) * (1 / A0 + Real.log (B0 / A0)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact harmonic_Icc_le hA0ge hA0B0
    _ ≤ ((B.card : ℝ) / (2 : ℝ) ^ (3 * L))
          * (2 + Real.log 2 + (alpha - 1) * Real.log y) := by
        rw [← hmR]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (1 : ℝ) / A0 ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hA0ge : (0:ℝ) < A0)]
          exact_mod_cast hA0ge
        linarith [hlogbound, h1]


/-- Odd residues mod `2^m` number `2^(m-1)`. -/
lemma card_odd_range_pow {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.range (2 ^ m)).filter Odd).card = 2 ^ (m - 1) := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have heq : (Finset.range (2 ^ m)).filter Odd
      = (Finset.range (2 ^ (m - 1))).image (fun q => 2 * q + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, ⟨q, hq⟩⟩
      refine ⟨q, by omega, by omega⟩
    · rintro ⟨q, hq, rfl⟩
      constructor
      · calc 2 * q + 1 < 2 * 2 ^ (m - 1) := by omega
          _ = 2 ^ m := hpow.symm
      · exact ⟨q, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range]

/-- Exact density of residues whose tuple sum is `< 3L`:
half the Geom mass of such tuples. -/
lemma residue_sum_lt_density {k L : ℕ} (hL : 1 ≤ L) :
    ((((Finset.range (2 ^ (3 * L))).filter
        (fun r => Odd r ∧ (syrValList r k).sum < 3 * L)).card : ℝ)
        / (2 : ℝ) ^ (3 * L))
      = (1 / 2) * ∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
            then (1 / 2 : ℝ) ^ a.sum else 0) := by
  set B := (Finset.range (2 ^ (3 * L))).filter
    (fun r => Odd r ∧ (syrValList r k).sum < 3 * L) with hB
  set A := B.image (fun r => syrValList r k) with hA
  have hAprop : ∀ a ∈ A, a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L := by
    intro a ha
    rw [hA, Finset.mem_image] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    rw [hB, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨syrValList_length r k, syrValList_pos hr.2.1 k, hr.2.2⟩
  have hcard : B.card = ∑ a ∈ A, countValList k (3 * L) a := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun r => syrValList r k) (s := B) (t := A)
      (fun r hr => Finset.mem_image_of_mem _ hr)]
    apply Finset.sum_congr rfl
    intro a ha
    unfold countValList
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, hB]
    constructor
    · rintro ⟨⟨hr1, hr2, -⟩, hr3⟩
      exact ⟨hr1, hr2, hr3⟩
    · rintro ⟨hr1, hr2, hr3⟩
      refine ⟨⟨hr1, hr2, ?_⟩, hr3⟩
      rw [hr3]
      exact (hAprop a ha).2.2
  have hterm : ∀ a ∈ A, (countValList k (3 * L) a : ℝ) / (2 : ℝ) ^ (3 * L)
      = (1 / 2) * (1 / 2 : ℝ) ^ a.sum := by
    intro a ha
    obtain ⟨hlen, hpos, hsum⟩ := hAprop a ha
    rw [count_syrValList (by omega) a hlen hpos hsum]
    have h1 : (3 * L - 1 - a.sum) + (a.sum + 1) = 3 * L := by omega
    have h2 : ((2 ^ (3 * L - 1 - a.sum) : ℕ) : ℝ)
        = (2 : ℝ) ^ (3 * L) / (2 : ℝ) ^ (a.sum + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity),
        ← pow_add, h1]
    rw [h2, div_pow, one_pow, pow_succ]
    field_simp
  have hdiv : (B.card : ℝ) / (2 : ℝ) ^ (3 * L)
      = (1 / 2) * ∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum := by
    rw [hcard, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [hdiv]
  congr 1
  have hsum_eq : (∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum)
      = ∑ a ∈ A, (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
          then (1 / 2 : ℝ) ^ a.sum else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [ite_eq_left (hAprop a ha)]
  rw [hsum_eq]
  symm
  apply tsum_eq_sum
  intro a ha
  by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
  · exfalso
    apply ha
    rw [hA, Finset.mem_image]
    have hcount : 0 < countValList k (3 * L) a := by
      rw [count_syrValList (by omega) a h.1 h.2.1 h.2.2]
      positivity
    unfold countValList at hcount
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcount
    rw [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨r, by
      rw [hB, Finset.mem_filter, Finset.mem_range]
      exact ⟨hr.1, hr.2.1, by rw [hr.2.2]; exact h.2.2⟩, hr.2.2⟩
  · rw [ite_eq_right h]


/-- Density of residues realising `Q` or with tuple sum `≥ 3L`:
at most half the corresponding Geom masses. -/
lemma badResidues_event_div_le {k L : ℕ} (Q : List ℕ → Prop) [DecidablePred Q] (hL : 1 ≤ L) :
    ((((Finset.range (2 ^ (3 * L))).filter
        (fun r => Odd r ∧ (Q (syrValList r k) ∨
          3 * L ≤ (syrValList r k).sum))).card : ℝ)
        / (2 : ℝ) ^ (3 * L))
      ≤ (1 / 2) * ((∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a
              then (1 / 2 : ℝ) ^ a.sum else 0))
          + ∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0)) := by
  set B := (Finset.range (2 ^ (3 * L))).filter
    (fun r => Odd r ∧ (Q (syrValList r k) ∨ 3 * L ≤ (syrValList r k).sum))
    with hB
  set B1 := (Finset.range (2 ^ (3 * L))).filter
    (fun r => Odd r ∧ Q (syrValList r k) ∧ (syrValList r k).sum < 3 * L)
    with hB1
  set B2 := (Finset.range (2 ^ (3 * L))).filter
    (fun r => Odd r ∧ 3 * L ≤ (syrValList r k).sum) with hB2
  have hsub : B ⊆ B1 ∪ B2 := by
    intro r hr
    rw [hB, Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_union]
    by_cases hsum : (syrValList r k).sum < 3 * L
    · left
      rw [hB1, Finset.mem_filter, Finset.mem_range]
      refine ⟨hr.1, hr.2.1, ?_, hsum⟩
      rcases hr.2.2 with h | h
      · exact h
      · omega
    · right
      rw [hB2, Finset.mem_filter, Finset.mem_range]
      exact ⟨hr.1, hr.2.1, by omega⟩
  have hcard_le : B.card ≤ B1.card + B2.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le B1 B2)
  -- B1 density via exact counting
  set A := B1.image (fun r => syrValList r k) with hA
  have hAprop : ∀ a ∈ A, a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a ∧
      a.sum < 3 * L := by
    intro a ha
    rw [hA, Finset.mem_image] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    rw [hB1, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨syrValList_length r k, syrValList_pos hr.2.1 k, hr.2.2.1, hr.2.2.2⟩
  have hcard1 : B1.card = ∑ a ∈ A, countValList k (3 * L) a := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun r => syrValList r k) (s := B1) (t := A)
      (fun r hr => Finset.mem_image_of_mem _ hr)]
    apply Finset.sum_congr rfl
    intro a ha
    unfold countValList
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, hB1]
    constructor
    · rintro ⟨⟨hr1, hr2, -, -⟩, hr3⟩
      exact ⟨hr1, hr2, hr3⟩
    · rintro ⟨hr1, hr2, hr3⟩
      refine ⟨⟨hr1, hr2, ?_, ?_⟩, hr3⟩
      · rw [hr3]; exact (hAprop a ha).2.2.1
      · rw [hr3]; exact (hAprop a ha).2.2.2
  have hterm : ∀ a ∈ A, (countValList k (3 * L) a : ℝ) / (2 : ℝ) ^ (3 * L)
      = (1 / 2) * (1 / 2 : ℝ) ^ a.sum := by
    intro a ha
    obtain ⟨hlen, hpos, -, hsum⟩ := hAprop a ha
    rw [count_syrValList (by omega) a hlen hpos hsum]
    have h1 : (3 * L - 1 - a.sum) + (a.sum + 1) = 3 * L := by omega
    have h2 : ((2 ^ (3 * L - 1 - a.sum) : ℕ) : ℝ)
        = (2 : ℝ) ^ (3 * L) / (2 : ℝ) ^ (a.sum + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity),
        ← pow_add, h1]
    rw [h2, div_pow, one_pow, pow_succ]
    field_simp
  have hB1dens : (B1.card : ℝ) / (2 : ℝ) ^ (3 * L)
      ≤ (1 / 2) * ∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a
            then (1 / 2 : ℝ) ^ a.sum else 0) := by
    have hdiv : (B1.card : ℝ) / (2 : ℝ) ^ (3 * L)
        = (1 / 2) * ∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum := by
      rw [hcard1, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    rw [hdiv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsum_eq : (∑ a ∈ A, (1 / 2 : ℝ) ^ a.sum)
        = ∑ a ∈ A, (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a
            then (1 / 2 : ℝ) ^ a.sum else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨h1, h2, h3, -⟩ := hAprop a ha
      rw [ite_eq_left ⟨h1, h2, h3⟩]
    rw [hsum_eq]
    exact (geom_summable k Q).sum_le_tsum A
      (fun a _ => by split_ifs <;> positivity)
  -- B2 density via total mass
  have hB2dens : (B2.card : ℝ) / (2 : ℝ) ^ (3 * L)
      = (1 / 2) * ∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum
            then (1 / 2 : ℝ) ^ a.sum else 0) := by
    set O := (Finset.range (2 ^ (3 * L))).filter Odd with hO
    set O1 := (Finset.range (2 ^ (3 * L))).filter
      (fun r => Odd r ∧ (syrValList r k).sum < 3 * L) with hO1
    have hO1eq : O.filter (fun r => (syrValList r k).sum < 3 * L) = O1 := by
      ext r
      simp only [hO, hO1, Finset.mem_filter, Finset.mem_range]
      tauto
    have hB2eq : O.filter (fun r => ¬ (syrValList r k).sum < 3 * L) = B2 := by
      ext r
      simp only [hO, hB2, Finset.mem_filter, Finset.mem_range, not_lt]
      tauto
    have hpart : O1.card + B2.card = O.card := by
      have h := Finset.card_filter_add_card_filter_not (s := O)
        (p := fun r => (syrValList r k).sum < 3 * L)
      rwa [hO1eq, hB2eq] at h
    have hOcard : O.card = 2 ^ (3 * L - 1) := card_odd_range_pow (by omega)
    have hO1dens := residue_sum_lt_density (k := k) hL
    have hS : (∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
            then (1 / 2 : ℝ) ^ a.sum else 0))
        + (∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum
            then (1 / 2 : ℝ) ^ a.sum else 0)) = 1 := by
      have hs1 : Summable (fun a : List ℕ =>
          if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
          then (1 / 2 : ℝ) ^ a.sum else 0) :=
        (geom_summable k (fun a => a.sum < 3 * L)).congr (fun a => by
          by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L <;>
            simp [h])
      have hs2 : Summable (fun a : List ℕ =>
          if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum
          then (1 / 2 : ℝ) ^ a.sum else 0) :=
        (geom_summable k (fun a => 3 * L ≤ a.sum)).congr (fun a => by
          by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum <;> simp only [h, ↓reduceIte])
      rw [← Summable.tsum_add hs1 hs2]
      have heq : (fun a : List ℕ =>
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
              then (1 / 2 : ℝ) ^ a.sum else 0)
            + (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0))
          = (fun a : List ℕ => if a.length = k ∧ (∀ x ∈ a, 1 ≤ x)
              then (1 / 2 : ℝ) ^ a.sum else 0) := by
        funext a
        by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x)
        · by_cases hsum : a.sum < 3 * L
          · rw [ite_eq_left ⟨h.1, h.2, hsum⟩,
              ite_eq_right (fun hc => by omega), ite_eq_left h, add_zero]
          · rw [ite_eq_right (fun hc => hsum hc.2.2),
              ite_eq_left ⟨h.1, h.2, by omega⟩, ite_eq_left h, zero_add]
        · rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1⟩),
            ite_eq_right (fun hc => h ⟨hc.1, hc.2.1⟩), ite_eq_right h,
            add_zero]
      rw [heq]
      exact geom_total k
    have hpow : (2 : ℝ) ^ (3 * L) = 2 * (2 : ℝ) ^ (3 * L - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hO1card : (O1.card : ℝ) / (2 : ℝ) ^ (3 * L)
        = (1 / 2) * ∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum < 3 * L
              then (1 / 2 : ℝ) ^ a.sum else 0) := hO1dens
    have hcast : (O1.card : ℝ) + B2.card = (2 : ℝ) ^ (3 * L - 1) := by
      have h : ((O1.card + B2.card : ℕ) : ℝ) = ((2 ^ (3 * L - 1) : ℕ) : ℝ) := by
        rw [hpart, hOcard]
      push_cast at h
      exact h
    have hdiv2 : (B2.card : ℝ) / (2 : ℝ) ^ (3 * L)
        = 1 / 2 - (O1.card : ℝ) / (2 : ℝ) ^ (3 * L) := by
      rw [eq_sub_iff_add_eq, ← add_div]
      rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (3 * L - 1) / (2 : ℝ) ^ (3 * L) by
        rw [hpow]; field_simp]
      congr 1
      linarith [hcast]
    rw [hdiv2, hO1card]
    linarith [hS]
  calc (B.card : ℝ) / (2 : ℝ) ^ (3 * L)
      ≤ ((B1.card : ℝ) + B2.card) / (2 : ℝ) ^ (3 * L) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard_le
    _ = (B1.card : ℝ) / (2 : ℝ) ^ (3 * L)
        + (B2.card : ℝ) / (2 : ℝ) ^ (3 * L) := add_div _ _ _
    _ ≤ (1 / 2) * ((∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ Q a
              then (1 / 2 : ℝ) ^ a.sum else 0))
          + ∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * L ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0)) := by
        rw [hB2dens]
        linarith [hB1dens]


/-- Good-event bound (5.12), log-uniform form, uniform over
`k ≤ n₀ x` and `y ∈ {x^α, x^(α²)}`. -/
theorem good_event_compl_log :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ k : ℕ, k ≤ n₀ x →
        logEventProb y (fun N => ¬ fpGoodTuple x k (syrValList N k))
          ≤ C * (Real.log x) ^ (-10 : ℝ) := by
  obtain ⟨Cg, Xg, hCg, hgeom⟩ := good_event_compl_geom
  obtain ⟨C0, c0, hC0, hc0, htail⟩ := geomChernoffTail
  obtain ⟨Y₀, hY₀⟩ := logInterval_harmonic_ge
  set c1 : ℝ := min (c0 ^ 2) c0 with hc1def
  have hc1 : 0 < c1 := lt_min (by positivity) hc0
  obtain ⟨X1, hX1⟩ := eventually_log_pow_mul_exp_neg_le c1 hc1 11
  obtain ⟨X2, hX2⟩ := eventually_const_le_rpow 2 (7 / 10) (by norm_num)
  refine ⟨4 * (Cg + C0), max (max Xg X1) (max X2 (max Y₀ (max 1024 (Real.exp 243)))),
    by linarith [hCg, hC0], fun x hx y hy k hk => ?_⟩
  have hx1024 : (1024 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_left 1024 _)
      (le_trans (le_max_right Y₀ _) (le_trans (le_max_right X2 _)
        (le_max_right _ _)))) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogx10 : 10 * Real.log 2 ≤ Real.log x := by
    have h : Real.log (1024 : ℝ) ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx1024
    have h2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog : 1 ≤ Real.log x := by linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hn01 : 1 ≤ n₀ x := by
    unfold n₀
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith [hlogx10]
  have hy_ge : x ^ alpha ≤ y := by
    rcases hy with rfl | rfl
    · exact le_refl _
    · apply Real.rpow_le_rpow_of_exponent_le hx1
      have ha : alpha = 1001 / 1000 := rfl
      rw [ha]; norm_num
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
  have hy1 : 1 ≤ y := by
    have h : (1 : ℝ) ≤ x ^ alpha := by
      rw [← Real.rpow_zero x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        have := alpha_gt_one; linarith)
    linarith
  have hlogy : Real.log y ≤ 2 * Real.log x := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
      have ha : alpha = 1001 / 1000 := rfl
      rw [ha]; nlinarith [hlogpos]
    · rw [Real.log_rpow hx0]
      have ha : alpha = 1001 / 1000 := rfl
      rw [ha]; nlinarith [hlogpos]
  have hxXg : Xg ≤ x :=
    le_trans (le_trans (le_max_left Xg X1) (le_max_left _ _)) hx
  have hxX1 : X1 ≤ x :=
    le_trans (le_trans (le_max_right Xg X1) (le_max_left _ _)) hx
  have hxX2 : X2 ≤ x :=
    le_trans (le_trans (le_max_left X2 _) (le_max_right _ _)) hx
  have hxY0 : Y₀ ≤ x :=
    le_trans (le_trans (le_max_left Y₀ _)
      (le_trans (le_max_right X2 _) (le_max_right _ _))) hx
  have hxexp : Real.exp 243 ≤ x :=
    le_trans (le_trans (le_max_right 1024 _)
      (le_trans (le_max_right Y₀ _) (le_trans (le_max_right X2 _)
        (le_max_right _ _)))) hx
  have hlog243 : (243 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 243) hxexp
    rwa [Real.log_exp] at h
  -- modulus bound `2 * 2^(3n₀) ≤ y`
  have hn0le : (n₀ x : ℝ) ≤ Real.log x / (10 * Real.log 2) :=
    Nat.floor_le (by positivity)
  have hpow : (2 : ℝ) ^ (3 * n₀ x) ≤ x ^ (3 / 10 : ℝ) := by
    apply pow_le_rpow_of_log_le (by norm_num) hx0
    have h1 : (n₀ x : ℝ) * (10 * Real.log 2) ≤ Real.log x := by
      rw [le_div_iff₀ (by positivity)] at hn0le
      linarith [hn0le]
    push_cast
    nlinarith [h1, hlog2]
  have hm : 2 * (2 : ℝ) ^ (3 * n₀ x) ≤ y := by
    have h2le : (2 : ℝ) ≤ x ^ (alpha - 3 / 10) := by
      refine le_trans (hX2 x hxX2) ?_
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have ha : alpha = 1001 / 1000 := rfl
      rw [ha]; norm_num
    have hsplit : x ^ alpha = x ^ (3 / 10 : ℝ) * x ^ (alpha - 3 / 10) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc 2 * (2 : ℝ) ^ (3 * n₀ x) ≤ 2 * x ^ (3 / 10 : ℝ) := by
          linarith [hpow]
      _ ≤ x ^ (alpha - 3 / 10) * x ^ (3 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = x ^ alpha := by rw [hsplit]; ring
      _ ≤ y := hy_ge
  -- Geom masses
  have hgeomQ : (∑' a : List ℕ,
        (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ ¬ fpGoodTuple x k a
          then (1 / 2 : ℝ) ^ a.sum else 0))
      ≤ Cg * (Real.log x) ^ (-11 : ℝ) := by
    have heq : (∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ ¬ fpGoodTuple x k a
            then (1 / 2 : ℝ) ^ a.sum else 0))
        = ∑' a : List ℕ, (if fpGoodTuple x k a then 0 else tupleProb k a) := by
      apply tsum_congr
      intro a
      by_cases hgood : fpGoodTuple x k a
      · rw [ite_eq_left hgood,
          ite_eq_right (fun hc => hc.2.2 hgood)]
      · rw [ite_eq_right hgood]
        unfold tupleProb
        by_cases hlen : a.length = k ∧ (∀ x ∈ a, 1 ≤ x)
        · rw [ite_eq_left ⟨hlen.1, hlen.2, hgood⟩, ite_eq_left hlen]
        · rw [ite_eq_right (fun hc => hlen ⟨hc.1, hc.2.1⟩),
            ite_eq_right hlen]
    rw [heq]
    exact hgeom x hxXg k hk
  have hsumge : (∑' a : List ℕ,
        (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
          then (1 / 2 : ℝ) ^ a.sum else 0))
      ≤ C0 * (Real.log x) ^ (-11 : ℝ) := by
    have hexp_le : Real.exp (-c1 * (n₀ x : ℝ)) ≤ (Real.log x) ^ (-11 : ℝ) := by
      set u : ℝ := (Real.log x) ^ (1 / 5 : ℝ) with hudef
      have hu5 : u ^ 5 = Real.log x := by
        rw [hudef, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hlogpos.le]
        norm_num
      have hu3 : (3 : ℝ) ≤ u := by
        by_contra hc
        push_neg at hc
        have hu0 : 0 ≤ u := by positivity
        have h1 : u ^ 5 < 3 ^ 5 :=
          pow_lt_pow_left₀ hc hu0 (by norm_num)
        rw [hu5] at h1
        norm_num at h1
        linarith
      have hn0u : u ≤ (n₀ x : ℝ) := by
        have h7 := log_le_n₀_add hx1
        have hu4 : (81 : ℝ) ≤ u ^ 4 := by
          calc (81 : ℝ) = 3 ^ 4 := by norm_num
            _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu3 4
        nlinarith [h7, hu5, hu3, hu4,
          mul_le_mul_of_nonneg_left hu4 (show (0:ℝ) ≤ u by linarith)]
      have hkey := hX1 x hxX1
      have hstep : Real.exp (-c1 * u) ≤ (Real.log x) ^ (-11 : ℝ) := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < (Real.log x) ^ 11 by
          positivity)
        have hrhs : (Real.log x) ^ (-11 : ℝ) * (Real.log x) ^ 11 = 1 := by
          rw [Real.rpow_neg hlogpos.le,
            show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact inv_mul_cancel₀ (by positivity)
        rw [hrhs, mul_comm]
        exact hkey
      refine le_trans ?_ hstep
      apply Real.exp_le_exp.mpr
      nlinarith [hc1, hn0u]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have hzero : (∑' a : List ℕ,
            (if a.length = 0 ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0)) = 0 := by
        have hpoint0 : ∀ a : List ℕ,
            (if a.length = 0 ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0) = 0 := by
          intro a
          by_cases h : a.length = 0 ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
          · exfalso
            have ha : a = [] := List.eq_nil_of_length_eq_zero h.1
            rw [ha] at h
            simp at h
            omega
          · rw [ite_eq_right h]
        calc (∑' a : List ℕ,
              (if a.length = 0 ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
                then (1 / 2 : ℝ) ^ a.sum else 0))
            = ∑' _a : List ℕ, (0 : ℝ) := tsum_congr hpoint0
          _ = 0 := tsum_zero
      rw [hzero]
      positivity
    · have hle : (∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0))
          ≤ ∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧
                |(a.sum : ℝ) - 2 * k| ≥ (n₀ x : ℝ)
              then (1 / 2 : ℝ) ^ a.sum else 0) := by
        have hs1 : Summable (fun a : List ℕ =>
            if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
            then (1 / 2 : ℝ) ^ a.sum else 0) :=
          (geom_summable k (fun a => 3 * n₀ x ≤ a.sum)).congr (fun a => by
            by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum <;>
              simp only [h, ↓reduceIte])
        have hs2 : Summable (fun a : List ℕ =>
            if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧
                |(a.sum : ℝ) - 2 * k| ≥ (n₀ x : ℝ)
            then (1 / 2 : ℝ) ^ a.sum else 0) :=
          (geom_summable k (fun a => |(a.sum : ℝ) - 2 * k| ≥ (n₀ x : ℝ))).congr
            (fun a => by
              by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧
                  |(a.sum : ℝ) - 2 * k| ≥ (n₀ x : ℝ) <;>
                simp only [h, ↓reduceIte])
        apply Summable.tsum_le_tsum _ hs1 hs2
        intro a
        by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
        · have hsum : (3 : ℝ) * (n₀ x : ℝ) ≤ (a.sum : ℝ) := by
            exact_mod_cast h.2.2
          have hkR : (k : ℝ) ≤ n₀ x := by exact_mod_cast hk
          have hdev : (n₀ x : ℝ) ≤ (a.sum : ℝ) - 2 * k := by linarith
          rw [ite_eq_left h,
            ite_eq_left ⟨h.1, h.2.1, le_trans hdev (le_abs_self _)⟩]
        · rw [ite_eq_right h]
          split_ifs <;> positivity
      refine le_trans hle ?_
      refine le_trans (htail k hk1 (n₀ x : ℝ) (by positivity)) ?_
      have henv : chernoffEnv (k : ℝ) (c0 * (n₀ x : ℝ))
          ≤ Real.exp (-c1 * (n₀ x : ℝ)) := by
        unfold chernoffEnv
        apply Real.exp_le_exp.mpr
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hkR : (k : ℝ) ≤ n₀ x := by exact_mod_cast hk
        have hn0R : (0 : ℝ) < n₀ x := by exact_mod_cast hn01
        have hterm1 : c1 * (n₀ x : ℝ)
            ≤ (c0 * (n₀ x : ℝ)) ^ 2 / k := by
          rw [le_div_iff₀ hkpos]
          have h1 : c0 ^ 2 * (n₀ x : ℝ) * k ≤ c0 ^ 2 * (n₀ x : ℝ) ^ 2 := by
            have hnn := mul_nonneg (mul_nonneg (sq_nonneg c0) hn0R.le)
              (sub_nonneg.mpr hkR)
            nlinarith [hnn]
          calc c1 * (n₀ x : ℝ) * k ≤ c0 ^ 2 * (n₀ x : ℝ) * k := by
                apply mul_le_mul_of_nonneg_right _ hkpos.le
                exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn0R.le
            _ ≤ c0 ^ 2 * (n₀ x : ℝ) ^ 2 := h1
            _ = (c0 * (n₀ x : ℝ)) ^ 2 := by ring
        have hterm2 : c1 * (n₀ x : ℝ) ≤ |c0 * (n₀ x : ℝ)| := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) hn0R.le
        have hmin := le_min hterm1 hterm2
        linarith
      calc C0 * chernoffEnv (k : ℝ) (c0 * (n₀ x : ℝ))
          ≤ C0 * Real.exp (-c1 * (n₀ x : ℝ)) :=
            mul_le_mul_of_nonneg_left henv hC0.le
        _ ≤ C0 * (Real.log x) ^ (-11 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_le hC0.le
  -- density and harmonic mass
  have hdens := badResidues_event_div_le (k := k) (L := n₀ x)
    (fun a => ¬ fpGoodTuple x k a) hn01
  have hdens_le : ((((Finset.range (2 ^ (3 * n₀ x))).filter
        (fun r => Odd r ∧ (¬ fpGoodTuple x k (syrValList r k) ∨
          3 * n₀ x ≤ (syrValList r k).sum))).card : ℝ)
        / (2 : ℝ) ^ (3 * n₀ x))
      ≤ (1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) := by
    refine le_trans hdens ?_
    have h1 : (∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ ¬ fpGoodTuple x k a
            then (1 / 2 : ℝ) ^ a.sum else 0))
        + (∑' a : List ℕ,
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
            then (1 / 2 : ℝ) ^ a.sum else 0))
        ≤ (Cg + C0) * (Real.log x) ^ (-11 : ℝ) := by
      have := add_le_add hgeomQ hsumge
      linarith [this]
    calc (1 / 2) * ((∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ ¬ fpGoodTuple x k a
              then (1 / 2 : ℝ) ^ a.sum else 0))
          + ∑' a : List ℕ,
            (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ 3 * n₀ x ≤ a.sum
              then (1 / 2 : ℝ) ^ a.sum else 0))
        ≤ (1 / 2) * ((Cg + C0) * (Real.log x) ^ (-11 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) := by ring
  have hharm := badMass_event_le (k := k) (L := n₀ x) (fun a => ¬ fpGoodTuple x k a) hn01 hy1 hm
  have hfactor : 2 + Real.log 2 + (alpha - 1) * Real.log y
      ≤ Real.log x := by
    have hlog2' : Real.log 2 < (0.7 : ℝ) :=
      lt_trans Real.log_two_lt_d9 (by norm_num)
    have ha : alpha - 1 = 1 / 1000 := by unfold alpha; norm_num
    rw [ha]
    nlinarith [hlog2', hlogy, hlog243]
  have hharm_le : ∑ N ∈ (logInterval y).filter
        (fun N => ¬ fpGoodTuple x k (syrValList N k)), (1 : ℝ) / N
      ≤ (1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x := by
    refine le_trans hharm ?_
    have hnn : (0 : ℝ) ≤ (1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) := by
      positivity
    calc ((((Finset.range (2 ^ (3 * n₀ x))).filter
            (fun r => Odd r ∧ (¬ fpGoodTuple x k (syrValList r k) ∨
              3 * n₀ x ≤ (syrValList r k).sum))).card : ℝ)
            / (2 : ℝ) ^ (3 * n₀ x))
          * (2 + Real.log 2 + (alpha - 1) * Real.log y)
        ≤ ((1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ)) * Real.log x :=
          mul_le_mul hdens_le hfactor (by
            have hlog2' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            have ha : (0 : ℝ) ≤ alpha - 1 := by
              have := alpha_gt_one; linarith
            have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
            positivity) hnn
      _ = (1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x := by
          ring
  -- divide by normaliser
  have hx_alpha : x ≤ x ^ alpha := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 alpha_gt_one.le
    rwa [Real.rpow_one] at h
  have hS : (1 : ℝ) / 8 ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N :=
    hY₀ y (le_trans hxY0 (le_trans hx_alpha hy_ge))
  have hformula : logEventProb y
        (fun N => ¬ fpGoodTuple x k (syrValList N k))
      = (∑ N ∈ (logInterval y).filter
          (fun N => ¬ fpGoodTuple x k (syrValList N k)), (1 : ℝ) / N)
        / (∑ N ∈ logInterval y, (1 : ℝ) / N) := by
    unfold logEventProb logProb
    rw [Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro N hNmem
    by_cases h : ¬ fpGoodTuple x k (syrValList N k)
    · simp [h, hNmem, one_div]
    · simp [h]
  rw [hformula]
  have hharm_nn : 0 ≤ ∑ N ∈ (logInterval y).filter
      (fun N => ¬ fpGoodTuple x k (syrValList N k)), (1 : ℝ) / N :=
    Finset.sum_nonneg (fun N _ => by positivity)
  have hdiv_le : (∑ N ∈ (logInterval y).filter
        (fun N => ¬ fpGoodTuple x k (syrValList N k)), (1 : ℝ) / N)
        / (∑ N ∈ logInterval y, (1 : ℝ) / N)
      ≤ 8 * ((1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x) := by
    rw [div_le_iff₀ (by linarith [hS])]
    calc ∑ N ∈ (logInterval y).filter
          (fun N => ¬ fpGoodTuple x k (syrValList N k)), (1 : ℝ) / N
        ≤ (1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x :=
          hharm_le
      _ = 8 * ((1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x)
            * (1 / 8) := by ring
      _ ≤ 8 * ((1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x)
            * (∑ N ∈ logInterval y, (1 : ℝ) / N) := by
          apply mul_le_mul_of_nonneg_left hS
          positivity
  refine le_trans hdiv_le ?_
  have hpow_eq : (Real.log x) ^ (-11 : ℝ) * Real.log x
      = (Real.log x) ^ (-10 : ℝ) := by
    rw [Real.rpow_neg hlogpos.le,
      show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_neg hlogpos.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  calc 8 * ((1 / 2) * (Cg + C0) * (Real.log x) ^ (-11 : ℝ) * Real.log x)
      = 4 * (Cg + C0) * ((Real.log x) ^ (-11 : ℝ) * Real.log x) := by ring
    _ ≤ 4 * (Cg + C0) * (Real.log x) ^ (-10 : ℝ) := by
        rw [hpow_eq]

/-! ### Proposition 1.11 (1.20), Chunk 2: orbit tracking and localization (scratch_120b.lean, transplanted 2026-12-07) -/

/-- The Syracuse offset is a sum of nonnegative terms. -/
lemma syrOffset_nonneg (a : List ℕ) : 0 ≤ syrOffset a := by
  unfold syrOffset
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- The length-`n` valuation list is a prefix of any longer one. -/
lemma syrValList_take : ∀ (N n k : ℕ),
    syrValList N n = (syrValList N (n + k)).take n := by
  intro N n k
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    have h1 : syrValList N (n + 1) = syrVal N :: syrValList (Syr N) n := rfl
    have h2 : n + 1 + k = (n + k) + 1 := by omega
    have h3 : syrValList N (n + 1 + k)
        = syrVal N :: syrValList (Syr N) (n + k) := by
      rw [h2]
      rfl
    rw [h1, h3, List.take_succ_cons, ih]

/-- Deterministic orbit tracking (5.14): on the good event, the first
`n ≤ n₀` Syracuse iterates stay within `exp(±2(log x)^(3/5))` of the
mean-field prediction `(3/4)^n N`. The hypothesis `x ≤ N` is essential
(the offset term is absorbed using `2^n ≤ N`). -/
lemma orbit_track {x : ℝ} {N n : ℕ} (hxexp : Real.exp 1 ≤ x)
    (hxN : x ≤ N) (hN : Odd N)
    (hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
    (hn : n ≤ n₀ x) :
    Real.exp (-2 * (Real.log x) ^ (3 / 5 : ℝ)) * (3 / 4 : ℝ) ^ n * N
        ≤ (Syr^[n] N : ℝ) ∧
      (Syr^[n] N : ℝ)
        ≤ Real.exp (2 * (Real.log x) ^ (3 / 5 : ℝ)) * (3 / 4 : ℝ) ^ n * N := by
  obtain ⟨-, -, hprefix⟩ := hgood
  set D : ℝ := (Real.log x) ^ (3 / 5 : ℝ) with hDdef
  set s : ℕ := (syrValList N n).sum with hsdef
  set t : ℝ := 2 * (n : ℝ) - (s : ℝ) with htdef
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxexp
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxexp
  have hD1 : 1 ≤ D := by
    rw [hDdef]
    exact Real.one_le_rpow hlogx (by norm_num)
  have hD0 : 0 ≤ D := le_trans zero_le_one hD1
  have htake := syrValList_take N n (n₀ x - n)
  rw [Nat.add_sub_cancel' hn] at htake
  have hsum : s = ((syrValList N (n₀ x)).take n).sum := by
    rw [hsdef, htake]
  have habs : |(s : ℝ) - 2 * n| < D := by
    have h := hprefix n hn
    rw [← hsum] at h
    exact h
  -- The iterate formula, cast to `ℝ`, with offset `F`.
  have hformQ := syr_iterate_formula hN n
  have hoffQ := syrOffset_le (syrValList N n) (syrValList_pos hN n)
  rw [syrValList_length] at hoffQ
  have hoff0Q := syrOffset_nonneg (syrValList N n)
  set F : ℝ := ((syrOffset (syrValList N n) : ℚ) : ℝ) with hFdef
  have hF0 : 0 ≤ F := by
    rw [hFdef]
    exact_mod_cast hoff0Q
  have hFle : F ≤ (3 / 2 : ℝ) ^ n := by
    have hcast : ((syrOffset (syrValList N n) : ℚ) : ℝ)
        ≤ (((3 / 2 : ℚ) ^ n : ℚ) : ℝ) := by exact_mod_cast hoffQ
    push_cast at hcast
    rw [hFdef]
    exact hcast
  have hform : (Syr^[n] N : ℝ) = (3 : ℝ) ^ n * N / (2 : ℝ) ^ s + F := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hformQ
    rw [hsdef, hFdef]
    push_cast at h
    exact h
  -- Main term as `(3/4)^n N` times the fluctuation factor `exp(t log 2)`.
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hexpfac : Real.exp (t * Real.log 2) = (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ s := by
    have h1 : t * Real.log 2
        = ((2 * n : ℕ) : ℝ) * Real.log 2 - (s : ℝ) * Real.log 2 := by
      rw [htdef]
      push_cast
      ring
    rw [h1, Real.exp_sub, ← pow_eq_exp (by norm_num : (0 : ℝ) < 2),
      ← pow_eq_exp (by norm_num : (0 : ℝ) < 2)]
  set P : ℝ := (3 / 4 : ℝ) ^ n * (N : ℝ) with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    positivity
  have hmain : (3 : ℝ) ^ n * N / (2 : ℝ) ^ s
      = P * Real.exp (t * Real.log 2) := by
    rw [hexpfac, hPdef, div_pow, h4]
    field_simp
  -- Fluctuation factor bounds from `|t| < D` and `log 2 < 1`.
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have htabs : |t| < D := by
    have h := habs
    rw [abs_sub_comm] at h
    rw [htdef]
    exact h
  have hprod_abs : |t| * Real.log 2 ≤ |t| * 1 :=
    mul_le_mul_of_nonneg_left hlog2lt1.le (abs_nonneg t)
  have hprod_le : t * Real.log 2 ≤ D := by
    have h2 : t * Real.log 2 ≤ |t| * Real.log 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self t) hlog2pos.le
    linarith [htabs, hprod_abs, h2]
  have hprod_ge : -D ≤ t * Real.log 2 := by
    have h2 : (-t) * Real.log 2 ≤ |t| * Real.log 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs t) hlog2pos.le
    linarith [htabs, hprod_abs, h2]
  have hfac_le : Real.exp (t * Real.log 2) ≤ Real.exp D :=
    Real.exp_le_exp.mpr hprod_le
  have hfac_ge : Real.exp (-D) ≤ Real.exp (t * Real.log 2) :=
    Real.exp_le_exp.mpr hprod_ge
  have hmain_le : P * Real.exp (t * Real.log 2) ≤ Real.exp D * P := by
    rw [mul_comm P]
    exact mul_le_mul_of_nonneg_right hfac_le hP0
  have hmain_ge : Real.exp (-D) * P ≤ P * Real.exp (t * Real.log 2) := by
    rw [mul_comm P]
    exact mul_le_mul_of_nonneg_right hfac_ge hP0
  -- Offset absorption: `2^n ≤ 2^(n₀ x) ≤ x ≤ N`, so `F ≤ P`.
  have hfloor : (n₀ x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
    unfold n₀
    apply Nat.floor_le
    positivity
  have hn0log : (n₀ x : ℝ) * Real.log 2 ≤ Real.log x := by
    have h1 := mul_le_mul_of_nonneg_right hfloor hlog2pos.le
    have h2 : Real.log x / (10 * Real.log 2) * Real.log 2
        = Real.log x / 10 := by
      rw [div_mul_eq_mul_div,
        mul_div_mul_right _ _ (ne_of_gt hlog2pos)]
    linarith [h1, h2.le, hlogx]
  have h2n0 : (2 : ℝ) ^ (n₀ x) ≤ x := by
    have h := pow_le_rpow_of_log_le (a := (2 : ℝ)) (x := x) (t := (1 : ℝ))
      (n := n₀ x) (by norm_num) hxpos (by simpa using hn0log)
    simpa using h
  have h2n : (2 : ℝ) ^ n ≤ N :=
    le_trans (le_trans (pow_le_pow_right₀ (by norm_num) hn) h2n0) hxN
  have hFleP : F ≤ P := by
    calc F ≤ (3 / 2 : ℝ) ^ n := hFle
      _ = (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
      _ ≤ (3 / 4 : ℝ) ^ n * N :=
          mul_le_mul_of_nonneg_left h2n (by positivity)
      _ = P := rfl
  -- `exp D + 1 ≤ exp (2D)` since `exp D ≥ D + 1 ≥ 2`.
  have hexpD : 2 ≤ Real.exp D := by
    have h := Real.add_one_le_exp D
    linarith [hD1, h]
  have hexp2D : Real.exp D + 1 ≤ Real.exp (2 * D) := by
    have h : Real.exp (2 * D) = Real.exp D * Real.exp D := by
      rw [show (2 : ℝ) * D = D + D by ring, Real.exp_add]
    rw [h]
    nlinarith [hexpD]
  constructor
  · calc Real.exp (-2 * D) * (3 / 4 : ℝ) ^ n * N
        = Real.exp (-2 * D) * P := by
          rw [hPdef]
          ring
      _ ≤ Real.exp (-D) * P :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by linarith [hD0])) hP0
      _ ≤ P * Real.exp (t * Real.log 2) := hmain_ge
      _ ≤ P * Real.exp (t * Real.log 2) + F := le_add_of_nonneg_right hF0
      _ = (Syr^[n] N : ℝ) := by rw [← hmain, ← hform]
  · calc (Syr^[n] N : ℝ) = P * Real.exp (t * Real.log 2) + F := by
          rw [hform, hmain]
      _ ≤ Real.exp D * P + P := add_le_add hmain_le hFleP
      _ = (Real.exp D + 1) * P := by ring
      _ ≤ Real.exp (2 * D) * P :=
          mul_le_mul_of_nonneg_right hexp2D hP0
      _ = Real.exp (2 * D) * (3 / 4 : ℝ) ^ n * N := by
          rw [hPdef]
          ring

/-- Harmonic sum over `[A, B]`: `log (B/A) ≤ Σ 1/k`. -/
lemma harmonic_Icc_ge {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log (B / A) ≤ ∑ k ∈ Finset.Icc A B, (1 : ℝ) / k := by
  have hterm : ∀ k : ℕ, 1 ≤ k →
      Real.log (k + 1) - Real.log k ≤ (1 : ℝ) / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
    rw [Real.log_div (by positivity) hk0.ne'] at h
    have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
    linarith
  have key : ∀ d : ℕ, Real.log (A + d + 1) - Real.log A
      ≤ ∑ k ∈ Finset.Icc A (A + d), (1 : ℝ) / k := by
    intro d
    induction d with
    | zero => simpa using hterm A hA
    | succ d ih =>
      have hsplit : (∑ k ∈ Finset.Icc A (A + (d + 1)), (1 : ℝ) / k)
          = (∑ k ∈ Finset.Icc A (A + d), (1 : ℝ) / k)
            + 1 / ((A + d + 1 : ℕ) : ℝ) := by
        rw [show A + (d + 1) = (A + d) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega)]
      rw [hsplit]
      have ht := hterm (A + d + 1) (by omega)
      push_cast at ih ht ⊢
      have heq : (A : ℝ) + ((d : ℝ) + 1) + 1
          = (A : ℝ) + (d : ℝ) + 1 + 1 := by ring
      rw [heq]
      linarith [ih, ht]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, B = A + d := ⟨B - A, by omega⟩
  have hlog : Real.log ((A + d : ℕ) / A)
      ≤ Real.log (A + d + 1) - Real.log A := by
    rw [Real.log_div (by exact_mod_cast (by omega : A + d ≠ 0))
      (by exact_mod_cast (by omega : A ≠ 0))]
    have hle : Real.log (A + d : ℕ) ≤ Real.log (A + d + 1 : ℕ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < A + d))
        (by exact_mod_cast Nat.le_succ _)
    push_cast at hle ⊢
    linarith
  exact le_trans hlog (key d)

/-- Harmonic normaliser asymptotics: `Σ_{odd N ∈ [y,y^α]} 1/N ≍ log y`
with explicit constants `(α-1)/4` and `2(α-1)`. -/
lemma logInterval_harmonic_asymp :
    ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y →
      ((alpha - 1) / 4) * Real.log y
          ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N ∧
        ∑ N ∈ logInterval y, (1 : ℝ) / N
          ≤ 2 * (alpha - 1) * Real.log y := by
  obtain ⟨Y₁, hY₁⟩ := eventually_const_le_rpow 3 (alpha - 1)
    (by unfold alpha; norm_num)
  refine ⟨max Y₁ (Real.exp 10000), fun y hy => ?_⟩
  have hyexp : Real.exp 10000 ≤ y :=
    le_trans (le_max_right _ _) hy
  have hy0 : (0 : ℝ) < y :=
    lt_of_lt_of_le (Real.exp_pos 10000) hyexp
  have hybig : (10001 : ℝ) ≤ y := by
    have h := Real.add_one_le_exp (10000 : ℝ)
    linarith
  have hlogy : (10000 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 10000]
    exact Real.log_le_log (Real.exp_pos 10000) hyexp
  have hpow3 : (3 : ℝ) ≤ y ^ (alpha - 1) :=
    hY₁ y (le_trans (le_max_left _ _) hy)
  have ha : alpha - 1 = 1 / 1000 := by unfold alpha; norm_num
  have hya : y ^ alpha = y * y ^ (alpha - 1) := by
    conv_lhs => rw [show alpha = 1 + (alpha - 1) by ring]
    rw [Real.rpow_add hy0, Real.rpow_one]
  have hya3 : 3 * y ≤ y ^ alpha := by
    rw [hya]
    nlinarith [hpow3, hy0]
  set A : ℕ := ⌈y⌉₊ with hAdef
  set B : ℕ := ⌊y ^ alpha⌋₊ with hBdef
  have hApos : 1 ≤ A := Nat.ceil_pos.mpr hy0
  have hAy : y ≤ (A : ℝ) := Nat.le_ceil y
  have hBy : (B : ℝ) ≤ y ^ alpha :=
    Nat.floor_le (Real.rpow_nonneg hy0.le alpha)
  have hAB : A ≤ B := by
    apply Nat.ceil_le.mpr
    have hfloor : y ^ alpha - 1 ≤ (B : ℝ) := by
      have h := Nat.lt_floor_add_one (y ^ alpha)
      rw [← hBdef] at h
      linarith
    linarith
  constructor
  · set C : ℕ := ⌈y / 2⌉₊ + 1 with hCdef
    set E : ℕ := ⌊(y ^ alpha - 1) / 2⌋₊ + 1 with hEdef
    have hCge : y / 2 + 1 ≤ (C : ℝ) := by
      have h := Nat.le_ceil (y / 2)
      rw [hCdef]
      push_cast
      linarith
    have hCle : (C : ℝ) ≤ y := by
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y / 2 by positivity)
      rw [hCdef]
      push_cast
      linarith [hybig]
    have hEge : (y ^ alpha - 1) / 2 ≤ (E : ℝ) := by
      have h := Nat.lt_floor_add_one ((y ^ alpha - 1) / 2)
      rw [hEdef]
      push_cast
      linarith
    have hEle : (E : ℝ) ≤ (y ^ alpha + 1) / 2 := by
      have h : (⌊(y ^ alpha - 1) / 2⌋₊ : ℝ)
          ≤ (y ^ alpha - 1) / 2 :=
        Nat.floor_le (by linarith [hya3, hybig])
      rw [hEdef]
      push_cast
      linarith
    have hCpos : 1 ≤ C := by omega
    have hCE : C ≤ E := by
      have h : (C : ℝ) ≤ E := by linarith [hCle, hEge, hya3, hybig]
      exact_mod_cast h
    have hsubimg : (Finset.Icc C E).image (fun j => 2 * j - 1)
        ⊆ logInterval y := by
      intro N hN
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hN
      rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := le_trans hCpos hj.1
      have hjC : (C : ℝ) ≤ j := by exact_mod_cast hj.1
      have hjE : (j : ℝ) ≤ E := by exact_mod_cast hj.2
      have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * j - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [logInterval, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨j - 1, by omega⟩⟩
      · apply Nat.ceil_le.mpr
        rw [hcast]
        linarith [hCge, hjC]
      · apply Nat.le_floor
        rw [hcast]
        linarith [hEle, hjE]
    have hsumimg : (∑ N ∈ (Finset.Icc C E).image
          (fun j : ℕ => (2 * j - 1 : ℕ)),
          (1 : ℝ) / N)
        = ∑ j ∈ Finset.Icc C E, (1 : ℝ) / ((2 * j - 1 : ℕ) : ℝ) := by
      apply Finset.sum_image
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      change 2 * a - 1 = 2 * b - 1 at hab
      omega
    have hsumsub : (∑ N ∈ (Finset.Icc C E).image
          (fun j : ℕ => (2 * j - 1 : ℕ)),
          (1 : ℝ) / N)
        ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubimg
        (fun N _ _ => by positivity)
    have hterm : ∀ j ∈ Finset.Icc C E,
        (1 / 2 : ℝ) * (1 / j) ≤ 1 / ((2 * j - 1 : ℕ) : ℝ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := le_trans hCpos hj.1
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
      have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * j - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hle : (1 : ℝ) / (2 * j) ≤ 1 / ((2 * j - 1 : ℕ) : ℝ) := by
        rw [hcast]
        apply one_div_le_one_div_of_le (by linarith [hj1r])
        linarith [hj0]
      have heq : (1 / 2 : ℝ) * (1 / j) = 1 / (2 * j) := by
        field_simp
      rw [heq]
      exact hle
    have hsumge : (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc C E, (1 : ℝ) / j)
        ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N := by
      calc (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc C E, (1 : ℝ) / j)
          = ∑ j ∈ Finset.Icc C E, (1 / 2 : ℝ) * (1 / j) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.Icc C E, (1 : ℝ) / ((2 * j - 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ∑ N ∈ (Finset.Icc C E).image
              (fun j : ℕ => (2 * j - 1 : ℕ)),
              (1 : ℝ) / N := hsumimg.symm
        _ ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N := hsumsub
    have hharmonic := harmonic_Icc_ge hCpos hCE
    have hC0 : (0 : ℝ) < C := by exact_mod_cast hCpos
    have hratio : (1 / 4 : ℝ) * y ^ (alpha - 1) ≤ (E : ℝ) / C := by
      calc (1 / 4 : ℝ) * y ^ (alpha - 1)
          ≤ ((y ^ alpha - 1) / 2) / y := by
            rw [le_div_iff₀ hy0, hya]
            have hya3' := hya3
            rw [hya] at hya3'
            linarith [hya3', hybig]
        _ ≤ (E : ℝ) / y := div_le_div_of_nonneg_right hEge hy0.le
        _ ≤ (E : ℝ) / C :=
            div_le_div_of_nonneg_left
              (by exact_mod_cast Nat.zero_le E) hC0 hCle
    have hlogratio : (alpha - 1) * Real.log y - Real.log 4
        ≤ Real.log ((E : ℝ) / C) := by
      calc (alpha - 1) * Real.log y - Real.log 4
          = Real.log ((1 / 4 : ℝ) * y ^ (alpha - 1)) := by
            rw [Real.log_mul (by norm_num)
              (Real.rpow_pos_of_pos hy0 _).ne', Real.log_rpow hy0]
            have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
              rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
                Real.log_inv]
            rw [hlog14]
            ring
        _ ≤ Real.log ((E : ℝ) / C) :=
            Real.log_le_log (by positivity) hratio
    have hlog4 : Real.log 4 ≤ 2 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [h]
      linarith [Real.log_two_lt_d9]
    have hmain : (10 : ℝ) ≤ (alpha - 1) * Real.log y := by
      rw [ha]
      linarith [hlogy]
    linarith [hsumge, hharmonic, hlogratio, hlog4, hmain]
  · have hsub : logInterval y ⊆ Finset.Icc A B := by
      unfold logInterval
      exact Finset.filter_subset _ _
    have hsumle : (∑ N ∈ logInterval y, (1 : ℝ) / N)
        ≤ ∑ k ∈ Finset.Icc A B, (1 : ℝ) / k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun N _ _ => by positivity)
    have hupper := harmonic_Icc_le hApos hAB
    have hA0 : (0 : ℝ) < A := by exact_mod_cast hApos
    have h1A : (1 : ℝ) / A ≤ 1 := by
      rw [div_le_one hA0]
      exact_mod_cast hApos
    have hratio : (B : ℝ) / A ≤ y ^ (alpha - 1) := by
      calc (B : ℝ) / A ≤ y ^ alpha / A :=
            div_le_div_of_nonneg_right hBy hA0.le
        _ ≤ y ^ alpha / y :=
            div_le_div_of_nonneg_left
              (Real.rpow_nonneg hy0.le alpha) hy0 hAy
        _ = y ^ (alpha - 1) := by
            rw [hya]
            field_simp
    have hlogratio : Real.log ((B : ℝ) / A)
        ≤ (alpha - 1) * Real.log y := by
      calc Real.log ((B : ℝ) / A) ≤ Real.log (y ^ (alpha - 1)) :=
            Real.log_le_log
              (div_pos (by exact_mod_cast (lt_of_lt_of_le hApos hAB)) hA0)
              hratio
        _ = (alpha - 1) * Real.log y := Real.log_rpow hy0 _
    have hconst : (1 : ℝ) ≤ (alpha - 1) * Real.log y := by
      rw [ha]
      linarith [hlogy]
    linarith [hsumle, hupper, h1A, hlogratio, hconst]

/-- Log-uniform point masses are nonnegative. -/
lemma logProb_nonneg (R : Finset ℕ) (N : ℕ) :
    0 ≤ logProb R N := by
  unfold logProb
  split_ifs
  · positivity
  · exact le_rfl

/-- Monotonicity of log-uniform event probabilities. -/
lemma logEventProb_mono {y : ℝ} {P Q : ℕ → Prop}
    (h : ∀ N : ℕ, P N → Q N) :
    logEventProb y P ≤ logEventProb y Q := by
  unfold logEventProb
  apply Finset.sum_le_sum
  intro N _
  by_cases hP : P N
  · simp [hP, h N hP]
  · simp only [hP, ite_false]
    split_ifs
    · exact logProb_nonneg _ _
    · exact le_rfl

/-- Union bound for log-uniform event probabilities. -/
lemma logEventProb_union_le {y : ℝ} {P Q : ℕ → Prop} :
    logEventProb y (fun N => P N ∨ Q N)
      ≤ logEventProb y P + logEventProb y Q := by
  unfold logEventProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro N _
  by_cases hP : P N <;> by_cases hQ : Q N <;>
    simp only [hP, hQ, or_false, or_true, ite_true, ite_false] <;>
    linarith [logProb_nonneg (logInterval y) N]

/-- An event's log-uniform probability is at most the harmonic mass of
any superset of its support inside `logInterval y`, divided by the
normaliser. -/
lemma logEventProb_le_harmonic {y : ℝ} {S : Finset ℕ}
    {P : ℕ → Prop}
    (hZ : 0 < ∑ N ∈ logInterval y, (N : ℝ)⁻¹)
    (hsub : ∀ N ∈ logInterval y, P N → N ∈ S) :
    logEventProb y P
      ≤ (∑ N ∈ S, (1 : ℝ) / N)
        / (∑ N ∈ logInterval y, (1 : ℝ) / N) := by
  have hZ' : (∑ N ∈ logInterval y, (N : ℝ)⁻¹)
      = ∑ N ∈ logInterval y, (1 : ℝ) / N :=
    Finset.sum_congr rfl (fun N _ => by rw [one_div])
  have hfilter : (logInterval y).filter P ⊆ S := by
    intro N hN
    rw [Finset.mem_filter] at hN
    exact hsub N hN.1 hN.2
  have hnum : (∑ N ∈ logInterval y,
        if P N then (N : ℝ)⁻¹ else 0)
      ≤ ∑ N ∈ S, (1 : ℝ) / N := by
    calc (∑ N ∈ logInterval y, if P N then (N : ℝ)⁻¹ else 0)
        = ∑ N ∈ (logInterval y).filter P, (N : ℝ)⁻¹ :=
          (Finset.sum_filter P _).symm
      _ ≤ ∑ N ∈ S, (N : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hfilter
            (fun N _ _ => by positivity)
      _ = ∑ N ∈ S, (1 : ℝ) / N :=
          Finset.sum_congr rfl (fun N _ => by rw [one_div])
  calc logEventProb y P
      = (∑ N ∈ logInterval y, if P N then (N : ℝ)⁻¹ else 0)
          / (∑ N ∈ logInterval y, (N : ℝ)⁻¹) := by
        unfold logEventProb logProb
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro N hN
        by_cases hP : P N <;> simp [hP, hN]
    _ ≤ (∑ N ∈ S, (1 : ℝ) / N)
          / (∑ N ∈ logInterval y, (1 : ℝ) / N) := by
        rw [← hZ']
        exact div_le_div_of_nonneg_right hnum hZ.le

/-- For large `x`, `(log x)^(4/5)` is a small fraction of `log x` and
`(log x)^(3/5)` is a small fraction of `(log x)^(4/5)`. -/
lemma eventually_log_pow_bounds :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (1000 : ℝ) ≤ Real.log x ∧
        (Real.log x) ^ (4 / 5 : ℝ) ≤ Real.log x / 100 ∧
        (Real.log x) ^ (3 / 5 : ℝ)
          ≤ (Real.log x) ^ (4 / 5 : ℝ) / 4 := by
  obtain ⟨T, hT⟩ := eventually_const_le_rpow 100 (1 / 5 : ℝ)
    (by norm_num)
  refine ⟨Real.exp (max T 1000), fun x hx => ?_⟩
  have hlogx : max T 1000 ≤ Real.log x := by
    rw [← Real.log_exp (max T 1000)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have ht1000 : (1000 : ℝ) ≤ Real.log x :=
    le_trans (le_max_right _ _) hlogx
  have ht0 : (0 : ℝ) < Real.log x := by linarith
  have h100 : (100 : ℝ) ≤ (Real.log x) ^ (1 / 5 : ℝ) :=
    hT _ (le_trans (le_max_left _ _) hlogx)
  have hE0 : (0 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) :=
    Real.rpow_nonneg ht0.le _
  have hD0 : (0 : ℝ) ≤ (Real.log x) ^ (3 / 5 : ℝ) :=
    Real.rpow_nonneg ht0.le _
  have hEeq : (Real.log x) ^ (4 / 5 : ℝ)
        * (Real.log x) ^ (1 / 5 : ℝ) = Real.log x := by
    rw [← Real.rpow_add ht0]
    norm_num
  have hDeq : (Real.log x) ^ (3 / 5 : ℝ)
        * (Real.log x) ^ (1 / 5 : ℝ)
      = (Real.log x) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add ht0]
    congr 1
    norm_num
  refine ⟨ht1000, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left h100 hE0
    linarith [h, hEeq.le]
  · have h := mul_le_mul_of_nonneg_left h100 hD0
    linarith [h, hDeq.le, hD0]

/-- Monotonicity when the implication only holds on the support. -/
lemma logEventProb_mono_on {y : ℝ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ logInterval y, P N → Q N) :
    logEventProb y P ≤ logEventProb y Q := by
  unfold logEventProb
  apply Finset.sum_le_sum
  intro N hN
  by_cases hP : P N
  · simp [hP, h N hN hP]
  · simp only [hP, ite_false]
    split_ifs
    · exact logProb_nonneg _ _
    · exact le_rfl

/-- Harmonic mass of `[⌈a⌉, ⌊b⌋]` when `b ≤ a * exp W` is `≤ 1 + W`
(the multiplicative strip estimate). -/
lemma harmonic_ceil_floor_le {a b W : ℝ} (ha : 0 < a)
    (hb0 : 0 ≤ b) (hb : b ≤ a * Real.exp W) (hW : 0 ≤ W) :
    ∑ k ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (1 : ℝ) / k ≤ 1 + W := by
  by_cases hAB : ⌈a⌉₊ ≤ ⌊b⌋₊
  · have hApos : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
    have hA0 : (0 : ℝ) < ⌈a⌉₊ := by exact_mod_cast hApos
    have h1A : (1 : ℝ) / ⌈a⌉₊ ≤ 1 := by
      rw [div_le_one hA0]
      exact_mod_cast hApos
    have hratio : (⌊b⌋₊ : ℝ) / ⌈a⌉₊ ≤ Real.exp W := by
      rw [div_le_iff₀ hA0]
      calc (⌊b⌋₊ : ℝ) ≤ b :=
            Nat.floor_le hb0
        _ ≤ a * Real.exp W := hb
        _ ≤ (⌈a⌉₊ : ℝ) * Real.exp W :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil a)
              (Real.exp_pos W).le
        _ = Real.exp W * ⌈a⌉₊ := by ring
    have hlog : Real.log ((⌊b⌋₊ : ℝ) / ⌈a⌉₊) ≤ W := by
      calc Real.log ((⌊b⌋₊ : ℝ) / ⌈a⌉₊)
          ≤ Real.log (Real.exp W) :=
            Real.log_le_log
              (div_pos (by exact_mod_cast
                (lt_of_lt_of_le hApos hAB)) hA0) hratio
        _ = W := Real.log_exp W
    have h := harmonic_Icc_le hApos hAB
    linarith [h, h1A, hlog]
  · have hempty : Finset.Icc ⌈a⌉₊ ⌊b⌋₊ = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
    linarith [hW]

/-- Deterministic passage localisation (5.16), multiplicative-strip
form: on the good event, if `N` is multiplicatively away from both
ends of `[y, y^α]` (by `exp W`), the first passage time lies in `Iy`. -/
lemma pass_time_mem_Iy_det {x y : ℝ} {N : ℕ}
    (hxexp : Real.exp 1 ≤ x) (hlogx : (1000 : ℝ) ≤ Real.log x)
    (hE : (Real.log x) ^ (4 / 5 : ℝ) ≤ Real.log x / 100)
    (hy : y = x ^ alpha ∨ y = x ^ (alpha ^ 2))
    (hN : N ∈ logInterval y)
    (hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
    (hlo : y * Real.exp (Real.log (4 / 3) * (Real.log x) ^ (4 / 5 : ℝ)
        + 2 * (Real.log x) ^ (3 / 5 : ℝ) + Real.log (4 / 3)) < N)
    (hhi : (N : ℝ) < y ^ alpha
        * Real.exp (-(Real.log (4 / 3) * (Real.log x) ^ (4 / 5 : ℝ)
        + 2 * (Real.log x) ^ (3 / 5 : ℝ) + Real.log (4 / 3)))) :
    ∃ n ∈ Iy x y, firstPassTime x N = n := by
  set D : ℝ := (Real.log x) ^ (3 / 5 : ℝ) with hDdef
  set E : ℝ := (Real.log x) ^ (4 / 5 : ℝ) with hEdef
  set L : ℝ := Real.log (4 / 3) with hLdef
  set W : ℝ := L * E + 2 * D + L with hWdef
  have hx0 : (0 : ℝ) < x :=
    lt_of_lt_of_le (Real.exp_pos 1) hxexp
  have hx1 : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hy_ge : x ^ alpha ≤ y := by
    rcases hy with rfl | rfl
    · exact le_rfl
    · apply Real.rpow_le_rpow_of_exponent_le hx1
      unfold alpha
      norm_num
  have hypos : (0 : ℝ) < y :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 alpha) hy_ge
  have hx_le_y : x ≤ y := by
    have h : x ≤ x ^ alpha := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hx1
        alpha_gt_one.le
      rwa [Real.rpow_one] at h2
    linarith [hy_ge]
  obtain ⟨hNicc, hNodd⟩ := by
    simpa only [logInterval, Finset.mem_filter] using hN
  rw [Finset.mem_Icc] at hNicc
  have hNge : y ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil y) (by exact_mod_cast hNicc.1)
  have hxN : x ≤ (N : ℝ) := le_trans hx_le_y hNge
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hypos hNge
  have hLge : (1 / 4 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 3 / 4 by norm_num)
    rw [hLdef, show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num,
      Real.log_inv]
    linarith
  have hLle : L ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 4 / 3 by norm_num)
    rw [hLdef]
    linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hD1 : (1 : ℝ) ≤ D :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hE1 : (1 : ℝ) ≤ E :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hlogy_low : alpha * Real.log x ≤ Real.log y := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
    · rw [Real.log_rpow hx0]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold alpha
      norm_num
  have hlogy_high : Real.log y ≤ alpha ^ 2 * Real.log x := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold alpha
      norm_num
    · rw [Real.log_rpow hx0]
  have hlogN_low : Real.log y + W < Real.log N := by
    calc Real.log y + W = Real.log (y * Real.exp W) := by
          rw [Real.log_mul hypos.ne' (Real.exp_pos W).ne',
            Real.log_exp]
      _ < Real.log N :=
          Real.log_lt_log (mul_pos hypos (Real.exp_pos W)) hlo
  have hlogN_high : Real.log N < alpha * Real.log y - W := by
    calc Real.log N < Real.log (y ^ alpha * Real.exp (-W)) :=
          Real.log_lt_log hNpos hhi
      _ = alpha * Real.log y - W := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hypos alpha).ne'
            (Real.exp_pos (-W)).ne', Real.log_rpow hypos,
            Real.log_exp]
          ring
  set lo : ℕ := ⌈Real.log (y / x) / L + E⌉₊ with hlodef
  set hi : ℕ := ⌊Real.log (y ^ alpha / x) / L - E⌋₊ with hhidef
  have hlogx0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hlogyx : Real.log (y / x) ≤ 3 / 1000 * Real.log x := by
    rw [Real.log_div hypos.ne' hx0.ne']
    have h1 : (alpha ^ 2 - 1) * Real.log x
        ≤ 3 / 1000 * Real.log x := by
      apply mul_le_mul_of_nonneg_right _ hlogx0
      unfold alpha
      norm_num
    linarith [hlogy_high, h1]
  have hlogyx0 : (0 : ℝ) ≤ Real.log (y / x) := by
    rw [Real.log_div hypos.ne' hx0.ne']
    have h1 : Real.log x ≤ alpha * Real.log x := by
      have h2 := mul_le_mul_of_nonneg_right alpha_gt_one.le hlogx0
      simpa using h2
    linarith [hlogy_low, h1]
  have hlogyax : Real.log (y ^ alpha / x)
      ≤ 4 / 1000 * Real.log x := by
    rw [Real.log_div (Real.rpow_pos_of_pos hypos alpha).ne' hx0.ne',
      Real.log_rpow hypos]
    have h1 : alpha * Real.log y
        ≤ alpha * (alpha ^ 2 * Real.log x) :=
      mul_le_mul_of_nonneg_left hlogy_high (by
        have := alpha_gt_one
        linarith)
    have h2 : (alpha ^ 3 - 1) * Real.log x
        ≤ 4 / 1000 * Real.log x := by
      apply mul_le_mul_of_nonneg_right _ hlogx0
      unfold alpha
      norm_num
    nlinarith [h1, h2]
  have hlogyax0 : (0 : ℝ) ≤ Real.log (y ^ alpha / x) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hypos alpha).ne' hx0.ne',
      Real.log_rpow hypos]
    have h1 : Real.log x ≤ alpha * Real.log x := by
      have h2 := mul_le_mul_of_nonneg_right alpha_gt_one.le hlogx0
      simpa using h2
    have h3 : alpha * Real.log x ≤ alpha * Real.log y :=
      mul_le_mul_of_nonneg_left (by linarith [hlogy_low, h1]) (by
        have := alpha_gt_one
        linarith)
    linarith [h1, h3]
  have hn0ge : Real.log x / 7 - 1 ≤ (n₀ x : ℝ) := by
    have hfloor : Real.log x / (10 * Real.log 2) - 1
        ≤ (n₀ x : ℝ) := by
      have h := Nat.lt_floor_add_one
        (Real.log x / (10 * Real.log 2))
      unfold n₀
      linarith
    have hdiv : Real.log x / 7
        ≤ Real.log x / (10 * Real.log 2) := by
      apply div_le_div_of_nonneg_left hlogx0
        (by positivity)
      linarith [Real.log_two_lt_d9]
    linarith
  have hdivL : Real.log (y / x) / L
      ≤ 12 / 1000 * Real.log x := by
    rw [div_le_iff₀ hLpos]
    have h1 := mul_le_mul_of_nonneg_left hLge hlogx0
    nlinarith [hlogyx, h1]
  have hdivL2 : Real.log (y ^ alpha / x) / L
      ≤ 16 / 1000 * Real.log x := by
    rw [div_le_iff₀ hLpos]
    have h1 := mul_le_mul_of_nonneg_left hLge hlogx0
    nlinarith [hlogyax, h1]
  have hlo_n0 : lo ≤ n₀ x := by
    have hle : (lo : ℝ) ≤ Real.log (y / x) / L + E + 1 := by
      have h := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ Real.log (y / x) / L + E by
          have hdiv0 : (0 : ℝ) ≤ Real.log (y / x) / L :=
            div_nonneg hlogyx0 hLpos.le
          linarith [hE1])
      rw [hlodef]
      linarith [h.le]
    have hcast : (lo : ℝ) ≤ (n₀ x : ℝ) := by
      linarith [hle, hdivL, hE, hn0ge, hlogx]
    exact_mod_cast hcast
  have hhi_n0 : hi ≤ n₀ x := by
    by_cases harg : (0 : ℝ)
        ≤ Real.log (y ^ alpha / x) / L - E
    · have hle : (hi : ℝ)
          ≤ Real.log (y ^ alpha / x) / L - E := by
        rw [hhidef]
        exact Nat.floor_le harg
      have hcast : (hi : ℝ) ≤ (n₀ x : ℝ) := by
        linarith [hle, hdivL2, hE1, hn0ge, hlogx]
      exact_mod_cast hcast
    · have hhi0 : hi = 0 := by
        rw [hhidef]
        exact Nat.floor_eq_zero.mpr (by linarith [harg])
      omega
  have hlog34 : Real.log (3 / 4 : ℝ) = -L := by
    rw [hLdef, show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num,
      Real.log_inv, neg_neg]
  have hexp_low : ∀ m : ℕ,
      Real.exp (-2 * D) * (3 / 4 : ℝ) ^ m * N
        = Real.exp (Real.log N - 2 * D - m * L) := by
    intro m
    rw [pow_eq_exp (by norm_num) m, hlog34,
      ← Real.exp_log hNpos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  have hexp_up : ∀ m : ℕ,
      Real.exp (2 * D) * (3 / 4 : ℝ) ^ m * N
        = Real.exp (Real.log N + 2 * D - m * L) := by
    intro m
    rw [pow_eq_exp (by norm_num) m, hlog34,
      ← Real.exp_log hNpos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  have hbefore : ∀ m : ℕ, m < lo →
      x < (Syr^[m] N : ℝ) := by
    intro m hm
    have hmle : (m : ℝ) ≤ Real.log (y / x) / L + E := by
      by_contra h
      push Not at h
      have hle : lo ≤ m := Nat.ceil_le.mpr h.le
      omega
    have hmL : (m : ℝ) * L ≤ Real.log (y / x) + E * L := by
      have h := mul_le_mul_of_nonneg_right hmle hLpos.le
      rwa [add_mul, div_mul_cancel₀ _ hLpos.ne'] at h
    have harg : Real.log x < Real.log N - 2 * D - m * L := by
      have heq : Real.log (y / x) = Real.log y - Real.log x :=
        Real.log_div hypos.ne' hx0.ne'
      linarith [hlogN_low, hmL, hLpos, heq.le]
    have horbit := (orbit_track hxexp hxN hNodd hgood
      (le_trans hm.le hlo_n0)).1
    calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ < Real.exp (Real.log N - 2 * D - m * L) :=
          Real.exp_lt_exp.mpr harg
      _ = Real.exp (-2 * D) * (3 / 4 : ℝ) ^ m * N :=
          (hexp_low m).symm
      _ ≤ (Syr^[m] N : ℝ) := horbit
  have hat : (Syr^[hi] N : ℝ) ≤ x := by
    have hhi_arg : Real.log (y ^ alpha / x) / L - E - 1
        < (hi : ℝ) := by
      have h := Nat.lt_floor_add_one
        (Real.log (y ^ alpha / x) / L - E)
      rw [← hhidef] at h
      linarith
    have hhiL : Real.log (y ^ alpha / x) - E * L - L
        < (hi : ℝ) * L := by
      have h := mul_lt_mul_of_pos_right hhi_arg hLpos
      rwa [sub_mul, sub_mul, div_mul_cancel₀ _ hLpos.ne',
        one_mul] at h
    have harg : Real.log N + 2 * D - hi * L < Real.log x := by
      have heq : Real.log (y ^ alpha / x)
          = alpha * Real.log y - Real.log x := by
        rw [Real.log_div (Real.rpow_pos_of_pos hypos alpha).ne'
          hx0.ne', Real.log_rpow hypos]
      linarith [hlogN_high, hhiL, heq.le]
    have horbit := (orbit_track hxexp hxN hNodd hgood hhi_n0).2
    calc (Syr^[hi] N : ℝ)
        ≤ Real.exp (2 * D) * (3 / 4 : ℝ) ^ hi * N := horbit
      _ = Real.exp (Real.log N + 2 * D - hi * L) := hexp_up hi
      _ ≤ Real.exp (Real.log x) :=
          Real.exp_le_exp.mpr harg.le
      _ = x := Real.exp_log hx0
  have hex : ∃ n : ℕ, (Syr^[n] N : ℝ) ≤ x := ⟨hi, hat⟩
  set T : ℕ := Nat.find hex with hTdef
  have hTle : T ≤ hi := Nat.find_min' hex hat
  have hloT : lo ≤ T := by
    by_contra h
    push Not at h
    have h1 := hbefore T h
    have h2 := Nat.find_spec hex
    linarith
  refine ⟨T, ?_, ?_⟩
  · unfold Iy
    rw [Finset.mem_Icc]
    exact ⟨hloT, hTle⟩
  · rw [firstPassTime_eq_nat_iff]
    refine ⟨Nat.find_spec hex, fun m hm => ?_⟩
    by_contra h
    push Not at h
    have hle := Nat.find_min' hex h
    omega

/-- Passage-time localisation (5.16) with the multiplicative-strip
fix: `P(T_x(N_y) ∉ I_y) ≪ (log x)^(-1/5)` for `y ∈ {x^α, x^(α²)}`. -/
lemma pass_time_mem_Iy :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
        logEventProb y
            (fun N => ¬ ∃ n ∈ Iy x y, firstPassTime x N = n)
          ≤ C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨Cg, Xg, hCg, hgoodbound⟩ := good_event_compl_log
  obtain ⟨Y₀, hY₀⟩ := logInterval_harmonic_asymp
  obtain ⟨Xh, hXh⟩ := eventually_log_pow_bounds
  refine ⟨Cg + 24000,
    max Xg (max Xh (max Y₀ (Real.exp 1000))),
    by linarith [hCg], fun x hx y hy => ?_⟩
  have hxg : Xg ≤ x := le_trans (le_max_left _ _) hx
  have hxh : Xh ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxy0 : Y₀ ≤ x :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxexp1000 : Real.exp 1000 ≤ x :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hlogx, hEbound, hDbound⟩ := hXh x hxh
  have hxexp : Real.exp 1 ≤ x :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hxexp1000
  have hx0 : (0 : ℝ) < x :=
    lt_of_lt_of_le (Real.exp_pos 1) hxexp
  have hx1 : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hy_ge : x ^ alpha ≤ y := by
    rcases hy with rfl | rfl
    · exact le_rfl
    · apply Real.rpow_le_rpow_of_exponent_le hx1
      unfold alpha
      norm_num
  have hypos : (0 : ℝ) < y :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 alpha) hy_ge
  have hx_le_y : x ≤ y := by
    have h : x ≤ x ^ alpha := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hx1
        alpha_gt_one.le
      rwa [Real.rpow_one] at h2
    linarith [hy_ge]
  have hlogy_low : alpha * Real.log x ≤ Real.log y := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
    · rw [Real.log_rpow hx0]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold alpha
      norm_num
  have hZlower : Real.log x / 4000
      ≤ ∑ N ∈ logInterval y, (1 : ℝ) / N := by
    have h := (hY₀ y (le_trans hxy0 hx_le_y)).1
    have ha : alpha - 1 = 1 / 1000 := by unfold alpha; norm_num
    have h1 : Real.log x ≤ alpha * Real.log x := by
      have h2 := mul_le_mul_of_nonneg_right alpha_gt_one.le
        (by linarith : (0 : ℝ) ≤ Real.log x)
      simpa using h2
    have h2 : ((alpha - 1) / 4) * Real.log y
        = Real.log y / 4000 := by
      rw [ha]
      ring
    linarith [h, h1, hlogy_low, h2.le]
  have hZinvpos : (0 : ℝ)
      < ∑ N ∈ logInterval y, (N : ℝ)⁻¹ := by
    have h : (∑ N ∈ logInterval y, (N : ℝ)⁻¹)
        = ∑ N ∈ logInterval y, (1 : ℝ) / N :=
      Finset.sum_congr rfl (fun N _ => by rw [one_div])
    rw [h]
    linarith [hZlower, hlogx]
  set D : ℝ := (Real.log x) ^ (3 / 5 : ℝ) with hDdef
  set E : ℝ := (Real.log x) ^ (4 / 5 : ℝ) with hEdef
  set L : ℝ := Real.log (4 / 3) with hLdef
  set W : ℝ := L * E + 2 * D + L with hWdef
  have hLpos : (0 : ℝ) < L :=
    Real.log_pos (by norm_num)
  have hLle : L ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 4 / 3 by norm_num)
    rw [hLdef]
    linarith
  have hE1 : (1 : ℝ) ≤ E :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hD0 : (0 : ℝ) ≤ D :=
    Real.rpow_nonneg (by linarith) _
  have hW0 : (0 : ℝ) ≤ W := by
    have h1 : (0 : ℝ) ≤ L * E :=
      mul_nonneg hLpos.le (by linarith [hE1])
    linarith [h1, hD0, hLpos]
  have hWle : W ≤ 2 * E := by
    have h1 : L * E ≤ E / 3 := by
      have h2 := mul_le_mul_of_nonneg_right hLle
        (by linarith [hE1] : (0 : ℝ) ≤ E)
      linarith [h2]
    linarith [h1, hDbound, hLle, hE1]
  have hbad : logEventProb y
        (fun N => ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
      ≤ Cg * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    calc logEventProb y
          (fun N => ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
        ≤ Cg * (Real.log x) ^ (-10 : ℝ) :=
          hgoodbound x hxg y hy (n₀ x) le_rfl
      _ ≤ Cg * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by norm_num)) hCg.le
  have hEeq : E = Real.log x * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [hEdef, show (4 / 5 : ℝ) = 1 + -(1 / 5) by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one]
  have hstrip_bound : ∀ (P : ℕ → Prop) (S : Finset ℕ),
      (∀ N ∈ logInterval y, P N → N ∈ S) →
      (∑ N ∈ S, (1 : ℝ) / N) ≤ 1 + W →
      logEventProb y P
        ≤ 12000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    intro P S hsub hsum
    calc logEventProb y P
        ≤ (∑ N ∈ S, (1 : ℝ) / N)
            / (∑ N ∈ logInterval y, (1 : ℝ) / N) :=
          logEventProb_le_harmonic hZinvpos hsub
      _ ≤ (1 + W) / (Real.log x / 4000) := by
          apply le_trans
            (div_le_div_of_nonneg_right hsum
              (by linarith [hZlower, hlogx]))
          apply div_le_div_of_nonneg_left (by linarith [hW0])
            (by linarith [hlogx]) hZlower
      _ ≤ 12000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
          have hnum : 1 + W ≤ 3 * E := by
            linarith [hWle, hE1]
          have h1 : (1 + W) / (Real.log x / 4000)
              ≤ 3 * E / (Real.log x / 4000) :=
            div_le_div_of_nonneg_right hnum (by linarith [hlogx])
          have h2 : 3 * E / (Real.log x / 4000)
              = 12000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
            rw [hEeq]
            field_simp
            ring
          linarith [h1, h2.le]
  have hstrip_lo : logEventProb y
        (fun N => (N : ℝ) ≤ y * Real.exp W)
      ≤ 12000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    apply hstrip_bound _ (Finset.Icc ⌈y⌉₊ ⌊y * Real.exp W⌋₊)
    · intro N hN hP
      obtain ⟨hNicc, -⟩ := by
        simpa only [logInterval, Finset.mem_filter] using hN
      rw [Finset.mem_Icc] at hNicc ⊢
      exact ⟨hNicc.1, Nat.le_floor hP⟩
    · exact harmonic_ceil_floor_le hypos
        (mul_nonneg hypos.le (Real.exp_pos W).le) le_rfl hW0
  have hstrip_hi : logEventProb y
        (fun N => y ^ alpha * Real.exp (-W) ≤ (N : ℝ))
      ≤ 12000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    apply hstrip_bound _
      (Finset.Icc ⌈y ^ alpha * Real.exp (-W)⌉₊ ⌊y ^ alpha⌋₊)
    · intro N hN hP
      obtain ⟨hNicc, -⟩ := by
        simpa only [logInterval, Finset.mem_filter] using hN
      rw [Finset.mem_Icc] at hNicc ⊢
      exact ⟨Nat.ceil_le.mpr hP, hNicc.2⟩
    · apply harmonic_ceil_floor_le
        (mul_pos (Real.rpow_pos_of_pos hypos alpha)
          (Real.exp_pos (-W)))
        (Real.rpow_nonneg hypos.le alpha) _ hW0
      have heq : (y ^ alpha * Real.exp (-W)) * Real.exp W
          = y ^ alpha := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      linarith [heq.le]
  have hmono : logEventProb y
        (fun N => ¬ ∃ n ∈ Iy x y, firstPassTime x N = n)
      ≤ logEventProb y (fun N =>
          ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x))
            ∨ ((N : ℝ) ≤ y * Real.exp W
              ∨ y ^ alpha * Real.exp (-W) ≤ (N : ℝ))) := by
    apply logEventProb_mono_on (y := y)
      (P := fun N =>
        ¬ ∃ n ∈ Iy x y, firstPassTime x N = n)
      (Q := fun N =>
        ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x))
          ∨ ((N : ℝ) ≤ y * Real.exp W
            ∨ y ^ alpha * Real.exp (-W) ≤ (N : ℝ)))
    intro N hN hnot
    by_cases hg : fpGoodTuple x (n₀ x) (syrValList N (n₀ x))
    · by_cases hloN : y * Real.exp W < (N : ℝ)
      · by_cases hhiN : (N : ℝ)
            < y ^ alpha * Real.exp (-W)
        · exfalso
          exact hnot (pass_time_mem_Iy_det hxexp hlogx
            hEbound hy hN hg hloN hhiN)
        · right
          right
          exact not_lt.mp hhiN
      · right
        left
        exact not_lt.mp hloN
    · left
      exact hg
  have hunion1 := logEventProb_union_le (y := y)
    (P := fun N =>
      ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
    (Q := fun N => (N : ℝ) ≤ y * Real.exp W
      ∨ y ^ alpha * Real.exp (-W) ≤ (N : ℝ))
  have hunion2 := logEventProb_union_le (y := y)
    (P := fun N => (N : ℝ) ≤ y * Real.exp W)
    (Q := fun N =>
      y ^ alpha * Real.exp (-W) ≤ (N : ℝ))
  linarith [hmono, hunion1, hunion2, hbad, hstrip_lo,
    hstrip_hi]

/-! ### Proposition 1.11 (1.20), Chunk 3a: Prop 5.2 event algebra (scratch_120c.lean, transplanted 2026-12-07) -/

/-! Chunk 3a of (1.20): Prop 5.2 deterministic event algebra.
Step-back equivalence, good-tuple prefix, affVal identification,
`Iy` bounds, orbit ratios, forward/backward `E'` characterisation,
eventual constants package, event iff + affVal iff + uniqueness. -/

/-- Step-back, forward: if `T_x(N) = k + m` then the stepped-back
point `Syr^[k] N` has first passage time `m` and the same passage
location. Purely deterministic. -/
lemma firstPassTime_iterate_add {x : ℝ} {N k m : ℕ}
    (h : firstPassTime x N = ((k + m : ℕ) : ℕ∞)) :
    firstPassTime x (Syr^[k] N) = m ∧
      passLoc x (Syr^[k] N) = passLoc x N := by
  obtain ⟨hle, hlt⟩ := firstPassTime_eq_nat_iff.mp h
  have hiter : ∀ j : ℕ, Syr^[k + j] N = Syr^[j] (Syr^[k] N) := by
    intro j
    rw [show k + j = j + k from Nat.add_comm k j,
      Function.iterate_add_apply]
  have hT : firstPassTime x (Syr^[k] N) = m := by
    rw [firstPassTime_eq_nat_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← hiter m]
      exact hle
    · rw [← hiter j]
      exact hlt (k + j) (by omega)
  refine ⟨hT, ?_⟩
  rw [passLoc_eq_of_firstPassTime hT, passLoc_eq_of_firstPassTime h,
    hiter m]

/-- Step-back, backward: if the orbit stays `> x` before step `k`
and `T_x(Syr^[k] N) = m`, then `T_x(N) = k + m` with the same
passage location. Purely deterministic. -/
lemma firstPassTime_of_iterate_add {x : ℝ} {N k m : ℕ}
    (hbefore : ∀ j < k, x < (Syr^[j] N : ℝ))
    (h : firstPassTime x (Syr^[k] N) = m) :
    firstPassTime x N = ((k + m : ℕ) : ℕ∞) ∧
      passLoc x N = passLoc x (Syr^[k] N) := by
  obtain ⟨hle, hlt⟩ := firstPassTime_eq_nat_iff.mp h
  have hiter : ∀ j : ℕ, Syr^[k + j] N = Syr^[j] (Syr^[k] N) := by
    intro j
    rw [show k + j = j + k from Nat.add_comm k j,
      Function.iterate_add_apply]
  have hT : firstPassTime x N = ((k + m : ℕ) : ℕ∞) := by
    rw [firstPassTime_eq_nat_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hiter m]
      exact hle
    · by_cases hjk : j < k
      · exact hbefore j hjk
      · obtain ⟨j', rfl⟩ : ∃ j', j = k + j' :=
          ⟨j - k, by omega⟩
        rw [hiter j']
        exact hlt j' (by omega)
  refine ⟨hT, ?_⟩
  rw [passLoc_eq_of_firstPassTime hT, passLoc_eq_of_firstPassTime h,
    hiter m]

/-- Goodness at horizon `n₀` restricts to any shorter horizon:
the length-`k` valuation tuple is a prefix of the length-`n₀` one. -/
lemma fpGoodTuple_syrValList_prefix {x : ℝ} {N k : ℕ}
    (hk : k ≤ n₀ x)
    (hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x))) :
    fpGoodTuple x k (syrValList N k) := by
  obtain ⟨-, hpos, hprefix⟩ := hgood
  have htake : syrValList N k = (syrValList N (n₀ x)).take k := by
    have h := syrValList_take N k (n₀ x - k)
    rwa [Nat.add_sub_cancel' hk] at h
  refine ⟨syrValList_length N k, fun j hj => ?_, fun j hj => ?_⟩
  · exact hpos j (List.mem_of_mem_take (htake ▸ hj))
  · have h := hprefix j (le_trans hj hk)
    have htakej : (syrValList N k).take j
        = (syrValList N (n₀ x)).take j := by
      rw [htake, List.take_take, Nat.min_eq_left hj]
    rwa [htakej]

/-- The affine value of the actual valuation tuple is the iterate. -/
lemma affVal_syrValList {N : ℕ} (hN : Odd N) (k : ℕ) :
    affVal (syrValList N k) N = (Syr^[k] N : ℚ) := by
  unfold affVal
  rw [syrValList_length]
  exact (syr_iterate_formula hN k).symm

/-- Conversely, a positive length-`k` tuple whose affine value is
the odd integer `M` must be the valuation tuple, and `M` is the
`k`-th iterate. -/
lemma syrValList_eq_and_iterate_eq_of_affVal {N M k : ℕ}
    {a : List ℕ} (hN : Odd N) (hlen : a.length = k)
    (hpos : ∀ j ∈ a, 1 ≤ j) (hM : Odd M)
    (haff : affVal a N = (M : ℚ)) :
    syrValList N k = a ∧ Syr^[k] N = M := by
  have h1 : syrValList N k = a :=
    syrValList_eq_of_affVal hN k a hlen hpos ⟨M, hM, haff⟩
  refine ⟨h1, ?_⟩
  have h2 := affVal_syrValList hN k
  rw [h1, haff] at h2
  exact_mod_cast h2.symm

/-- For `y ∈ {x^α, x^(α²)}` and `x ≥ 1`: `α log x ≤ log y ≤
α² log x` and `x ≤ y`. -/
lemma log_y_bounds {x y : ℝ} (hx1 : 1 ≤ x)
    (hy : y = x ^ alpha ∨ y = x ^ (alpha ^ 2)) :
    alpha * Real.log x ≤ Real.log y ∧
      Real.log y ≤ alpha ^ 2 * Real.log x ∧ x ≤ y := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxa : x ≤ x ^ alpha := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 alpha_gt_one.le
    rwa [Real.rpow_one] at h
  have hy_ge : x ^ alpha ≤ y := by
    rcases hy with rfl | rfl
    · exact le_rfl
    · apply Real.rpow_le_rpow_of_exponent_le hx1
      unfold alpha
      norm_num
  refine ⟨?_, ?_, le_trans hxa hy_ge⟩
  · rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
    · rw [Real.log_rpow hx0]
      apply mul_le_mul_of_nonneg_right _ hlogx
      unfold alpha
      norm_num
  · rcases hy with rfl | rfl
    · rw [Real.log_rpow hx0]
      apply mul_le_mul_of_nonneg_right _ hlogx
      unfold alpha
      norm_num
    · rw [Real.log_rpow hx0]

/-- Points of the log-interval are odd and `≥ x` (for `x ≥ 1`). -/
lemma logInterval_odd_and_ge {x y : ℝ} {N : ℕ} (hx1 : 1 ≤ x)
    (hy : y = x ^ alpha ∨ y = x ^ (alpha ^ 2))
    (hN : N ∈ logInterval y) : Odd N ∧ x ≤ (N : ℝ) := by
  obtain ⟨hNicc, hNodd⟩ := by
    simpa only [logInterval, Finset.mem_filter] using hN
  rw [Finset.mem_Icc] at hNicc
  have hypos : (0 : ℝ) < y :=
    lt_of_lt_of_le (by linarith : (0 : ℝ) < x)
      (log_y_bounds hx1 hy).2.2
  have hNge : y ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil y) (by exact_mod_cast hNicc.1)
  exact ⟨hNodd, le_trans (log_y_bounds hx1 hy).2.2 hNge⟩

/-- Window bounds: for large `x`, every `n ∈ Iy x y` satisfies
`m₀ x ≤ n ≤ n₀ x` and `m₀ x ≤ n - m₀ x` (plan §0 margins). -/
lemma mem_Iy_bounds :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ n ∈ Iy x y, m₀ x ≤ n ∧ n ≤ n₀ x ∧ m₀ x ≤ n - m₀ x := by
  obtain ⟨Xh, hXh⟩ := eventually_log_pow_bounds
  obtain ⟨T, hT⟩ := eventually_const_le_rpow 1000 (1 / 5 : ℝ)
    (by norm_num)
  refine ⟨max (max Xh (Real.exp 1000)) (Real.exp T),
    fun x hx y hy n hn => ?_⟩
  have hxh : Xh ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hxexp : Real.exp 1000 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxT : Real.exp T ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hlogx, -, -⟩ := hXh x hxh
  have hx0 : (0 : ℝ) < x :=
    lt_of_lt_of_le (Real.exp_pos 1000) hxexp
  have hx1 : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 1 ≤ x :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) hxexp
    linarith
  obtain ⟨hlogy_low, hlogy_high, hxy⟩ := log_y_bounds hx1 hy
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
  set L : ℝ := Real.log (4 / 3) with hLdef
  have hLge : (1 / 4 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 3 / 4 by norm_num)
    rw [hLdef, show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num,
      Real.log_inv]
    linarith
  have hLle : L ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 4 / 3 by norm_num)
    rw [hLdef]
    linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hE1000 : (Real.log x) ^ (4 / 5 : ℝ) ≤ Real.log x / 1000 := by
    have hlogT : T ≤ Real.log x := by
      rw [← Real.log_exp T]
      exact Real.log_le_log (Real.exp_pos T) hxT
    have h1000 : (1000 : ℝ) ≤ (Real.log x) ^ (1 / 5 : ℝ) :=
      hT _ hlogT
    have hEeq : (Real.log x) ^ (4 / 5 : ℝ)
        * (Real.log x) ^ (1 / 5 : ℝ) = Real.log x := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < Real.log x)]
      norm_num
    have hE0 : (0 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) :=
      Real.rpow_nonneg (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_left h1000 hE0, hEeq.le]
  rw [Iy, Finset.mem_Icc] at hn
  obtain ⟨hnlo, hnhi⟩ := hn
  have hnloR : Real.log (y / x) / L ≤ (n : ℝ) := by
    have h1 : Real.log (y / x) / L
        ≤ Real.log (y / x) / L + (Real.log x) ^ (4 / 5 : ℝ) := by
      have hE0 : (0 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) :=
        Real.rpow_nonneg (by linarith) _
      linarith
    exact le_trans h1 (le_trans (Nat.le_ceil _)
      (by exact_mod_cast hnlo))
  have hnhiR : (n : ℝ) ≤ Real.log (y ^ alpha / x) / L := by
    have h1 : (n : ℝ) ≤ Real.log (y ^ alpha / x) / L
        - (Real.log x) ^ (4 / 5 : ℝ) :=
      le_trans (by exact_mod_cast hnhi) (Nat.floor_le (by
        have hE0 : (0 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) :=
          Real.rpow_nonneg (by linarith) _
        have hlog : Real.log x / 500
            ≤ Real.log (y ^ alpha / x) := by
          rw [Real.log_div (Real.rpow_pos_of_pos hypos alpha).ne'
            hx0.ne', Real.log_rpow hypos]
          have h2 : alpha * (alpha * Real.log x)
              ≤ alpha * Real.log y :=
            mul_le_mul_of_nonneg_left hlogy_low (by
              have := alpha_gt_one
              linarith)
          have h3 : Real.log x / 500
              ≤ alpha ^ 2 * Real.log x - Real.log x := by
            unfold alpha
            nlinarith [hlogx]
          nlinarith [h2, h3]
        have hdiv : Real.log x / 1000
            ≤ Real.log (y ^ alpha / x) / L := by
          calc Real.log x / 1000
              ≤ (Real.log x / 500) / (1 / 3 : ℝ) := by
                linarith [hlogx]
            _ ≤ Real.log (y ^ alpha / x) / L :=
                div_le_div₀ (by linarith [hlog, hlogx]) hlog
                  hLpos hLle
        linarith [hdiv, hE1000]))
    have hE0 : (0 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) :=
      Real.rpow_nonneg (by linarith) _
    linarith
  have hlogyx : Real.log x / 1000 ≤ Real.log (y / x) := by
    rw [Real.log_div hypos.ne' hx0.ne']
    have ha : alpha - 1 = 1 / 1000 := by unfold alpha; norm_num
    nlinarith [hlogy_low, ha.le, hlogx]
  have hlogyax : Real.log (y ^ alpha / x)
      ≤ 4 / 1000 * Real.log x := by
    rw [Real.log_div (Real.rpow_pos_of_pos hypos alpha).ne'
      hx0.ne', Real.log_rpow hypos]
    have h1 : alpha * Real.log y
        ≤ alpha * (alpha ^ 2 * Real.log x) :=
      mul_le_mul_of_nonneg_left hlogy_high (by
        have := alpha_gt_one
        linarith)
    have h2 : (alpha ^ 3 - 1) * Real.log x
        ≤ 4 / 1000 * Real.log x := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold alpha
      norm_num
    nlinarith [h1, h2]
  have hn_ge : 3 * Real.log x / 1000 ≤ (n : ℝ) := by
    calc 3 * Real.log x / 1000
        = (Real.log x / 1000) / (1 / 3 : ℝ) := by ring
      _ ≤ Real.log (y / x) / L := by
          apply div_le_div₀ (by linarith [hlogyx, hlogx]) hlogyx
            hLpos hLle
      _ ≤ (n : ℝ) := hnloR
  have hm0_le : (m₀ x : ℝ) ≤ Real.log x / 100000 := by
    calc (m₀ x : ℝ) ≤ (alpha - 1) / 100 * Real.log x :=
          Nat.floor_le (by
            have ha : (0 : ℝ) ≤ alpha - 1 := by
              have := alpha_gt_one
              linarith
            positivity)
      _ = Real.log x / 100000 := by
          unfold alpha
          ring
  have h2m0 : 2 * m₀ x ≤ n := by
    have hcast : (2 * m₀ x : ℝ) ≤ (n : ℝ) := by
      linarith [hm0_le, hn_ge, hlogx]
    exact_mod_cast hcast
  have hn_le : (n : ℝ) ≤ 2 * Real.log x / 125 := by
    calc (n : ℝ) ≤ Real.log (y ^ alpha / x) / L := hnhiR
      _ ≤ (4 / 1000 * Real.log x) / (1 / 4 : ℝ) := by
          apply div_le_div₀ (by linarith [hlogx]) hlogyax
            (by norm_num) hLge
      _ = 2 * Real.log x / 125 := by ring
  have hn0ge : Real.log x / 7 - 1 ≤ (n₀ x : ℝ) := by
    have hfloor : Real.log x / (10 * Real.log 2) - 1
        ≤ (n₀ x : ℝ) := by
      have h := Nat.lt_floor_add_one
        (Real.log x / (10 * Real.log 2))
      unfold n₀
      linarith
    have hdiv : Real.log x / 7
        ≤ Real.log x / (10 * Real.log 2) := by
      apply div_le_div_of_nonneg_left (by linarith)
        (by positivity)
      linarith [Real.log_two_lt_d9]
    linarith
  have hn_n0 : n ≤ n₀ x := by
    have hcast : (n : ℝ) ≤ (n₀ x : ℝ) := by
      linarith [hn_le, hn0ge, hlogx]
    exact_mod_cast hcast
  exact ⟨by omega, hn_n0, by omega⟩

/-- Orbit ratios on the good event: for `i ≤ j ≤ n₀`, the earlier
iterate is within `exp(±4(log x)^(3/5)) · (4/3)^(j-i)` of the later
one (two applications of `orbit_track`). -/
lemma orbit_ratio {x : ℝ} {N i j : ℕ} (hxexp : Real.exp 1 ≤ x)
    (hxN : x ≤ (N : ℝ)) (hN : Odd N)
    (hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
    (hi : i ≤ n₀ x) (hj : j ≤ n₀ x) (hij : i ≤ j) :
    (Syr^[i] N : ℝ) ≤ Real.exp (4 * (Real.log x) ^ (3 / 5 : ℝ))
        * (4 / 3 : ℝ) ^ (j - i) * (Syr^[j] N : ℝ) ∧
      Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
          * (4 / 3 : ℝ) ^ (j - i) * (Syr^[j] N : ℝ)
        ≤ (Syr^[i] N : ℝ) := by
  obtain ⟨hi_lo, hi_hi⟩ := orbit_track hxexp hxN hN hgood hi
  obtain ⟨hj_lo, hj_hi⟩ := orbit_track hxexp hxN hN hgood hj
  set D : ℝ := (Real.log x) ^ (3 / 5 : ℝ) with hDdef
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hpow : (3 / 4 : ℝ) ^ i = (4 / 3 : ℝ) ^ (j - i) * (3 / 4 : ℝ) ^ j := by
    have hsplit : (3 / 4 : ℝ) ^ j
        = (3 / 4 : ℝ) ^ (j - i) * (3 / 4 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hij]
    rw [hsplit]
    have h1 : (4 / 3 : ℝ) ^ (j - i) * (3 / 4 : ℝ) ^ (j - i) = 1 := by
      rw [← mul_pow]
      norm_num
    calc (3 / 4 : ℝ) ^ i
        = ((4 / 3 : ℝ) ^ (j - i) * (3 / 4 : ℝ) ^ (j - i))
            * (3 / 4 : ℝ) ^ i := by rw [h1]; ring
      _ = (4 / 3 : ℝ) ^ (j - i)
            * ((3 / 4 : ℝ) ^ (j - i) * (3 / 4 : ℝ) ^ i) := by ring
  have hexp : Real.exp (4 * D)
      = Real.exp (2 * D) * Real.exp (2 * D) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp' : Real.exp (-4 * D)
      = Real.exp (-2 * D) * Real.exp (-2 * D) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (2 * D) * Real.exp (-2 * D) = 1 := by
    rw [← Real.exp_add]
    simp
  constructor
  · calc (Syr^[i] N : ℝ)
        ≤ Real.exp (2 * D) * (3 / 4 : ℝ) ^ i * N := hi_hi
      _ = Real.exp (2 * D) * (4 / 3 : ℝ) ^ (j - i)
            * ((3 / 4 : ℝ) ^ j * N) := by
          rw [hpow]
          ring
      _ ≤ Real.exp (4 * D) * (4 / 3 : ℝ) ^ (j - i)
            * (Syr^[j] N : ℝ) := by
          rw [hexp]
          have h3 : (3 / 4 : ℝ) ^ j * N
              ≤ Real.exp (2 * D) * (Syr^[j] N : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hj_lo
              (Real.exp_pos (2 * D)).le
            have heq : Real.exp (2 * D)
                * (Real.exp (-2 * D) * (3 / 4 : ℝ) ^ j * N)
                = (3 / 4 : ℝ) ^ j * N := by
              linear_combination
                ((3 / 4 : ℝ) ^ j * (N : ℝ)) * h2
            linarith [hmul, heq.le]
          have h4 : (0 : ℝ) ≤ Real.exp (2 * D)
              * (4 / 3 : ℝ) ^ (j - i) := by positivity
          have hmul := mul_le_mul_of_nonneg_left h3 h4
          linarith [hmul]
  · calc Real.exp (-4 * D) * (4 / 3 : ℝ) ^ (j - i)
          * (Syr^[j] N : ℝ)
        ≤ Real.exp (-4 * D) * (4 / 3 : ℝ) ^ (j - i)
            * (Real.exp (2 * D) * (3 / 4 : ℝ) ^ j * N) := by
          have h4 : (0 : ℝ) ≤ Real.exp (-4 * D)
              * (4 / 3 : ℝ) ^ (j - i) := by positivity
          exact mul_le_mul_of_nonneg_left hj_hi h4
      _ = Real.exp (-2 * D) * (3 / 4 : ℝ) ^ i * N := by
          rw [hexp', hpow]
          have h2' : Real.exp (-2 * D) * Real.exp (2 * D) = 1 := by
            rw [← Real.exp_add]
            simp
          linear_combination
            (Real.exp (-2 * D) * (4 / 3 : ℝ) ^ (j - i)
              * (3 / 4 : ℝ) ^ j * (N : ℝ)) * h2'
      _ ≤ (Syr^[i] N : ℝ) := hi_lo

/-- Forward step-back (Prop 5.2, (5.8) direction): on the good
event, if `T_x(N) = n` with `m₀ ≤ n ≤ n₀` and `Pass_x(N) ∈ E`,
then the stepped-back point `Syr^[n-m₀] N` lies in `E'`. The window
(5.10) comes from orbit ratios against `Syr^[n] N ≤ x` (upper) and
`Syr^[n-1] N > x` (lower), using `4(log x)^(3/5) + log(4/3) ≤
(log x)^(7/10)`. -/
lemma mem_E'_of_firstPassTime {x : ℝ} {N n : ℕ} {E : Finset ℕ}
    (hxexp : Real.exp 1 ≤ x) (hxN : x ≤ (N : ℝ)) (hN : Odd N)
    (hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
    (hm0n : m₀ x ≤ n) (hn0 : n ≤ n₀ x) (hm0pos : 1 ≤ m₀ x)
    (hG : 4 * (Real.log x) ^ (3 / 5 : ℝ) + Real.log (4 / 3)
      ≤ (Real.log x) ^ (7 / 10 : ℝ))
    (hT : firstPassTime x N = n) (hpass : passLoc x N ∈ E) :
    Syr^[n - m₀ x] N ∈ E' x E := by
  have hx0 : (0 : ℝ) < x :=
    lt_of_lt_of_le (Real.exp_pos 1) hxexp
  set k : ℕ := n - m₀ x with hkdef
  have hkn : k + m₀ x = n := Nat.sub_add_cancel hm0n
  have hk0 : k ≤ n₀ x := le_trans (Nat.sub_le n _) hn0
  obtain ⟨hTM, hpassM⟩ := firstPassTime_iterate_add
    (k := k) (m := m₀ x) (by rw [hkn]; exact hT)
  obtain ⟨hpass_le, hbefore⟩ := firstPassTime_eq_nat_iff.mp hT
  have hModd : Odd (Syr^[k] N) := syr_iterate_odd hN k
  have hDleG : 4 * (Real.log x) ^ (3 / 5 : ℝ)
      ≤ (Real.log x) ^ (7 / 10 : ℝ) := by
    have hL : (0 : ℝ) < Real.log (4 / 3) :=
      Real.log_pos (by norm_num)
    linarith
  -- Upper window bound.
  have hupper : (Syr^[k] N : ℝ)
      ≤ Real.exp ((Real.log x) ^ (7 / 10 : ℝ))
        * (4 / 3 : ℝ) ^ (m₀ x) * x := by
    have hratio := (orbit_ratio hxexp hxN hN hgood hk0 hn0
      (Nat.sub_le n _)).1
    rw [show n - k = m₀ x by omega] at hratio
    calc (Syr^[k] N : ℝ)
        ≤ Real.exp (4 * (Real.log x) ^ (3 / 5 : ℝ))
            * (4 / 3 : ℝ) ^ (m₀ x) * (Syr^[n] N : ℝ) := hratio
      _ ≤ Real.exp ((Real.log x) ^ (7 / 10 : ℝ))
            * (4 / 3 : ℝ) ^ (m₀ x) * x := by
          have h1 : Real.exp (4 * (Real.log x) ^ (3 / 5 : ℝ))
              ≤ Real.exp ((Real.log x) ^ (7 / 10 : ℝ)) :=
            Real.exp_le_exp.mpr hDleG
          have h2 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ (m₀ x) := by positivity
          have h3 : (0 : ℝ) ≤ (Syr^[n] N : ℝ) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 h2)
            hpass_le h3 (mul_nonneg (Real.exp_pos _).le h2)
  -- Lower window bound.
  have hlower : Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
        * (4 / 3 : ℝ) ^ (m₀ x) * x ≤ (Syr^[k] N : ℝ) := by
    have hk_le : k ≤ n - 1 := by omega
    have hratio := (orbit_ratio hxexp hxN hN hgood hk0
      (le_trans (Nat.sub_le n 1) hn0) hk_le).2
    rw [show n - 1 - k = m₀ x - 1 by omega] at hratio
    have hprev : x < (Syr^[n - 1] N : ℝ) :=
      hbefore (n - 1) (by omega)
    have hexp_le : Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
          * (4 / 3 : ℝ)
        ≤ Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ)) := by
      have h1 : Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
            * (4 / 3 : ℝ)
          = Real.exp (-(Real.log x) ^ (7 / 10 : ℝ)
              + Real.log (4 / 3)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [h1]
      apply Real.exp_le_exp.mpr
      linarith [hG]
    have hpow : (4 / 3 : ℝ) ^ (m₀ x)
        = (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ (m₀ x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm0pos]
      rw [pow_succ]
      ring
    calc Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
            * (4 / 3 : ℝ) ^ (m₀ x) * x
        = (Real.exp (-(Real.log x) ^ (7 / 10 : ℝ)) * (4 / 3 : ℝ))
            * ((4 / 3 : ℝ) ^ (m₀ x - 1) * x) := by
          rw [hpow]
          ring
      _ ≤ Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
            * ((4 / 3 : ℝ) ^ (m₀ x - 1) * (Syr^[n - 1] N : ℝ)) := by
          have h2 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ (m₀ x - 1) := by
            positivity
          have h3 := mul_le_mul_of_nonneg_left hprev.le h2
          have h4 : (0 : ℝ) ≤ Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
              * (4 / 3 : ℝ) := by positivity
          nlinarith [mul_le_mul hexp_le h3 (by positivity)
            (Real.exp_pos _).le]
      _ = Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
            * (4 / 3 : ℝ) ^ (m₀ x - 1) * (Syr^[n - 1] N : ℝ) := by
          ring
      _ ≤ (Syr^[k] N : ℝ) := hratio
  unfold E'
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hModd.pos, Nat.le_floor hupper⟩, hModd, hTM,
    hpassM ▸ hpass, hlower⟩

/-- Backward step-back (Prop 5.2, (5.8) direction): on the good
event, if the stepped-back point `Syr^[n-m₀] N` lies in `E'`, then
`T_x(N) = n` and `Pass_x(N) ∈ E`. The orbit stays `> x` before
step `n-m₀` by orbit ratios against the `E'` lower window, using
`(log x)^(7/10) + 4(log x)^(3/5) < m₀ log(4/3)` (plan flag A5:
true eventually since `m₀ ≍ log x`). -/
lemma firstPassTime_eq_of_mem_E' {x : ℝ} {N n : ℕ} {E : Finset ℕ}
    (hxexp : Real.exp 1 ≤ x) (hxN : x ≤ (N : ℝ)) (hN : Odd N)
    (hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x)))
    (hm0n : m₀ x ≤ n) (hn0 : n ≤ n₀ x)
    (hA5 : (Real.log x) ^ (7 / 10 : ℝ)
        + 4 * (Real.log x) ^ (3 / 5 : ℝ)
      < (m₀ x : ℝ) * Real.log (4 / 3))
    (hM : Syr^[n - m₀ x] N ∈ E' x E) :
    firstPassTime x N = n ∧ passLoc x N ∈ E := by
  have hx0 : (0 : ℝ) < x :=
    lt_of_lt_of_le (Real.exp_pos 1) hxexp
  set k : ℕ := n - m₀ x with hkdef
  have hkn : k + m₀ x = n := Nat.sub_add_cancel hm0n
  have hk0 : k ≤ n₀ x := le_trans (Nat.sub_le n _) hn0
  obtain ⟨-, -, hTM, hpassM, hlower⟩ := by
    simpa only [E', Finset.mem_filter, Finset.mem_Icc] using hM
  have hbefore : ∀ j < k, x < (Syr^[j] N : ℝ) := by
    intro j hjk
    have hratio := (orbit_ratio hxexp hxN hN hgood
      (le_trans hjk.le hk0) hk0 hjk.le).2
    have hpow1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (k - j) :=
      one_le_pow₀ (by norm_num)
    have hexp_pos : (0 : ℝ)
        < Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ)
            - (Real.log x) ^ (7 / 10 : ℝ)
            + (m₀ x : ℝ) * Real.log (4 / 3)) - 1 := by
      have h1 : (1 : ℝ) < Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ)
          - (Real.log x) ^ (7 / 10 : ℝ)
          + (m₀ x : ℝ) * Real.log (4 / 3)) := by
        rw [← Real.exp_zero]
        apply Real.exp_lt_exp.mpr
        linarith [hA5]
      linarith
    calc x < Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ)
              - (Real.log x) ^ (7 / 10 : ℝ)
              + (m₀ x : ℝ) * Real.log (4 / 3)) * x := by
          nlinarith [hexp_pos, hx0]
      _ = Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
            * (Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
              * (4 / 3 : ℝ) ^ (m₀ x) * x) := by
          rw [pow_eq_exp (by norm_num : (0 : ℝ) < 4 / 3) (m₀ x)]
          have hexp_eq : Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ)
                - (Real.log x) ^ (7 / 10 : ℝ)
                + (m₀ x : ℝ) * Real.log (4 / 3))
              = Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
                * Real.exp (-(Real.log x) ^ (7 / 10 : ℝ)
                  + (m₀ x : ℝ) * Real.log (4 / 3)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp_eq, Real.exp_add]
          ring
      _ ≤ Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
            * (Syr^[k] N : ℝ) :=
          mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le
      _ ≤ Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
            * (4 / 3 : ℝ) ^ (k - j) * (Syr^[k] N : ℝ) := by
          have h2 : (0 : ℝ) ≤ Real.exp (-4 * (Real.log x) ^ (3 / 5 : ℝ))
              * (Syr^[k] N : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hpow1 h2]
      _ ≤ (Syr^[j] N : ℝ) := hratio
  obtain ⟨hT, hpass⟩ := firstPassTime_of_iterate_add hbefore hTM
  rw [hkn] at hT
  exact ⟨hT, hpass ▸ hpassM⟩

/-- Eventual constants for step-back: `4(log x)^(3/5) + log(4/3) ≤
(log x)^(7/10)` (forward window) and `(log x)^(7/10) +
4(log x)^(3/5) < m₀ log(4/3)` (backward, plan flag A5 — the
crossover is at astronomically large `x`, but `X₀` is existential). -/
lemma eventually_stepback_bounds :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      Real.exp 1 ≤ x ∧ 1 ≤ m₀ x ∧
        4 * (Real.log x) ^ (3 / 5 : ℝ) + Real.log (4 / 3)
          ≤ (Real.log x) ^ (7 / 10 : ℝ) ∧
        (Real.log x) ^ (7 / 10 : ℝ)
            + 4 * (Real.log x) ^ (3 / 5 : ℝ)
          < (m₀ x : ℝ) * Real.log (4 / 3) := by
  obtain ⟨T1, hT1⟩ := eventually_const_le_rpow 5 (1 / 10 : ℝ)
    (by norm_num)
  obtain ⟨T2, hT2⟩ := eventually_const_le_rpow (10 ^ 6 : ℝ)
    (3 / 10 : ℝ) (by norm_num)
  refine ⟨max (Real.exp (10 ^ 6 : ℝ)) (max (Real.exp T1) (Real.exp T2)),
    fun x hx => ?_⟩
  have hx6 : Real.exp (10 ^ 6 : ℝ) ≤ x :=
    le_trans (le_max_left _ _) hx
  have hxT1 : Real.exp T1 ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hxT2 : Real.exp T2 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hlogx : (10 ^ 6 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp (10 ^ 6 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx6
  have hlogT1 : T1 ≤ Real.log x := by
    rw [← Real.log_exp T1]
    exact Real.log_le_log (Real.exp_pos T1) hxT1
  have hlogT2 : T2 ≤ Real.log x := by
    rw [← Real.log_exp T2]
    exact Real.log_le_log (Real.exp_pos T2) hxT2
  have hlogpos : (0 : ℝ) < Real.log x := by linarith
  set D : ℝ := (Real.log x) ^ (3 / 5 : ℝ) with hDdef
  set G : ℝ := (Real.log x) ^ (7 / 10 : ℝ) with hGdef
  have hD0 : (0 : ℝ) ≤ D := Real.rpow_nonneg hlogpos.le _
  have hD1 : (1 : ℝ) ≤ D :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have h5D : 5 * D ≤ G := by
    have h5 : (5 : ℝ) ≤ (Real.log x) ^ (1 / 10 : ℝ) := hT1 _ hlogT1
    calc 5 * D ≤ (Real.log x) ^ (1 / 10 : ℝ) * D :=
          mul_le_mul_of_nonneg_right h5 hD0
      _ = G := by
          rw [hDdef, hGdef, ← Real.rpow_add hlogpos]
          congr 1
          norm_num
  have hLle : Real.log (4 / 3) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  have hLge : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 3 / 4 by norm_num)
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hG_le : G ≤ Real.log x / 10 ^ 6 := by
    have h6 : (10 ^ 6 : ℝ) ≤ (Real.log x) ^ (3 / 10 : ℝ) :=
      hT2 _ hlogT2
    have hG0 : (0 : ℝ) ≤ G := Real.rpow_nonneg hlogpos.le _
    have hGeq : G * (Real.log x) ^ (3 / 10 : ℝ) = Real.log x := by
      rw [hGdef, ← Real.rpow_add hlogpos]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_left h6 hG0, hGeq.le]
  have hm0_ge : Real.log x / 100000 - 1 ≤ (m₀ x : ℝ) := by
    have h := Nat.lt_floor_add_one ((alpha - 1) / 100 * Real.log x)
    have heq : (alpha - 1) / 100 * Real.log x
        = Real.log x / 100000 := by
      unfold alpha
      ring
    unfold m₀
    linarith [h, heq.le, heq.ge]
  have hm0L : Real.log x / 400000 - 1 / 4
      ≤ (m₀ x : ℝ) * Real.log (4 / 3) := by
    have h := mul_le_mul hm0_ge hLge (by norm_num)
      (by positivity : (0 : ℝ) ≤ (m₀ x : ℝ))
    linarith [h]
  refine ⟨le_trans (Real.exp_le_exp.mpr (by norm_num)) hx6,
    by
      have hcast : (1 : ℝ) ≤ (m₀ x : ℝ) := by linarith [hm0_ge, hlogx]
      exact_mod_cast hcast,
    by linarith [h5D, hLle, hD1],
    by linarith [hG_le, h5D, hm0L, hlogx]⟩

/-- Prop 5.2 event equivalence (deterministic core of (5.8)): for
large `x`, on the good event, `Pass_x(N) ∈ E` with passage time in
`Iy` iff some stepped-back point `Syr^[n-m₀] N`, `n ∈ Iy`, lies in
`E'`. Constants independent of `E`, `y`, `N`. -/
lemma stepback_event_iff :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ (E : Finset ℕ) (N : ℕ), N ∈ logInterval y →
      fpGoodTuple x (n₀ x) (syrValList N (n₀ x)) →
      ((∃ n ∈ Iy x y, firstPassTime x N = n) ∧ passLoc x N ∈ E ↔
        ∃ n ∈ Iy x y, Syr^[n - m₀ x] N ∈ E' x E) := by
  obtain ⟨X1, hX1⟩ := mem_Iy_bounds
  obtain ⟨X2, hX2⟩ := eventually_stepback_bounds
  refine ⟨max X1 X2, fun x hx y hy E N hN hgood => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxexp, hm0pos, hG, hA5⟩ := hX2 x hx2
  have hx1' : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  obtain ⟨hNodd, hxN⟩ := logInterval_odd_and_ge hx1' hy hN
  constructor
  · rintro ⟨⟨n, hnIy, hT⟩, hpass⟩
    obtain ⟨hm0n, hn0, -⟩ := hX1 x hx1 y hy n hnIy
    exact ⟨n, hnIy, mem_E'_of_firstPassTime hxexp hxN hNodd hgood
      hm0n hn0 hm0pos hG hT hpass⟩
  · rintro ⟨n, hnIy, hM⟩
    obtain ⟨hm0n, hn0, -⟩ := hX1 x hx1 y hy n hnIy
    obtain ⟨hT, hpass⟩ := firstPassTime_eq_of_mem_E' hxexp hxN
      hNodd hgood hm0n hn0 hA5 hM
    exact ⟨⟨n, hnIy, hT⟩, hpass⟩

/-- AffVal form of the Prop 5.2 event equivalence: the stepped-back
event decomposes over good tuples `a` and `M ∈ E'` via
`affVal a N = M` (plan Step 4(iv)). This is the form summed in
Chunk 3b. -/
lemma stepback_affVal_iff :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ (E : Finset ℕ) (N : ℕ), N ∈ logInterval y →
      fpGoodTuple x (n₀ x) (syrValList N (n₀ x)) →
      ((∃ n ∈ Iy x y, firstPassTime x N = n) ∧ passLoc x N ∈ E ↔
        ∃ n ∈ Iy x y, ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
          ∃ M ∈ E' x E, affVal a N = (M : ℚ)) := by
  obtain ⟨X1, hX1⟩ := stepback_event_iff
  obtain ⟨X2, hX2⟩ := mem_Iy_bounds
  refine ⟨max (max X1 X2) (Real.exp 1), fun x hx y hy E N hN hgood => ?_⟩
  have hx1 : X1 ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx2 : X2 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1' : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  obtain ⟨hNodd, -⟩ := logInterval_odd_and_ge hx1' hy hN
  rw [hX1 x hx1 y hy E N hN hgood]
  constructor
  · rintro ⟨n, hnIy, hM⟩
    obtain ⟨-, hn0, -⟩ := hX2 x hx2 y hy n hnIy
    refine ⟨n, hnIy, syrValList N (n - m₀ x),
      fpGoodTuple_syrValList_prefix
        (le_trans (Nat.sub_le n _) hn0) hgood,
      Syr^[n - m₀ x] N, hM, affVal_syrValList hNodd _⟩
  · rintro ⟨n, hnIy, a, ha_good, M, hM, haff⟩
    obtain ⟨hlen, hpos, -⟩ := ha_good
    have hModd : Odd M := by
      have h := hM
      simp only [E', Finset.mem_filter, Finset.mem_Icc] at h
      exact h.2.1
    obtain ⟨-, hiter⟩ := syrValList_eq_and_iterate_eq_of_affVal
      hNodd hlen hpos hModd haff
    exact ⟨n, hnIy, hiter ▸ hM⟩

/-- Uniqueness of the stepped-back representation on the good
event: `(n, a, M)` with `n ∈ Iy`, `a` good, `M ∈ E'`,
`affVal a N = M` is unique. Gives disjointness of the summands in
Chunk 3b's probability assembly. -/
lemma stepback_unique :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ (E : Finset ℕ) (N : ℕ), N ∈ logInterval y →
      fpGoodTuple x (n₀ x) (syrValList N (n₀ x)) →
      ∀ (n n' : ℕ) (a a' : List ℕ) (M M' : ℕ),
        n ∈ Iy x y → fpGoodTuple x (n - m₀ x) a → M ∈ E' x E →
        affVal a N = (M : ℚ) →
        n' ∈ Iy x y → fpGoodTuple x (n' - m₀ x) a' → M' ∈ E' x E →
        affVal a' N = (M' : ℚ) →
        n = n' ∧ a = a' ∧ M = M' := by
  obtain ⟨X1, hX1⟩ := mem_Iy_bounds
  obtain ⟨X2, hX2⟩ := eventually_stepback_bounds
  refine ⟨max X1 X2, fun x hx y hy E N hN hgood
    n n' a a' M M' hnIy ha_good hM haff hnIy' ha'_good hM' haff' => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxexp, -, -, hA5⟩ := hX2 x hx2
  have hx1' : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  obtain ⟨hNodd, hxN⟩ := logInterval_odd_and_ge hx1' hy hN
  have key : ∀ (n : ℕ) (a : List ℕ) (M : ℕ),
      n ∈ Iy x y → fpGoodTuple x (n - m₀ x) a → M ∈ E' x E →
      affVal a N = (M : ℚ) →
      firstPassTime x N = n ∧ a = syrValList N (n - m₀ x) ∧
        M = Syr^[n - m₀ x] N := by
    intro n a M hnIy ha_good hM haff
    obtain ⟨hm0n, hn0, -⟩ := hX1 x hx1 y hy n hnIy
    obtain ⟨hlen, hpos, -⟩ := ha_good
    have hModd : Odd M := by
      have h := hM
      simp only [E', Finset.mem_filter, Finset.mem_Icc] at h
      exact h.2.1
    obtain ⟨hlist, hiter⟩ := syrValList_eq_and_iterate_eq_of_affVal
      hNodd hlen hpos hModd haff
    obtain ⟨hT, -⟩ := firstPassTime_eq_of_mem_E' hxexp hxN hNodd
      hgood hm0n hn0 hA5 (hiter ▸ hM)
    exact ⟨hT, hlist.symm, hiter.symm⟩
  obtain ⟨hT, ha, hMeq⟩ := key n a M hnIy ha_good hM haff
  obtain ⟨hT', ha', hMeq'⟩ := key n' a' M' hnIy' ha'_good hM' haff'
  have hnn : n = n' := by
    have h : (n : ℕ∞) = (n' : ℕ∞) := by rw [← hT, ← hT']
    exact_mod_cast h
  subst hnn
  exact ⟨rfl, by rw [ha, ha'], by rw [hMeq, hMeq']⟩

/-! ### Proposition 1.11 (1.20), Chunk 3b: Prop 5.2 assembly (scratch_120d.lean, transplanted 2026-12-07) -/

/-! Chunk 3b of (1.20): Prop 5.2 probability assembly (plan Step 4).
Pointwise counting: for good `N` the stepped-back representation is
unique, so the `(n, a, M)` sum counts `1[T_x(N) ∈ Iy ∧ Pass_x(N) ∈ E]`;
for bad `N` the overcount is at most `#Iy`. Errors: `T_x ∉ Iy`
(`pass_time_mem_Iy`, `log^(-1/5)`) and bad good-event
(`good_event_compl_log`, `log^(-10)`, times `#Iy ≪ log x`). -/

/-- Per-`n` summand of Prop 5.2 equals the log-uniform expectation of
the indicator that a stepped-back representation at this `n` exists.
The `∑'` over tuples has finite support: a contributing tuple must be
`syrValList N (n - m₀ x)` for some `N ∈ logInterval y`. -/
lemma tsum_affVal_eq_count {x y : ℝ} (E : Finset ℕ) (n : ℕ) :
    (∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
        ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
      else 0))
      = ∑ N ∈ logInterval y, logProb (logInterval y) N *
          (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
              ∃ M ∈ E' x E, affVal a N = (M : ℚ) then 1 else 0) := by
  set k := n - m₀ x with hk
  set S : Finset (List ℕ) :=
    (logInterval y).image (fun N => syrValList N k) with hS
  have hodd_of_mem_E' : ∀ M ∈ E' x E, Odd M := by
    intro M hM
    simp only [E', Finset.mem_filter, Finset.mem_Icc] at hM
    exact hM.2.1
  have hodd_of_mem_I : ∀ N ∈ logInterval y, Odd N := by
    intro N hN
    simp only [logInterval, Finset.mem_filter, Finset.mem_Icc] at hN
    exact hN.2
  -- Finite support of the tuple sum.
  have hsupp : ∀ a : List ℕ, a ∉ S →
      (if fpGoodTuple x k a then
        ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
      else 0) = 0 := by
    intro a ha
    by_cases hgood : fpGoodTuple x k a
    · rw [ite_eq_left hgood]
      apply Finset.sum_eq_zero
      intro M hM
      unfold logEventProb
      apply Finset.sum_eq_zero
      intro N hN
      by_cases haff : affVal a N = (M : ℚ)
      · exfalso
        apply ha
        obtain ⟨hlen, hpos, -⟩ := hgood
        obtain ⟨hlist, -⟩ := syrValList_eq_and_iterate_eq_of_affVal
          (hodd_of_mem_I N hN) hlen hpos (hodd_of_mem_E' M hM) haff
        rw [hS]
        exact Finset.mem_image.mpr ⟨N, hN, hlist⟩
      · simp [haff]
    · exact ite_eq_right hgood
  rw [tsum_eq_sum hsupp]
  -- Expand each term as a double finite sum over `M`, `N`.
  have hexpand : ∀ a : List ℕ,
      (if fpGoodTuple x k a then
        ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
      else 0)
      = ∑ N ∈ logInterval y,
          (if fpGoodTuple x k a then
            ∑ M ∈ E' x E,
              (if affVal a N = (M : ℚ) then logProb (logInterval y) N
               else 0)
          else 0) := by
    intro a
    by_cases hgood : fpGoodTuple x k a
    · rw [ite_eq_left hgood]
      simp only [logEventProb]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro N _
      rw [ite_eq_left hgood]
      apply Finset.sum_congr rfl
      intro M _
      by_cases h : affVal a N = (M : ℚ) <;> simp [h]
    · rw [ite_eq_right hgood]
      exact (Finset.sum_eq_zero (fun N _ => ite_eq_right hgood)).symm
  rw [Finset.sum_congr rfl (fun a _ => hexpand a), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N hN
  by_cases hex : ∃ a : List ℕ, fpGoodTuple x k a ∧
      ∃ M ∈ E' x E, affVal a N = (M : ℚ)
  · rw [ite_eq_left hex, mul_one]
    obtain ⟨a₀, ha0good, M₀, hM₀, haff0⟩ := hex
    have hlen0 := ha0good.1
    have hpos0 := ha0good.2.1
    have ha0eq : a₀ = syrValList N k := by
      obtain ⟨hlist, -⟩ := syrValList_eq_and_iterate_eq_of_affVal
        (hodd_of_mem_I N hN) hlen0 hpos0 (hodd_of_mem_E' M₀ hM₀) haff0
      exact hlist.symm
    have ha0S : a₀ ∈ S := by
      rw [hS, ha0eq]
      exact Finset.mem_image.mpr ⟨N, hN, rfl⟩
    refine (Finset.sum_eq_single a₀ ?_ ?_).trans ?_
    · intro a _ haa₀
      by_cases hgood : fpGoodTuple x k a
      · rw [ite_eq_left hgood]
        apply Finset.sum_eq_zero
        intro M hM
        by_cases haff : affVal a N = (M : ℚ)
        · exfalso
          apply haa₀
          obtain ⟨hlen, hpos, -⟩ := hgood
          obtain ⟨hlist, -⟩ := syrValList_eq_and_iterate_eq_of_affVal
            (hodd_of_mem_I N hN) hlen hpos (hodd_of_mem_E' M hM) haff
          rw [ha0eq, ← hlist]
        · simp [haff]
      · exact ite_eq_right hgood
    · intro h
      exact absurd ha0S h
    · rw [ite_eq_left ha0good]
      refine (Finset.sum_eq_single M₀ ?_ ?_).trans ?_
      · intro M _ hMM₀
        by_cases haff : affVal a₀ N = (M : ℚ)
        · exfalso
          apply hMM₀
          have : (M₀ : ℚ) = (M : ℚ) := by rw [← haff0, haff]
          exact_mod_cast this.symm
        · simp [haff]
      · intro h
        exact absurd hM₀ h
      · simp [haff0]
  · rw [ite_eq_right hex, mul_zero]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hgood : fpGoodTuple x k a
    · rw [ite_eq_left hgood]
      apply Finset.sum_eq_zero
      intro M hM
      by_cases haff : affVal a N = (M : ℚ)
      · exact absurd ⟨a, hgood, M, hM, haff⟩ hex
      · simp [haff]
    · exact ite_eq_right hgood


/-- On the good event, the stepped-back count over `n ∈ Iy` is exactly
the indicator of `T_x(N) ∈ Iy ∧ Pass_x(N) ∈ E` (existence from
`stepback_affVal_iff`, disjointness from `stepback_unique`). -/
lemma count_eq_indicator_of_good :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ (E : Finset ℕ) (N : ℕ), N ∈ logInterval y →
      fpGoodTuple x (n₀ x) (syrValList N (n₀ x)) →
      (∑ n ∈ Iy x y,
          (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
              ∃ M ∈ E' x E, affVal a N = (M : ℚ) then (1 : ℝ) else 0))
        = (if (∃ n ∈ Iy x y, firstPassTime x N = n) ∧
              passLoc x N ∈ E then (1 : ℝ) else 0) := by
  obtain ⟨X1, hX1⟩ := stepback_affVal_iff
  obtain ⟨X2, hX2⟩ := stepback_unique
  refine ⟨max X1 X2, fun x hx y hy E N hN hgood => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) hx
  have hiff := hX1 x hx1 y hy E N hN hgood
  by_cases h : (∃ n ∈ Iy x y, firstPassTime x N = n) ∧
      passLoc x N ∈ E
  · rw [ite_eq_left h]
    obtain ⟨n1, hn1, a1, ha1, M1, hM1, haff1⟩ := hiff.mp h
    refine (Finset.sum_eq_single n1 ?_ ?_).trans ?_
    · intro n2 hn2 hn2n1
      apply ite_eq_right
      rintro ⟨a2, ha2, M2, hM2, haff2⟩
      exact hn2n1 ((hX2 x hx2 y hy E N hN hgood n2 n1 a2 a1 M2 M1
        hn2 ha2 hM2 haff2 hn1 ha1 hM1 haff1).1)
    · intro hcon
      exact absurd hn1 hcon
    · exact ite_eq_left ⟨a1, ha1, M1, hM1, haff1⟩
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro n hn
    apply ite_eq_right
    rintro ⟨a, ha, M, hM, haff⟩
    exact h (hiff.mpr ⟨n, hn, a, ha, M, hM, haff⟩)


/-- The stepped-back count is between `0` and `#Iy` for every `N`
(each `n` contributes at most one representation). -/
lemma count_nonneg_le_card {x y : ℝ} (E : Finset ℕ) (N : ℕ) :
    0 ≤ (∑ n ∈ Iy x y,
        (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
            ∃ M ∈ E' x E, affVal a N = (M : ℚ) then (1 : ℝ) else 0))
      ∧ (∑ n ∈ Iy x y,
        (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
            ∃ M ∈ E' x E, affVal a N = (M : ℚ) then (1 : ℝ) else 0))
        ≤ (Iy x y).card := by
  constructor
  · apply Finset.sum_nonneg
    intro n _
    split_ifs <;> norm_num
  · calc (∑ n ∈ Iy x y,
          (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
              ∃ M ∈ E' x E, affVal a N = (M : ℚ) then (1 : ℝ) else 0))
        ≤ ∑ _n ∈ Iy x y, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          split_ifs <;> norm_num
      _ = (Iy x y).card := by simp


/-- Pointwise error bound: pass indicator vs stepped-back count.
Good `N`: error only if `T_x(N) ∉ Iy`. Bad `N`: overcount at most
`1 + #Iy`. -/
lemma pointwise_error_le :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ (E : Finset ℕ) (N : ℕ), N ∈ logInterval y →
      |(if passLoc x N ∈ E then (1 : ℝ) else 0)
        - (∑ n ∈ Iy x y,
            (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
                ∃ M ∈ E' x E, affVal a N = (M : ℚ)
              then (1 : ℝ) else 0))|
        ≤ (if ¬ ∃ n ∈ Iy x y, firstPassTime x N = n then (1 : ℝ) else 0)
          + (1 + (Iy x y).card)
            * (if ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x))
                then (1 : ℝ) else 0) := by
  obtain ⟨X0, hX0⟩ := count_eq_indicator_of_good
  refine ⟨X0, fun x hx y hy E N hN => ?_⟩
  by_cases hgood : fpGoodTuple x (n₀ x) (syrValList N (n₀ x))
  · rw [hX0 x hx y hy E N hN hgood]
    by_cases hpass : passLoc x N ∈ E <;>
      by_cases hT : ∃ n ∈ Iy x y, firstPassTime x N = n <;>
      simp [hpass, hT, hgood]
  · have hcount := count_nonneg_le_card (x := x) (y := y) E N
    have hpass01 : (0 : ℝ)
        ≤ (if passLoc x N ∈ E then (1 : ℝ) else 0)
        ∧ (if passLoc x N ∈ E then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hTnn : (0 : ℝ)
        ≤ (if ¬ ∃ n ∈ Iy x y, firstPassTime x N = n
            then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    rw [ite_eq_left hgood, mul_one]
    have hcardnn : (0 : ℝ) ≤ (Iy x y).card := by positivity
    have habs : |(if passLoc x N ∈ E then (1 : ℝ) else 0)
        - (∑ n ∈ Iy x y,
            (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
                ∃ M ∈ E' x E, affVal a N = (M : ℚ)
              then (1 : ℝ) else 0))|
        ≤ 1 + (Iy x y).card := by
      apply abs_le.mpr
      constructor <;>
        linarith [hcount.1, hcount.2, hpass01.1, hpass01.2, hcardnn]
    linarith [habs, hTnn]


/-- Event probability as expectation of the indicator. -/
lemma logEventProb_eq_sum_indicator {y : ℝ} (P : ℕ → Prop) :
    logEventProb y P
      = ∑ N ∈ logInterval y, logProb (logInterval y) N
          * (if P N then (1 : ℝ) else 0) := by
  unfold logEventProb
  apply Finset.sum_congr rfl
  intro N _
  by_cases h : P N <;> simp [h]

lemma logEventProb_nonneg' {y : ℝ} (P : ℕ → Prop) :
    0 ≤ logEventProb y P := by
  rw [logEventProb_eq_sum_indicator]
  apply Finset.sum_nonneg
  intro N _
  apply mul_nonneg (logProb_nonneg _ _)
  split_ifs <;> norm_num

/-- `#Iy ≤ log x` up to constants: `1 + #Iy ≤ 2 log x` for large `x`
(since `Iy ⊆ [0, n₀]` and `n₀ ≤ log x`). -/
lemma card_Iy_le :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      (2 : ℝ) ≤ Real.log x
        ∧ 1 + ((Iy x y).card : ℝ) ≤ 2 * Real.log x := by
  obtain ⟨Xm, hXm⟩ := mem_Iy_bounds
  refine ⟨max Xm (Real.exp 2), fun x hx y hy => ?_⟩
  have hxm : Xm ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx : (2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hxexp
    rwa [Real.log_exp] at h
  have hcard : (Iy x y).card ≤ n₀ x + 1 := by
    calc (Iy x y).card ≤ (Finset.range (n₀ x + 1)).card := by
          apply Finset.card_le_card
          intro n hn
          rw [Finset.mem_range]
          have := (hXm x hxm y hy n hn).2.1
          omega
      _ = n₀ x + 1 := Finset.card_range _
  have hn0le : (n₀ x : ℝ) ≤ Real.log x := by
    unfold n₀
    refine le_trans (Nat.floor_le ?_) ?_
    · exact div_nonneg (by linarith)
        (by positivity : (0 : ℝ) ≤ 10 * Real.log 2)
    · apply div_le_self (by linarith)
      have h := Real.log_two_gt_d9
      linarith
  have hcardcast : ((Iy x y).card : ℝ) ≤ (n₀ x : ℝ) + 1 := by
    exact_mod_cast hcard
  exact ⟨hlogx, by linarith⟩


/-- **Proposition 5.2** (event form (5.8)): `P(Pass_x(N_y) ∈ E)` is
approximated by the stepped-back sum over `n ∈ Iy`, good tuples `a`,
and `M ∈ E'`, with error `O((log x)^(-1/10))`, uniformly in `E` and
in `y ∈ {x^alpha, x^(alpha^2)}`. -/
theorem prop_5_2 :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ E : Finset ℕ, E ⊆ Finset.range (⌊x⌋₊ + 2) →
      |logEventProb y (fun N => passLoc x N ∈ E)
        - ∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E,
                logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0)|
        ≤ C * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
  obtain ⟨Cp, Xp, hCp, hpassbound⟩ := pass_time_mem_Iy
  obtain ⟨Cg, Xg, hCg, hgoodbound⟩ := good_event_compl_log
  obtain ⟨Xpw, hpw⟩ := pointwise_error_le
  obtain ⟨Xcard, hcard⟩ := card_Iy_le
  refine ⟨Cp + 2 * Cg, max (max Xp Xg) (max Xpw Xcard),
    by linarith, fun x hx y hy E _hE => ?_⟩
  have hxp : Xp ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hxg : Xg ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxpw : Xpw ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hxcard : Xcard ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hTbound := hpassbound x hxp y hy
  have hbadbound := hgoodbound x hxg y hy (n₀ x) le_rfl
  obtain ⟨hlogx, hcardle⟩ := hcard x hxcard y hy
  have hlogpos : (0 : ℝ) < Real.log x := by linarith
  -- RHS as expectation of the count.
  have hRHS : (∑ n ∈ Iy x y, ∑' a : List ℕ,
        (if fpGoodTuple x (n - m₀ x) a then
          ∑ M ∈ E' x E,
            logEventProb y (fun N => affVal a N = (M : ℚ))
        else 0))
      = ∑ N ∈ logInterval y, logProb (logInterval y) N
          * (∑ n ∈ Iy x y,
              (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
                  ∃ M ∈ E' x E, affVal a N = (M : ℚ)
                then (1 : ℝ) else 0)) := by
    rw [Finset.sum_congr rfl
      (fun n _ => tsum_affVal_eq_count (x := x) (y := y) E n),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro N _
    rw [Finset.mul_sum]
  have hLHS : logEventProb y (fun N => passLoc x N ∈ E)
      = ∑ N ∈ logInterval y, logProb (logInterval y) N
          * (if passLoc x N ∈ E then (1 : ℝ) else 0) := by
    rw [logEventProb_eq_sum_indicator]
    apply Finset.sum_congr rfl
    intro N _
    by_cases h : passLoc x N ∈ E <;> simp [h]
  have hrpow1 : (Real.log x) ^ (-(1 / 5 : ℝ))
      ≤ (Real.log x) ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hrpow2 : (Real.log x) ^ (-9 : ℝ)
      ≤ (Real.log x) ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmul : Real.log x * (Real.log x) ^ (-10 : ℝ)
      = (Real.log x) ^ (-9 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlogpos]
    norm_num
  calc |logEventProb y (fun N => passLoc x N ∈ E)
        - ∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E,
                logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0)|
      = |∑ N ∈ logInterval y, logProb (logInterval y) N
          * ((if passLoc x N ∈ E then (1 : ℝ) else 0)
            - ∑ n ∈ Iy x y,
                (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
                    ∃ M ∈ E' x E, affVal a N = (M : ℚ)
                  then (1 : ℝ) else 0))| := by
        rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro N _
        ring
    _ ≤ ∑ N ∈ logInterval y, logProb (logInterval y) N
          * |(if passLoc x N ∈ E then (1 : ℝ) else 0)
            - ∑ n ∈ Iy x y,
                (if ∃ a : List ℕ, fpGoodTuple x (n - m₀ x) a ∧
                    ∃ M ∈ E' x E, affVal a N = (M : ℚ)
                  then (1 : ℝ) else 0)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        apply Finset.sum_le_sum
        intro N _
        rw [abs_mul, abs_of_nonneg (logProb_nonneg _ _)]
    _ ≤ ∑ N ∈ logInterval y, logProb (logInterval y) N
          * ((if ¬ ∃ n ∈ Iy x y, firstPassTime x N = n
                then (1 : ℝ) else 0)
            + (1 + (Iy x y).card)
              * (if ¬ fpGoodTuple x (n₀ x) (syrValList N (n₀ x))
                  then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro N hN
        exact mul_le_mul_of_nonneg_left
          (hpw x hxpw y hy E N hN) (logProb_nonneg _ _)
    _ = logEventProb y
            (fun N => ¬ ∃ n ∈ Iy x y, firstPassTime x N = n)
          + (1 + (Iy x y).card)
            * logEventProb y
              (fun N => ¬ fpGoodTuple x (n₀ x)
                (syrValList N (n₀ x))) := by
        rw [logEventProb_eq_sum_indicator,
          logEventProb_eq_sum_indicator, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro N _
        ring
    _ ≤ Cp * (Real.log x) ^ (-(1 / 5 : ℝ))
          + (2 * Real.log x) * (Cg * (Real.log x) ^ (-10 : ℝ)) := by
        apply add_le_add hTbound
        exact mul_le_mul hcardle hbadbound
          (logEventProb_nonneg' _) (by linarith)
    _ ≤ Cp * (Real.log x) ^ (-(1 / 10 : ℝ))
          + 2 * Cg * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
        apply add_le_add
          (mul_le_mul_of_nonneg_left hrpow1 hCp.le)
        calc (2 * Real.log x) * (Cg * (Real.log x) ^ (-10 : ℝ))
            = 2 * Cg * (Real.log x) ^ (-9 : ℝ) := by
              rw [← hmul]; ring
          _ ≤ 2 * Cg * (Real.log x) ^ (-(1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow2 (by linarith)
    _ = (Cp + 2 * Cg) * (Real.log x) ^ (-(1 / 10 : ℝ)) := by ring

/-! ### Proposition 1.11 (1.20), Chunk 4: Aff evaluation and reversal (scratch_120e.lean, transplanted 2026-12-07) -/

/-! Chunk 4 of (1.20): Aff evaluation (5.18)-(5.19) + reversal lemma.
Plan: ~/workspace/prop120-plan.md Step 5. Numeric orientation test
(python, k=1,2,3): reversal identity exact; congruence iff
3^k ∣ 2^a.sum*M - offsetNum a; N* odd automatic. -/

/-- For `t ≥ 1/2`, `|log t| ≤ 2 |t - 1|`. -/
lemma abs_log_le_two_abs_sub_one {t : ℝ} (ht : 1 / 2 ≤ t) :
    |Real.log t| ≤ 2 * |t - 1| := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hup : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlow : -(2 * |t - 1|) ≤ Real.log t := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    rw [Real.log_inv] at h
    have hinv : t⁻¹ - 1 ≤ 2 * |t - 1| := by
      rw [show t⁻¹ - 1 = (1 - t) / t by field_simp]
      rcases le_total t 1 with ht1 | ht1
      · rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
        rw [div_le_iff₀ ht0]
        nlinarith
      · have : (1 - t) / t ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg <;> linarith
        have := abs_nonneg (t - 1); linarith
    linarith
  rw [abs_le]
  constructor
  · linarith
  · calc Real.log t ≤ t - 1 := hup
      _ ≤ |t - 1| := le_abs_self _
      _ ≤ 2 * |t - 1| := by
          have := abs_nonneg (t - 1); linarith

/-- Two-sided harmonic bound: `|Σ_{[A,B]} 1/k - log (B/A)| ≤ 1/A`. -/
lemma harmonic_Icc_abs_sub_log_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    |∑ k ∈ Finset.Icc A B, (1 : ℝ) / k - Real.log (B / A)| ≤ 1 / A := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hterm : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k : ℝ) + 1) - Real.log k ≤ (1 : ℝ) / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < ((k : ℝ) + 1) / k by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt hk0)] at h
    have h2 : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
    rw [h2] at h
    linarith
  have hIcc : Finset.Icc A B = Finset.Ico A (B + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hle : ∑ k ∈ Finset.Ico A (B + 1),
        (Real.log ((k : ℝ) + 1) - Real.log k)
      ≤ ∑ k ∈ Finset.Icc A B, (1 : ℝ) / k := by
    rw [hIcc]
    exact Finset.sum_le_sum fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hterm k (by omega)
  have htele : ∑ k ∈ Finset.Ico A (B + 1),
        (Real.log ((k : ℝ) + 1) - Real.log k)
      = Real.log ((B : ℝ) + 1) - Real.log A := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub
      (fun i : ℕ => Real.log (((A + i : ℕ)) : ℝ)) (B + 1 - A)
    rw [show A + (B + 1 - A) = B + 1 by omega] at h
    have hsum : (∑ k ∈ Finset.range (B + 1 - A),
          (Real.log (((A + k : ℕ) : ℝ) + 1) - Real.log ((A + k : ℕ) : ℝ)))
        = ∑ i ∈ Finset.range (B + 1 - A),
          (Real.log ((A + (i + 1) : ℕ) : ℝ) - Real.log ((A + i : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by push_cast; ring_nf
    rw [hsum, h]
    push_cast
    ring_nf
  have hlogle : Real.log (B / A) ≤ Real.log ((B : ℝ) + 1) - Real.log A := by
    rw [Real.log_div (ne_of_gt hB0) (ne_of_gt hA0)]
    have := Real.log_le_log hB0 (show (B : ℝ) ≤ B + 1 by linarith)
    linarith
  have hup := harmonic_Icc_le hA hAB
  rw [abs_le]
  constructor <;> linarith [hle, htele.le, hlogle, hup,
    show (0 : ℝ) ≤ 1 / A by positivity]

/-- Even part of `[A, B]` is half the harmonic sum over the halved range. -/
lemma even_Icc_sum (A B : ℕ) :
    ∑ k ∈ (Finset.Icc A B).filter Even, (1 : ℝ) / k
      = (1 / 2) * ∑ j ∈ Finset.Icc ((A + 1) / 2) (B / 2), (1 : ℝ) / j := by
  have himg : (Finset.Icc ((A + 1) / 2) (B / 2)).image (fun j => 2 * j)
      = (Finset.Icc A B).filter Even := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
    · rintro ⟨⟨hk1, hk2⟩, hke⟩
      obtain ⟨j, hj⟩ := hke
      exact ⟨j, ⟨by omega, by omega⟩, by omega⟩
  rw [← himg, Finset.sum_image]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      push_cast
      rw [div_mul_div_comm, one_mul]
  · intro x _ y _ h
    dsimp only at h
    omega

/-- If `(u/v) / y^(alpha-1)` lies in `[1-δ, 1]` with `δ ≤ 1/2`, then
`log (u/v)` is within `2δ` of `(alpha-1) log y`. -/
lemma abs_log_ratio_sub_le {y u v δ : ℝ} (hy : 0 < y) (hu : 0 < u)
    (hv : 0 < v) (hδ : δ ≤ 1 / 2)
    (ht1 : (u / v) / y ^ (alpha - 1) ≤ 1)
    (ht2 : 1 - δ ≤ (u / v) / y ^ (alpha - 1)) :
    |Real.log (u / v) - (alpha - 1) * Real.log y| ≤ 2 * δ := by
  have hp0 : (0 : ℝ) < y ^ (alpha - 1) := Real.rpow_pos_of_pos hy _
  have hid : Real.log (u / v) - (alpha - 1) * Real.log y
      = Real.log ((u / v) / y ^ (alpha - 1)) := by
    rw [Real.log_div (div_ne_zero (ne_of_gt hu) (ne_of_gt hv))
      (ne_of_gt hp0), Real.log_rpow hy]
  rw [hid]
  refine le_trans (abs_log_le_two_abs_sub_one (by linarith)) ?_
  rw [abs_of_nonpos (by linarith :
    (u / v) / y ^ (alpha - 1) - 1 ≤ 0)]
  linarith

/-- Endpoint bounds: `⌈y⌉₊ ∈ [y, y+1]`, `⌊y^alpha⌋₊ ∈ [y·y^(alpha-1)-1, y·y^(alpha-1)]`. -/
lemma ceil_floor_bounds {y : ℝ} (hy : 100 ≤ y) :
    y ≤ (⌈y⌉₊ : ℝ) ∧ (⌈y⌉₊ : ℝ) ≤ y + 1 ∧
      y * y ^ (alpha - 1) - 1 ≤ (⌊y ^ alpha⌋₊ : ℝ) ∧
      (⌊y ^ alpha⌋₊ : ℝ) ≤ y * y ^ (alpha - 1) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hya : y ^ alpha = y * y ^ (alpha - 1) := by
    conv_lhs => rw [show alpha = 1 + (alpha - 1) by ring]
    rw [Real.rpow_add hy0, Real.rpow_one]
  refine ⟨Nat.le_ceil y, ?_, ?_, ?_⟩
  · have h := Nat.ceil_lt_add_one hy0.le
    linarith
  · have h := Nat.lt_floor_add_one (y ^ alpha)
    linarith
  · have h := Nat.floor_le (Real.rpow_nonneg hy0.le alpha)
    linarith

/-- Halved endpoint bounds for `(⌈y⌉₊+1)/2` and `⌊y^alpha⌋₊/2`. -/
lemma halved_bounds {y : ℝ} (hy : 100 ≤ y) :
    y / 2 ≤ (((⌈y⌉₊ + 1) / 2 : ℕ) : ℝ) ∧
      (((⌈y⌉₊ + 1) / 2 : ℕ) : ℝ) ≤ (y + 2) / 2 ∧
      (y * y ^ (alpha - 1) - 2) / 2 ≤ ((⌊y ^ alpha⌋₊ / 2 : ℕ) : ℝ) ∧
      ((⌊y ^ alpha⌋₊ / 2 : ℕ) : ℝ) ≤ y * y ^ (alpha - 1) / 2 := by
  obtain ⟨hA1, hA2, hB1, hB2⟩ := ceil_floor_bounds hy
  set A : ℕ := ⌈y⌉₊ with hAdef
  set B : ℕ := ⌊y ^ alpha⌋₊ with hBdef
  have h1 : A ≤ 2 * ((A + 1) / 2) := by omega
  have h2 : 2 * ((A + 1) / 2) ≤ A + 1 := by omega
  have h3 : B ≤ 2 * (B / 2) + 1 := by omega
  have h4 : 2 * (B / 2) ≤ B := by omega
  have h1' : (A : ℝ) ≤ 2 * (((A + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : 2 * (((A + 1) / 2 : ℕ) : ℝ) ≤ (A : ℝ) + 1 := by
    exact_mod_cast h2
  have h3' : (B : ℝ) ≤ 2 * ((B / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast h3
  have h4' : 2 * ((B / 2 : ℕ) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Full-range log ratio: `log (⌊y^alpha⌋₊/⌈y⌉₊)` within `4/y` of `(alpha-1) log y`. -/
lemma log_ratio_full_le {y : ℝ} (hy : 100 ≤ y)
    (hp3 : 3 ≤ y ^ (alpha - 1)) :
    |Real.log ((⌊y ^ alpha⌋₊ : ℝ) / (⌈y⌉₊ : ℝ))
      - (alpha - 1) * Real.log y| ≤ 4 / y := by
  obtain ⟨hA1, hA2, hB1, hB2⟩ := ceil_floor_bounds hy
  set A : ℕ := ⌈y⌉₊ with hAdef
  set B : ℕ := ⌊y ^ alpha⌋₊ with hBdef
  set p : ℝ := y ^ (alpha - 1) with hpdef
  have hy0 : (0 : ℝ) < y := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hyp : (300 : ℝ) ≤ y * p := by
    have h := mul_le_mul hy hp3 (by norm_num) (by linarith : (0:ℝ) ≤ y)
    norm_num at h
    exact h
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  refine le_trans (abs_log_ratio_sub_le (δ := 2 / y) hy0 hB0 hA0 ?_ ?_ ?_) ?_
  · rw [div_le_iff₀ hy0]; linarith
  · rw [div_le_one hp0, div_le_iff₀ hA0]
    have hpa := mul_le_mul_of_nonneg_left hA1 hp0.le
    have hcomm : y * p = p * y := mul_comm y p
    linarith
  · have heq : 1 - 2 / y = (y - 2) / y := by field_simp
    rw [heq, div_div, div_le_div_iff₀ hy0 (mul_pos hA0 hp0)]
    have hAp : (A : ℝ) * p ≤ (y + 1) * p :=
      mul_le_mul_of_nonneg_right hA2 hp0.le
    have h1 := mul_le_mul_of_nonneg_left hAp (show (0:ℝ) ≤ y - 2 by linarith)
    have hBy := mul_le_mul_of_nonneg_right hB1 hy0.le
    nlinarith [h1, hBy, mul_nonneg hy0.le (show (0:ℝ) ≤ p - 1 by linarith)]
  · rw [show 2 * (2 / y) = 4 / y by ring]

/-- Halved-range log ratio within `8/y` of `(alpha-1) log y`. -/
lemma log_ratio_halved_le {y : ℝ} (hy : 100 ≤ y)
    (hp3 : 3 ≤ y ^ (alpha - 1)) :
    |Real.log (((⌊y ^ alpha⌋₊ / 2 : ℕ) : ℝ)
        / (((⌈y⌉₊ + 1) / 2 : ℕ) : ℝ))
      - (alpha - 1) * Real.log y| ≤ 8 / y := by
  obtain ⟨hA1, hA2, hB1, hB2⟩ := halved_bounds hy
  set A : ℕ := ⌈y⌉₊ with hAdef
  set B : ℕ := ⌊y ^ alpha⌋₊ with hBdef
  set A2 : ℕ := (A + 1) / 2 with hA2def
  set B2 : ℕ := B / 2 with hB2def
  set p : ℝ := y ^ (alpha - 1) with hpdef
  have hy0 : (0 : ℝ) < y := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hyp : (300 : ℝ) ≤ y * p := by
    have h := mul_le_mul hy hp3 (by norm_num) (by linarith : (0:ℝ) ≤ y)
    norm_num at h
    exact h
  have hA0 : (0 : ℝ) < A2 := by linarith
  have hB0 : (0 : ℝ) < B2 := by linarith
  refine le_trans (abs_log_ratio_sub_le (δ := 4 / y) hy0 hB0 hA0 ?_ ?_ ?_) ?_
  · rw [div_le_iff₀ hy0]; linarith
  · rw [div_le_one hp0, div_le_iff₀ hA0]
    have hpa := mul_le_mul_of_nonneg_left hA1 hp0.le
    nlinarith [hpa, hB2]
  · have heq : 1 - 4 / y = (y - 4) / y := by field_simp
    rw [heq, div_div, div_le_div_iff₀ hy0 (mul_pos hA0 hp0)]
    have hAp : (A2 : ℝ) * p ≤ ((y + 2) / 2) * p :=
      mul_le_mul_of_nonneg_right hA2 hp0.le
    have h1 := mul_le_mul_of_nonneg_left hAp (show (0:ℝ) ≤ y - 4 by linarith)
    have hBy := mul_le_mul_of_nonneg_right hB1 hy0.le
    nlinarith [h1, hBy, mul_nonneg hy0.le (show (0:ℝ) ≤ p - 1 by linarith)]
  · rw [show 2 * (4 / y) = 8 / y by ring]

/-- Odd sum = full sum minus half the halved-range sum. -/
lemma logInterval_sum_eq_sub (y : ℝ) :
    ∑ N ∈ logInterval y, (1 : ℝ) / N
      = (∑ k ∈ Finset.Icc ⌈y⌉₊ ⌊y ^ alpha⌋₊, (1 : ℝ) / k)
        - (1 / 2) * ∑ j ∈ Finset.Icc ((⌈y⌉₊ + 1) / 2)
            (⌊y ^ alpha⌋₊ / 2), (1 : ℝ) / j := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.Icc ⌈y⌉₊ ⌊y ^ alpha⌋₊) Odd (fun k : ℕ => (1 : ℝ) / k)
  have heven : (Finset.Icc ⌈y⌉₊ ⌊y ^ alpha⌋₊).filter (fun k => ¬ Odd k)
      = (Finset.Icc ⌈y⌉₊ ⌊y ^ alpha⌋₊).filter Even := by
    ext k
    simp only [Finset.mem_filter, Nat.not_odd_iff_even]
  rw [heven, even_Icc_sum] at hsplit
  unfold logInterval
  linarith [hsplit]

/-- Sharp harmonic normaliser: odd harmonic sum over `[y, y^alpha]` is
`((alpha-1)/2) log y + O(1/y)`, in particular within `4/√y` for large `y`. -/
lemma logInterval_harmonic_sharp : ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y →
    |∑ N ∈ logInterval y, (1 : ℝ) / N
      - ((alpha - 1) / 2) * Real.log y| ≤ 4 / Real.sqrt y := by
  obtain ⟨Y₁, hY₁⟩ := eventually_const_le_rpow 3 (alpha - 1)
    (by unfold alpha; norm_num)
  refine ⟨max Y₁ 100, fun y hy => ?_⟩
  have hy100 : (100 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hp3 : 3 ≤ y ^ (alpha - 1) := hY₁ y (le_trans (le_max_left _ _) hy)
  have hy0 : (0 : ℝ) < y := by linarith
  obtain ⟨hA1, hA2, hB1, hB2⟩ := ceil_floor_bounds hy100
  obtain ⟨hA21, hA22, hB21, hB22⟩ := halved_bounds hy100
  have hr1 := log_ratio_full_le hy100 hp3
  have hr2 := log_ratio_halved_le hy100 hp3
  have hdecomp := logInterval_sum_eq_sub y
  set A : ℕ := ⌈y⌉₊ with hAdef
  set B : ℕ := ⌊y ^ alpha⌋₊ with hBdef
  set A2 : ℕ := (A + 1) / 2 with hA2def
  set B2 : ℕ := B / 2 with hB2def
  have hyp3 : y * 3 ≤ y * y ^ (alpha - 1) :=
    mul_le_mul_of_nonneg_left hp3 hy0.le
  have hAB : A ≤ B := by exact_mod_cast (by linarith : (A : ℝ) ≤ B)
  have hA2B2 : A2 ≤ B2 := by exact_mod_cast (by linarith : (A2 : ℝ) ≤ B2)
  have hApos : 1 ≤ A := by exact_mod_cast (by linarith : (1 : ℝ) ≤ A)
  have hA2pos : 1 ≤ A2 := by exact_mod_cast (by linarith : (1 : ℝ) ≤ A2)
  have hF := harmonic_Icc_abs_sub_log_le hApos hAB
  have hS := harmonic_Icc_abs_sub_log_le hA2pos hA2B2
  have h1A : 1 / (A : ℝ) ≤ 1 / y := one_div_le_one_div_of_le hy0 hA1
  have h1A2 : 1 / (A2 : ℝ) ≤ 2 / y := by
    have h := one_div_le_one_div_of_le (show (0:ℝ) < y / 2 by linarith) hA21
    rwa [one_div_div] at h
  set F : ℝ := ∑ k ∈ Finset.Icc A B, (1 : ℝ) / k with hFdef
  set S : ℝ := ∑ j ∈ Finset.Icc A2 B2, (1 : ℝ) / j with hSdef
  set L : ℝ := Real.log ((B : ℝ) / A) with hLdef
  set L2 : ℝ := Real.log ((B2 : ℝ) / A2) with hL2def
  set M : ℝ := (alpha - 1) * Real.log y with hMdef
  have htri : |∑ N ∈ logInterval y, (1 : ℝ) / N
      - ((alpha - 1) / 2) * Real.log y| ≤ 10 / y := by
    have hTM : ((alpha - 1) / 2) * Real.log y
        = (1 / 2) * M := by rw [hMdef]; ring
    rw [hdecomp, hTM, abs_le]
    rw [abs_le] at hF hS hr1 hr2
    constructor <;> linarith [hF.1, hF.2, hS.1, hS.2, hr1.1, hr1.2,
      hr2.1, hr2.2, h1A, h1A2,
      show (2 : ℝ) / y = 2 * (1 / y) by ring,
      show (4 : ℝ) / y = 4 * (1 / y) by ring,
      show (8 : ℝ) / y = 8 * (1 / y) by ring,
      show (10 : ℝ) / y = 10 * (1 / y) by ring]
  refine le_trans htri ?_
  have hsqrt10 : (10 : ℝ) ≤ Real.sqrt y := by
    have h := Real.sqrt_le_sqrt hy100
    have h100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    linarith
  rw [div_le_div_iff₀ hy0 (Real.sqrt_pos.mpr hy0)]
  nlinarith [mul_le_mul_of_nonneg_right hsqrt10 (Real.sqrt_nonneg y),
    Real.sq_sqrt hy0.le, Real.sqrt_nonneg y]

/-- `exp (n * log b) = b ^ n` for `b > 0`. -/
lemma exp_nat_mul_log {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log b) = b ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hb]

/-- `2^s * F(a) = offsetNum a` in `ℚ`. -/
lemma two_pow_mul_syrOffset (a : List ℕ) :
    (2 : ℚ) ^ a.sum * syrOffset a = (offsetNum a : ℚ) := by
  have h := affVal_eq a 0
  simp only [Nat.cast_zero, mul_zero] at h
  simpa [affVal] using h

/-- Congruence form of (5.18): `M ≡ F(a) (mod 3^k)` iff
`2^s * M ≡ offsetNum a (mod 3^k)`. -/
lemma cong_iff (a : List ℕ) (k M : ℕ) :
    (M : ZMod (3 ^ k)) = syrOffsetResidue a k ↔
      ((2 ^ a.sum * M : ℕ) : ZMod (3 ^ k)) = (offsetNum a : ZMod (3 ^ k)) := by
  have hunit : (2 : ZMod (3 ^ k)) ^ a.sum * invTwo k ^ a.sum = 1 := by
    rw [← mul_pow, two_mul_invTwo, one_pow]
  constructor
  · intro h
    have h2 := congrArg (fun z : ZMod (3 ^ k) =>
      (2 : ZMod (3 ^ k)) ^ a.sum * z) h
    rw [syrOffsetResidue] at h2
    have h3 : (2 : ZMod (3 ^ k)) ^ a.sum *
        ((offsetNum a : ZMod (3 ^ k)) * invTwo k ^ a.sum)
        = (offsetNum a : ZMod (3 ^ k)) := by
      calc (2 : ZMod (3 ^ k)) ^ a.sum *
            ((offsetNum a : ZMod (3 ^ k)) * invTwo k ^ a.sum)
          = (offsetNum a : ZMod (3 ^ k)) *
            ((2 : ZMod (3 ^ k)) ^ a.sum * invTwo k ^ a.sum) := by ring
        _ = (offsetNum a : ZMod (3 ^ k)) := by rw [hunit, mul_one]
    rw [h3] at h2
    push_cast
    exact h2
  · intro h
    have h2 := congrArg (fun z : ZMod (3 ^ k) =>
      invTwo k ^ a.sum * z) h
    push_cast at h2
    rw [syrOffsetResidue]
    have h3 : invTwo k ^ a.sum *
        ((2 : ZMod (3 ^ k)) ^ a.sum * (M : ZMod (3 ^ k)))
        = (M : ZMod (3 ^ k)) := by
      calc invTwo k ^ a.sum *
            ((2 : ZMod (3 ^ k)) ^ a.sum * (M : ZMod (3 ^ k)))
          = ((2 : ZMod (3 ^ k)) ^ a.sum * invTwo k ^ a.sum) *
            (M : ZMod (3 ^ k)) := by ring
        _ = (M : ZMod (3 ^ k)) := by rw [hunit, one_mul]
    rw [h3] at h2
    rw [h2]
    ring

/-- If `Aff_a(N) = M` and `|a| = k`, the congruence (5.18) holds. -/
lemma cong_of_affVal_eq {a : List ℕ} {k N M : ℕ} (hlen : a.length = k)
    (h : affVal a N = (M : ℚ)) :
    (M : ZMod (3 ^ k)) = syrOffsetResidue a k := by
  have heq : 3 ^ k * N + offsetNum a = 2 ^ a.sum * M := by
    have h2 := (affVal_eq_nat a N M).mp h
    rwa [hlen] at h2
  apply (cong_iff a k M).mpr
  have hcast : ((3 ^ k * N + offsetNum a : ℕ) : ZMod (3 ^ k))
      = ((2 ^ a.sum * M : ℕ) : ZMod (3 ^ k)) := by rw [heq]
  push_cast at hcast
  have h3k : (3 : ZMod (3 ^ k)) ^ k = 0 := by
    have h0 := ZMod.natCast_self (3 ^ k)
    push_cast at h0
    exact h0
  rw [h3k, zero_mul, zero_add] at hcast
  push_cast
  exact hcast.symm

/-- Under (5.18) and `offsetNum a < 2^s * M`, there is a unique
candidate `N*` with `3^k * N* + offsetNum a = 2^s * M` (5.19). -/
lemma exists_Nstar {a : List ℕ} {k M : ℕ}
    (hcong : (M : ZMod (3 ^ k)) = syrOffsetResidue a k)
    (hlt : offsetNum a < 2 ^ a.sum * M) :
    ∃ N : ℕ, 3 ^ k * N + offsetNum a = 2 ^ a.sum * M := by
  have hmodeq : 2 ^ a.sum * M ≡ offsetNum a [MOD 3 ^ k] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ((cong_iff a k M).mp hcong)
  have hdvd : 3 ^ k ∣ 2 ^ a.sum * M - offsetNum a :=
    (Nat.modEq_iff_dvd' hlt.le).mp hmodeq.symm
  obtain ⟨N, hN⟩ := hdvd
  exact ⟨N, by omega⟩

/-- The candidate `N*` is odd: `offsetNum a` odd, `2^s * M` even. -/
lemma odd_of_Nstar {a : List ℕ} {k N M : ℕ}
    (hpos : ∀ j ∈ a, 1 ≤ j) (hlen : 1 ≤ a.length) (hs : 1 ≤ a.sum)
    (heq : 3 ^ k * N + offsetNum a = 2 ^ a.sum * M) : Odd N := by
  obtain ⟨u, hu⟩ := offsetNum_odd a hpos hlen
  obtain ⟨v, hv⟩ : Odd (3 ^ k) := Odd.pow (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, 2 ^ a.sum = 2 * w :=
    ⟨2 ^ (a.sum - 1), by rw [← pow_succ', Nat.sub_add_cancel hs]⟩
  rw [hu, hv, hw] at heq
  have heq2 : 2 * (v * N) + N + (2 * u + 1) = 2 * (w * M) := by
    have := heq
    ring_nf at this ⊢
    linarith [this]
  refine ⟨w * M - v * N - u - 1, ?_⟩
  generalize v * N = A at heq2 ⊢
  generalize w * M = B at heq2 ⊢
  omega

/-- If `|s - 2k| < D` then `2^s / 3^k = (4/3)^k * exp(O(D))`. -/
lemma two_pow_div_three_pow_bounds {s k : ℕ} {D : ℝ}
    (h : |(s : ℝ) - 2 * k| < D) :
    Real.exp (-D) * (4 / 3 : ℝ) ^ k ≤ (2 : ℝ) ^ s / 3 ^ k ∧
      (2 : ℝ) ^ s / 3 ^ k ≤ Real.exp D * (4 / 3 : ℝ) ^ k := by
  have hlog2 : (0 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
    constructor
    · exact Real.log_nonneg (by norm_num)
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
  have heq : (2 : ℝ) ^ s / 3 ^ k
      = (4 / 3 : ℝ) ^ k * Real.exp (((s : ℝ) - 2 * k) * Real.log 2) := by
    rw [show ((s : ℝ) - 2 * k) * Real.log 2
        = (s : ℝ) * Real.log 2 - ((2 * k : ℕ) : ℝ) * Real.log 2 by
        push_cast; ring, Real.exp_sub,
      exp_nat_mul_log (by norm_num : (0 : ℝ) < 2) s,
      exp_nat_mul_log (by norm_num : (0 : ℝ) < 2) (2 * k)]
    rw [pow_mul, div_pow,
      show ((2 : ℝ) ^ 2) ^ k = (4 : ℝ) ^ k by norm_num]
    field_simp
  have hbound : |((s : ℝ) - 2 * k) * Real.log 2| ≤ D := by
    rw [abs_mul, abs_of_nonneg hlog2.1]
    calc |(s : ℝ) - 2 * k| * Real.log 2
        ≤ |(s : ℝ) - 2 * k| * 1 :=
          mul_le_mul_of_nonneg_left hlog2.2 (abs_nonneg _)
      _ ≤ D := by rw [mul_one]; exact h.le
  have hexp_lo : Real.exp (-D)
      ≤ Real.exp (((s : ℝ) - 2 * k) * Real.log 2) :=
    Real.exp_le_exp.mpr (neg_le_of_abs_le hbound)
  have hexp_hi : Real.exp (((s : ℝ) - 2 * k) * Real.log 2)
      ≤ Real.exp D :=
    Real.exp_le_exp.mpr (le_of_abs_le hbound)
  have h43 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ k := by positivity
  constructor
  · rw [heq]
    calc Real.exp (-D) * (4 / 3 : ℝ) ^ k
        = (4 / 3 : ℝ) ^ k * Real.exp (-D) := by ring
      _ ≤ (4 / 3 : ℝ) ^ k *
            Real.exp (((s : ℝ) - 2 * k) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hexp_lo h43
  · rw [heq]
    calc (4 / 3 : ℝ) ^ k * Real.exp (((s : ℝ) - 2 * k) * Real.log 2)
        ≤ (4 / 3 : ℝ) ^ k * Real.exp D :=
          mul_le_mul_of_nonneg_left hexp_hi h43
      _ = Real.exp D * (4 / 3 : ℝ) ^ k := by ring

/-- Event probability when the event is a single point of the interval. -/
lemma logEventProb_eq_single {y : ℝ} {P : ℕ → Prop} {N₀ : ℕ}
    (hN₀ : N₀ ∈ logInterval y) (hP : P N₀)
    (huniq : ∀ N, P N → N = N₀) :
    logEventProb y P = logProb (logInterval y) N₀ := by
  unfold logEventProb
  rw [Finset.sum_eq_single N₀]
  · simp [hP]
  · intro N _ hN
    by_cases hPN : P N
    · exact absurd (huniq N hPN) hN
    · simp [hPN]
  · intro h
    exact absurd hN₀ h

/-- Event probability of an empty event. -/
lemma logEventProb_eq_zero {y : ℝ} {P : ℕ → Prop}
    (h : ∀ N, ¬ P N) : logEventProb y P = 0 := by
  unfold logEventProb
  apply Finset.sum_eq_zero
  intro N _
  simp [h N]

/-- If `A = 1 + O(δ)` and `u = O(δ)`, `δ ≤ 1/4`, then
`A / (1 - u) = 1 + O(δ)` with constant `4`. -/
lemma ratio_bound {A u δ : ℝ} (hA : |A - 1| ≤ δ)
    (hu0 : 0 ≤ u) (hu : u ≤ δ) (hδ : δ ≤ 1 / 4) :
    |A / (1 - u) - 1| ≤ 4 * δ := by
  have hδ0 : 0 ≤ δ := le_trans hu0 hu
  have h1u : (0 : ℝ) < 1 - u := by linarith
  have heq : A / (1 - u) - 1 = (A - 1 + u) / (1 - u) := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos h1u, div_le_iff₀ h1u]
  calc |A - 1 + u| ≤ |A - 1| + |u| := abs_add_le _ _
    _ ≤ δ + δ := by
        rw [abs_of_nonneg hu0]
        linarith [hA, hu]
    _ ≤ 4 * δ * (1 - u) := by nlinarith [hδ0, hu, hδ]

set_option maxHeartbeats 1600000 in
/-- Aff evaluation (5.18)–(5.19), conditional on the sharp
normalizer estimate for `∑_{N ∈ logInterval y} 1/N`. -/
lemma aff_prob_eval_of_sharp
    (hsharp : ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y →
      |∑ N ∈ logInterval y, (1 : ℝ) / N
        - ((alpha - 1) / 2) * Real.log y| ≤ 4 / Real.sqrt y) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ E : Finset ℕ, ∀ n ∈ Iy x y, ∀ a : List ℕ,
        fpGoodTuple x (n - m₀ x) a → ∀ M ∈ E' x E,
        |logEventProb y (fun N => affVal a N = (M : ℚ)) -
          (if (M : ZMod (3 ^ (n - m₀ x))) = syrOffsetResidue a (n - m₀ x)
           then (1 / 2 : ℝ) ^ a.sum * 3 ^ (n - m₀ x)
                  / (M * ((alpha - 1) / 2) * Real.log y)
           else 0)|
        ≤ x ^ (-(1 / 100 : ℝ)) * (1 / 2 : ℝ) ^ a.sum * 3 ^ (n - m₀ x)
            / (M * ((alpha - 1) / 2) * Real.log y) := by
  obtain ⟨Y₀, hsharpY⟩ := hsharp
  obtain ⟨Xiy, hiy⟩ := mem_Iy_bounds
  obtain ⟨Xlp, hlp⟩ := eventually_log_pow_bounds
  obtain ⟨T1, hT1⟩ := eventually_const_le_rpow 16 (1 / 10 : ℝ) (by norm_num)
  obtain ⟨T2, hT2⟩ := eventually_const_le_rpow 8 (1 / 5 : ℝ) (by norm_num)
  obtain ⟨T3, hT3⟩ := eventually_const_le_rpow 16 (4 / 5 : ℝ) (by norm_num)
  refine ⟨max (max (max Xiy Xlp) (max Y₀ 1))
    (max (Real.exp 200000)
      (max (Real.exp T1) (max (Real.exp T2) (Real.exp T3)))), ?_⟩
  intro x hx y hy E n hn a hgood M hM
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxiy, hxlp⟩, hxY, hx1⟩, hxexp, hxT1, hxT2, hxT3⟩ := hx
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨hlogy_lo, hlogy_hi, hxy⟩ := log_y_bounds hx1 hy
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
  obtain ⟨hm0_le_n, hn_le_n0, hm0_le_k⟩ := hiy x hxiy y hy n hn
  obtain ⟨hlen, hpos, hpref⟩ := hgood
  rw [Iy, Finset.mem_Icc] at hn
  rw [E', Finset.mem_filter, Finset.mem_Icc] at hM
  obtain ⟨⟨hM1, hMhi_nat⟩, hModd, -, -, hMlo⟩ := hM
  set t : ℝ := Real.log x with htdef
  set D : ℝ := t ^ (3 / 5 : ℝ) with hDdef
  set W : ℝ := t ^ (7 / 10 : ℝ) with hWdef
  set Ef : ℝ := t ^ (4 / 5 : ℝ) with hEfdef
  set k : ℕ := n - m₀ x with hkdef
  have ht200k : (200000 : ℝ) ≤ t := by
    rw [htdef, ← Real.log_exp (200000 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hxexp
  have ht0 : (0 : ℝ) < t := by linarith
  have htT1 : T1 ≤ t := by
    rw [htdef, ← Real.log_exp T1]
    exact Real.log_le_log (Real.exp_pos _) hxT1
  have htT2 : T2 ≤ t := by
    rw [htdef, ← Real.log_exp T2]
    exact Real.log_le_log (Real.exp_pos _) hxT2
  have htT3 : T3 ≤ t := by
    rw [htdef, ← Real.log_exp T3]
    exact Real.log_le_log (Real.exp_pos _) hxT3
  obtain ⟨-, hEf100, -⟩ := hlp x hxlp
  rw [← htdef] at hEf100
  have hD0 : (0 : ℝ) ≤ D := Real.rpow_nonneg ht0.le _
  have hW0 : (0 : ℝ) ≤ W := Real.rpow_nonneg ht0.le _
  have hEf0 : (0 : ℝ) ≤ Ef := Real.rpow_nonneg ht0.le _
  have hEf_ge_16W : 16 * W ≤ Ef := by
    have h1 : (16 : ℝ) ≤ t ^ (1 / 10 : ℝ) := hT1 t htT1
    have h2 : Ef = W * t ^ (1 / 10 : ℝ) := by
      rw [hEfdef, hWdef, ← Real.rpow_add ht0]
      norm_num
    rw [h2]
    calc 16 * W = W * 16 := by ring
      _ ≤ W * t ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left h1 hW0
  have hEf_ge_8D : 8 * D ≤ Ef := by
    have h1 : (8 : ℝ) ≤ t ^ (1 / 5 : ℝ) := hT2 t htT2
    have h2 : Ef = D * t ^ (1 / 5 : ℝ) := by
      rw [hEfdef, hDdef, ← Real.rpow_add ht0]
      norm_num
    rw [h2]
    calc 8 * D = D * 8 := by ring
      _ ≤ D * t ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left h1 hD0
  have hEf_ge_16 : (16 : ℝ) ≤ Ef := hT3 t htT3
  set L : ℝ := Real.log (4 / 3) with hLdef
  have hLge : (1 / 4 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    rw [hLdef, show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hLle : L ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    rw [hLdef]
    linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have halpha1 : alpha - 1 = 1 / 1000 := by unfold alpha; norm_num
  have hc : (alpha - 1) / 2 = 1 / 2000 := by rw [halpha1]; norm_num
  have hlogy_ge_t : t ≤ Real.log y := by
    have h1 : t ≤ alpha * t := by
      have h := mul_le_mul_of_nonneg_right alpha_gt_one.le ht0.le
      simpa using h
    linarith [h1, hlogy_lo]
  have hm0ge : 1 ≤ m₀ x := by
    unfold m₀
    apply Nat.le_floor
    have ha : (alpha - 1) / 100 = 1 / 100000 := by
      unfold alpha; norm_num
    rw [ha]
    have : (1 : ℝ) ≤ 1 / 100000 * Real.log x := by
      rw [← htdef]; linarith [ht200k]
    exact this
  have hk1 : 1 ≤ k := le_trans hm0ge hm0_le_k
  have hlen1 : 1 ≤ a.length := by rw [hlen]; exact hk1
  have hs1 : 1 ≤ a.sum := by
    obtain ⟨j, hj⟩ : ∃ j, j ∈ a := by
      cases a with
      | nil => simp at hlen1
      | cons j l => exact ⟨j, by simp⟩
    exact le_trans (hpos j hj)
      (List.single_le_sum (fun y _ => Nat.zero_le y) j hj)
  have hsdev : |(a.sum : ℝ) - 2 * k| < D := by
    have h := hpref k le_rfl
    rwa [List.take_of_length_le hlen.le] at h
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have h43m0 : (1 : ℝ) ≤ (4 / 3) ^ (m₀ x) := one_le_pow₀ (by norm_num)
  have hMhi : (M : ℝ) ≤ Real.exp W * (4 / 3) ^ (m₀ x) * x :=
    le_trans (by exact_mod_cast hMhi_nat)
      (Nat.floor_le (by positivity))
  have hMlo2 : Real.exp (-W) * x ≤ (M : ℝ) :=
    le_trans (by
      calc Real.exp (-W) * x = Real.exp (-W) * 1 * x := by ring
        _ ≤ Real.exp (-W) * (4 / 3) ^ (m₀ x) * x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h43m0 (Real.exp_pos _).le)
              hx0.le) hMlo
  have hnlo : Real.log (y / x) / L + Ef ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn.1)
  have harg : (0 : ℝ) ≤ Real.log (y ^ alpha / x) / L - Ef := by
    by_contra hneg
    push Not at hneg
    have hfloor0 : ⌊Real.log (y ^ alpha / x) / L - Ef⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by linarith)
    have hn2 := hn.2
    rw [hfloor0] at hn2
    omega
  have hnhi : (n : ℝ) ≤ Real.log (y ^ alpha / x) / L - Ef :=
    le_trans (by exact_mod_cast hn.2) (Nat.floor_le harg)
  rw [← hEfdef] at hEf100
  set F : ℝ := (syrOffset a : ℝ) with hFdef
  have hF0 : (0 : ℝ) ≤ F := by
    rw [hFdef]
    exact_mod_cast syrOffset_nonneg a
  have hFle : F ≤ (3 / 2 : ℝ) ^ k := by
    have h := syrOffset_le a hpos
    rw [hlen] at h
    rw [hFdef]
    have h2 := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h2
    exact h2
  have hk_le_n0 : k ≤ n₀ x := le_trans (by rw [hkdef]; exact Nat.sub_le n _) hn_le_n0
  have hn0le : (n₀ x : ℝ) ≤ t / 6 := by
    have hlog2ge : (0.69 : ℝ) ≤ Real.log 2 :=
      le_trans (by norm_num) Real.log_two_gt_d9.le
    have h1 : (n₀ x : ℝ) ≤ t / (10 * Real.log 2) := by
      unfold n₀
      rw [← htdef]
      apply Nat.floor_le
      positivity
    refine le_trans h1 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (show (6 : ℝ) ≤ 10 * Real.log 2 by linarith only [hlog2ge]) ht0.le
  have hk6 : (k : ℝ) ≤ t / 6 :=
    le_trans (by exact_mod_cast hk_le_n0) hn0le
  have hFexp : F ≤ Real.exp (t / 10) := by
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have hlog32nn : (0 : ℝ) ≤ Real.log (3 / 2 : ℝ) :=
      Real.log_nonneg (by norm_num)
    refine le_trans hFle ?_
    rw [← exp_nat_mul_log (by norm_num : (0 : ℝ) < 3 / 2) k]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul hk6 hlog32 hlog32nn (by linarith [ht0.le])
    linarith [h, ht0.le]
  have hMge_exp : Real.exp (t - W) ≤ (M : ℝ) := by
    have heq : Real.exp (t - W) = Real.exp (-W) * x := by
      rw [Real.exp_sub, htdef, Real.exp_log hx0, Real.exp_neg]
      field_simp
    rw [heq]
    exact hMlo2
  set δ : ℝ := (1 / 4) * x ^ (-(1 / 100 : ℝ)) with hδdef
  have hxpow_eq : x ^ (-(1 / 100 : ℝ)) = Real.exp (-t / 100) := by
    rw [Real.rpow_def_of_pos hx0, ← htdef]
    congr 1
    ring
  have hδeq : δ = (1 / 4) * Real.exp (-t / 100) := by rw [hδdef, hxpow_eq]
  have hδ0 : (0 : ℝ) ≤ δ := by rw [hδeq]; positivity
  have hδle : δ ≤ 1 / 4 := by
    rw [hδeq]
    have h : Real.exp (-t / 100) ≤ 1 := by
      have h1 := Real.exp_le_exp.mpr (show -t / 100 ≤ 0 by linarith [ht0.le])
      simpa using h1
    linarith [h, Real.exp_pos (-t / 100)]
  have hu_le : F / (M : ℝ) ≤ δ := by
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have h2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      push_cast
      linarith [h2]
    calc F / (M : ℝ) ≤ Real.exp (t / 10) / Real.exp (t - W) :=
          div_le_div₀ (Real.exp_pos _).le hFexp (Real.exp_pos _) hMge_exp
      _ = Real.exp (W - 9 * t / 10) := by
          rw [← Real.exp_sub]
          congr 1
          ring
      _ ≤ Real.exp (-t / 2) := by
          apply Real.exp_le_exp.mpr
          linarith [hEf_ge_16W, hEf100, ht0.le]
      _ ≤ δ := by
          rw [hδeq, show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
            ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [hlog4, ht200k]
  have hF_lt_M : F < (M : ℝ) :=
    (div_lt_one hMpos).mp (lt_of_le_of_lt hu_le (by linarith [hδle]))
  have hoffR : (2 : ℝ) ^ a.sum * F = (offsetNum a : ℝ) := by
    rw [hFdef]
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) (two_pow_mul_syrOffset a)
    push_cast at h2
    exact h2
  have hoff_lt : offsetNum a < 2 ^ a.sum * M := by
    have h : ((offsetNum a : ℕ) : ℝ) < ((2 ^ a.sum * M : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hoffR]
      exact mul_lt_mul_of_pos_left hF_lt_M (by positivity)
    exact_mod_cast h
  have hlogy_pos : (0 : ℝ) < Real.log y := by linarith [hlogy_ge_t, ht0]
  set P0 : ℝ := (1 / 2 : ℝ) ^ a.sum * 3 ^ k
    / ((M : ℝ) * ((alpha - 1) / 2) * Real.log y) with hP0def
  have hP0pos : (0 : ℝ) < P0 := by
    rw [hP0def]
    apply div_pos (by positivity)
    exact mul_pos (mul_pos hMpos (by rw [hc]; norm_num)) hlogy_pos
  have hRHS : x ^ (-(1 / 100 : ℝ)) * (1 / 2 : ℝ) ^ a.sum * 3 ^ k
        / ((M : ℝ) * ((alpha - 1) / 2) * Real.log y) = 4 * δ * P0 := by
    rw [hδdef, hP0def]
    ring
  rw [hRHS]
  by_cases hcong : (M : ZMod (3 ^ k)) = syrOffsetResidue a k
  · rw [ite_eq_left hcong]
    obtain ⟨Nstar, hNstar_eq⟩ := exists_Nstar hcong hoff_lt
    have hNstar_odd : Odd Nstar := odd_of_Nstar hpos hlen1 hs1 hNstar_eq
    have hNstar_aff : affVal a Nstar = (M : ℚ) :=
      (affVal_eq_nat a Nstar M).mpr (by rw [hlen]; exact hNstar_eq)
    have hcast : (3 : ℝ) ^ k * Nstar + (offsetNum a : ℝ)
        = (2 : ℝ) ^ a.sum * M := by
      have h := congrArg (fun q : ℕ => (q : ℝ)) hNstar_eq
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    have hNstarR : (Nstar : ℝ)
        = (2 : ℝ) ^ a.sum * ((M : ℝ) - F) / 3 ^ k := by
      rw [eq_div_iff (by positivity : (3 : ℝ) ^ k ≠ 0)]
      linarith [hcast, hoffR]
    have h43n : (4 / 3 : ℝ) ^ n = Real.exp ((n : ℝ) * L) := by
      rw [← exp_nat_mul_log (by norm_num : (0 : ℝ) < 4 / 3) n, ← hLdef]
    have hnL_lo : Real.log (y / x) + Ef * L ≤ (n : ℝ) * L := by
      have h := mul_le_mul_of_nonneg_right hnlo hLpos.le
      rwa [add_mul, div_mul_cancel₀ _ hLpos.ne'] at h
    have hnL_hi : (n : ℝ) * L ≤ Real.log (y ^ alpha / x) - Ef * L := by
      have h := mul_le_mul_of_nonneg_right hnhi hLpos.le
      rwa [sub_mul, div_mul_cancel₀ _ hLpos.ne'] at h
    have h43n_lo : (y / x) * Real.exp (Ef * L) ≤ (4 / 3 : ℝ) ^ n := by
      rw [h43n]
      calc (y / x) * Real.exp (Ef * L)
          = Real.exp (Real.log (y / x) + Ef * L) := by
            rw [Real.exp_add, Real.exp_log (div_pos hy0 hx0)]
        _ ≤ Real.exp ((n : ℝ) * L) := Real.exp_le_exp.mpr hnL_lo
    have h43n_hi : (4 / 3 : ℝ) ^ n
        ≤ (y ^ alpha / x) * Real.exp (-(Ef * L)) := by
      rw [h43n]
      calc Real.exp ((n : ℝ) * L)
          ≤ Real.exp (Real.log (y ^ alpha / x) - Ef * L) :=
            Real.exp_le_exp.mpr hnL_hi
        _ = (y ^ alpha / x) * Real.exp (-(Ef * L)) := by
            rw [show Real.log (y ^ alpha / x) - Ef * L
                = Real.log (y ^ alpha / x) + (-(Ef * L)) by ring,
              Real.exp_add,
              Real.exp_log (div_pos (Real.rpow_pos_of_pos hy0 alpha) hx0)]
    obtain ⟨h2s_lo, h2s_hi⟩ := two_pow_div_three_pow_bounds hsdev
    have hFM : F ≤ (M : ℝ) / 4 := by
      have h := (div_le_iff₀ hMpos).mp hu_le
      have h2 := mul_le_mul_of_nonneg_right hδle hMpos.le
      linarith only [h, h2]
    have hkm0 : k + m₀ x = n := by
      rw [hkdef]
      exact Nat.sub_add_cancel hm0_le_n
    have hEfL : Ef / 4 ≤ Ef * L := by
      have h := mul_le_mul_of_nonneg_left hLge hEf0
      linarith [h]
    have hz_ge : (1 : ℝ) ≤ Ef * L - D - W := by
      linarith [hEfL, hEf_ge_8D, hEf_ge_16W, hEf_ge_16]
    have hNstar_lo : y ≤ (Nstar : ℝ) := by
      have e1 : Real.exp (-D) * Real.exp (-W) = Real.exp (-(D + W)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e2 : Real.exp (-(D + W)) * Real.exp (Ef * L)
          = Real.exp (Ef * L - D - W) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hfactor : (1 : ℝ) ≤ (1 / 2) * Real.exp (Ef * L - D - W) := by
        have h := Real.add_one_le_exp (Ef * L - D - W)
        linarith [h, hz_ge]
      calc y = y * 1 := by ring
        _ ≤ y * ((1 / 2) * Real.exp (Ef * L - D - W)) :=
            mul_le_mul_of_nonneg_left hfactor hy0.le
        _ = (1 / 2) * Real.exp (-(D + W)) * x
              * ((y / x) * Real.exp (Ef * L)) := by
            rw [← e2]
            have hxy' : x * (y / x) = y := mul_div_cancel₀ y hx0.ne'
            linear_combination
              (-(1 / 2) * Real.exp (-(D + W)) * Real.exp (Ef * L)) * hxy'
        _ ≤ (1 / 2) * Real.exp (-(D + W)) * x * (4 / 3 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left h43n_lo (by positivity)
        _ = (Real.exp (-D) * (4 / 3 : ℝ) ^ k)
              * ((Real.exp (-W) * (4 / 3) ^ (m₀ x) * x) / 2) := by
            rw [← e1, ← hkm0, pow_add]
            ring
        _ ≤ (Real.exp (-D) * (4 / 3 : ℝ) ^ k) * ((M : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hMlo]) (by positivity)
        _ ≤ ((2 : ℝ) ^ a.sum / 3 ^ k) * ((M : ℝ) - F) :=
            mul_le_mul h2s_lo (by linarith [hFM, hMpos.le])
              (by linarith [hMpos.le]) (by positivity)
        _ = (Nstar : ℝ) := by rw [hNstarR]; ring
    have hNstar_hi : (Nstar : ℝ) ≤ y ^ alpha := by
      have e3 : Real.exp D * Real.exp W = Real.exp (D + W) := by
        rw [← Real.exp_add]
      have e4 : Real.exp (D + W) * Real.exp (-(Ef * L))
          = Real.exp (D + W - Ef * L) := by
        rw [← Real.exp_add]
        congr 1
      have hfactor : Real.exp (D + W - Ef * L) ≤ 1 := by
        have h1 := Real.exp_le_exp.mpr
          (show D + W - Ef * L ≤ 0 by
            linarith [hEfL, hEf_ge_8D, hEf_ge_16W, hEf0])
        simpa using h1
      calc (Nstar : ℝ) = ((2 : ℝ) ^ a.sum / 3 ^ k) * ((M : ℝ) - F) := by
            rw [hNstarR]; ring
        _ ≤ (Real.exp D * (4 / 3 : ℝ) ^ k) * (M : ℝ) :=
            mul_le_mul h2s_hi (by linarith [hF0])
              (by linarith [hF_lt_M.le, hMpos.le]) (by positivity)
        _ ≤ (Real.exp D * (4 / 3 : ℝ) ^ k)
              * (Real.exp W * (4 / 3) ^ (m₀ x) * x) :=
            mul_le_mul_of_nonneg_left hMhi (by positivity)
        _ = Real.exp (D + W) * x * (4 / 3 : ℝ) ^ n := by
            rw [← e3, ← hkm0, pow_add]
            ring
        _ ≤ Real.exp (D + W) * x
              * ((y ^ alpha / x) * Real.exp (-(Ef * L))) :=
            mul_le_mul_of_nonneg_left h43n_hi (by positivity)
        _ = y ^ alpha * Real.exp (D + W - Ef * L) := by
            rw [← e4]
            have hxy' : x * (y ^ alpha / x) = y ^ alpha :=
              mul_div_cancel₀ _ hx0.ne'
            linear_combination
              (Real.exp (D + W) * Real.exp (-(Ef * L))) * hxy'
        _ ≤ y ^ alpha * 1 :=
            mul_le_mul_of_nonneg_left hfactor
              (Real.rpow_pos_of_pos hy0 alpha).le
        _ = y ^ alpha := by ring
    have hNstar_mem : Nstar ∈ logInterval y := by
      rw [logInterval, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.ceil_le.mpr hNstar_lo, Nat.le_floor hNstar_hi⟩,
        hNstar_odd⟩
    set S : ℝ := ∑ N ∈ logInterval y, (1 : ℝ) / N with hSdef
    have hsharp_y := hsharpY y (le_trans hxY hxy)
    rw [← hSdef] at hsharp_y
    have hsqrt : Real.exp (t / 2) ≤ Real.sqrt y := by
      rw [Real.le_sqrt' (Real.exp_pos _)]
      have h1 : Real.exp (t / 2) ^ 2 = x := by
        rw [← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (t / 2) = t by push_cast; ring,
          htdef, Real.exp_log hx0]
      rw [h1]
      exact hxy
    have h4sqrt : 4 / Real.sqrt y ≤ 4 / Real.exp (t / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hsqrt
    have hexp_half : t / 2 ≤ Real.exp (t / 2) := by
      have h := Real.add_one_le_exp (t / 2)
      linarith only [h, ht0.le]
    have h4sqrt_le : 4 / Real.sqrt y ≤ t / 4000 := by
      refine le_trans h4sqrt ?_
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h2 : (t / 4000) * (t / 2) ≤ (t / 4000) * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_left hexp_half (by linarith only [ht0.le])
      nlinarith only [h2, ht200k]
    have hclogy : t / 2000 ≤ ((alpha - 1) / 2) * Real.log y := by
      rw [hc]
      linarith only [hlogy_ge_t]
    have hSge : t / 4000 ≤ S := by
      have h := neg_le_of_abs_le hsharp_y
      linarith only [h, hclogy, h4sqrt_le]
    have hSpos : (0 : ℝ) < S := by linarith only [hSge, ht0]
    have hA : |((alpha - 1) / 2) * Real.log y / S - 1| ≤ δ := by
      have heq : ((alpha - 1) / 2) * Real.log y / S - 1
          = (((alpha - 1) / 2) * Real.log y - S) / S := by
        field_simp
      have hnum : |((alpha - 1) / 2) * Real.log y - S| ≤ 4 / Real.sqrt y := by
        have h := hsharp_y
        rwa [abs_sub_comm] at h
      have hfrac : (4 / Real.sqrt y) / S ≤ δ := by
        rw [div_le_iff₀ hSpos]
        calc 4 / Real.sqrt y ≤ 4 / Real.exp (t / 2) := h4sqrt
          _ ≤ (t / 16000) * Real.exp (-t / 100) := by
              rw [div_le_iff₀ (Real.exp_pos _)]
              have he : ((t / 16000) * Real.exp (-t / 100))
                    * Real.exp (t / 2)
                  = (t / 16000) * Real.exp (49 * t / 100) := by
                rw [mul_assoc, ← Real.exp_add,
                  show -t / 100 + t / 2 = 49 * t / 100 by ring]
              rw [he]
              have h1 : 49 * t / 100 ≤ Real.exp (49 * t / 100) := by
                have h := Real.add_one_le_exp (49 * t / 100)
                linarith only [h, ht0.le]
              have h2 : (t / 16000) * (49 * t / 100)
                  ≤ (t / 16000) * Real.exp (49 * t / 100) :=
                mul_le_mul_of_nonneg_left h1 (by linarith only [ht0.le])
              nlinarith only [h2, ht200k]
          _ = δ * (t / 4000) := by rw [hδeq]; ring
          _ ≤ δ * S := mul_le_mul_of_nonneg_left hSge hδ0
      rw [heq, abs_div, abs_of_pos hSpos]
      exact le_trans (div_le_div_of_nonneg_right hnum hSpos.le) hfrac
    have huniq : ∀ N, affVal a N = (M : ℚ) → N = Nstar := by
      intro N hN
      have heqN : 3 ^ k * N + offsetNum a = 2 ^ a.sum * M := by
        have h := (affVal_eq_nat a N M).mp hN
        rwa [hlen] at h
      have hmul : 3 ^ k * N = 3 ^ k * Nstar := by omega
      exact Nat.mul_left_cancel (by positivity) hmul
    have hprob_eq : logEventProb y (fun N => affVal a N = (M : ℚ))
        = (Nstar : ℝ)⁻¹ / S := by
      rw [logEventProb_eq_single hNstar_mem hNstar_aff huniq]
      unfold logProb
      rw [ite_eq_left hNstar_mem]
      congr 1
      rw [hSdef]
      apply Finset.sum_congr rfl
      intro N _
      rw [one_div]
    have hcne : ((alpha - 1) / 2 : ℝ) ≠ 0 := by rw [hc]; norm_num
    have hMFne : (M : ℝ) - F ≠ 0 := sub_ne_zero.mpr (ne_of_gt hF_lt_M)
    have h1une : (1 : ℝ) - F / (M : ℝ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have h2 : F / (M : ℝ) ≤ 1 / 4 := le_trans hu_le hδle
      rw [← h] at h2
      norm_num at h2
    have hprob_full : logEventProb y (fun N => affVal a N = (M : ℚ))
        = P0 * ((((alpha - 1) / 2) * Real.log y / S)
            / (1 - F / (M : ℝ))) := by
      rw [hprob_eq, hNstarR, hP0def]
      field_simp
      rw [← mul_pow]
      norm_num
    rw [hprob_full]
    have hratio : |(((alpha - 1) / 2) * Real.log y / S)
        / (1 - F / (M : ℝ)) - 1| ≤ 4 * δ :=
      ratio_bound hA (div_nonneg hF0 hMpos.le) hu_le hδle
    calc |P0 * ((((alpha - 1) / 2) * Real.log y / S)
            / (1 - F / (M : ℝ))) - P0|
        = P0 * |(((alpha - 1) / 2) * Real.log y / S)
            / (1 - F / (M : ℝ)) - 1| := by
          rw [show P0 * ((((alpha - 1) / 2) * Real.log y / S)
                / (1 - F / (M : ℝ))) - P0
              = P0 * ((((alpha - 1) / 2) * Real.log y / S)
                / (1 - F / (M : ℝ)) - 1) by ring,
            abs_mul, abs_of_pos hP0pos]
      _ ≤ P0 * (4 * δ) := mul_le_mul_of_nonneg_left hratio hP0pos.le
      _ = 4 * δ * P0 := by ring


  · rw [ite_eq_right hcong]
    have hempty : logEventProb y (fun N => affVal a N = (M : ℚ)) = 0 :=
      logEventProb_eq_zero (fun N hN => hcong (cong_of_affVal_eq hlen hN))
    rw [hempty]
    simp only [abs_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hδ0) hP0pos.le

lemma geom_cN_eq (k : ℕ) (c : ZMod (3^k) → ℝ) :
    ∑' a : List ℕ, tupleProb k a * c (syrOffsetResidue a k)
      = ∑ X : ZMod (3^k), c X * syracProb k X := by
  -- Reversal invariance of the geometric weight.
  have htp_rev : ∀ a : List ℕ, tupleProb k a.reverse = tupleProb k a := by
    intro a
    unfold tupleProb
    simp only [List.length_reverse, List.sum_reverse, List.mem_reverse]
  -- `syrOffsetResidue a k` is `syracVal a.reverse k`.
  have hres : ∀ a : List ℕ, syrOffsetResidue a k = syracVal a.reverse k := by
    intro a
    unfold syrOffsetResidue syracVal
    simp only [List.reverse_reverse, List.sum_reverse]
  -- Fiber summability: each fiber term is dominated by `tupleProb`.
  have hfib : ∀ X : ZMod (3^k), Summable (fun a : List ℕ =>
      if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a k = X
        then (1 / 2 : ℝ) ^ a.sum else 0) := by
    intro X
    apply summable_of_le_tupleProb
    · intro a
      split_ifs <;> positivity
    · intro a
      unfold tupleProb
      by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a k = X
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
      · rw [ite_eq_right h]
        split_ifs <;> positivity
  -- Fiber grouping: summing over the residue recovers the tuple weight.
  have hinner : ∀ a : List ℕ,
      (∑ X : ZMod (3^k), c X *
        (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a k = X
          then (1 / 2 : ℝ) ^ a.sum else 0))
        = tupleProb k a * c (syracVal a k) := by
    intro a
    by_cases h : a.length = k ∧ (∀ x ∈ a, 1 ≤ x)
    · have htp : tupleProb k a = (1 / 2 : ℝ) ^ a.sum := by
        unfold tupleProb
        exact ite_eq_left h
      rw [htp, Finset.sum_eq_single (syracVal a k)]
      · rw [ite_eq_left ⟨h.1, h.2, rfl⟩, mul_comm]
      · intro X _ hX
        exact mul_eq_zero_of_right _ (ite_eq_right (fun hc => hX hc.2.2.symm))
      · intro hcon
        exact (hcon (Finset.mem_univ _)).elim
    · have htp : tupleProb k a = 0 := by
        unfold tupleProb
        exact ite_eq_right h
      rw [htp, zero_mul]
      apply Finset.sum_eq_zero
      intro X _
      exact mul_eq_zero_of_right _ (ite_eq_right (fun hc => h ⟨hc.1, hc.2.1⟩))
  -- Assemble: reindex by reversal, then group by fiber.
  calc ∑' a : List ℕ, tupleProb k a * c (syrOffsetResidue a k)
      = ∑' a : List ℕ, tupleProb k a.reverse * c (syracVal a.reverse k) := by
        congr 1
        ext a
        rw [htp_rev a, hres a]
    _ = ∑' a : List ℕ, tupleProb k a * c (syracVal a k) :=
        Equiv.tsum_eq (Function.Involutive.toPerm List.reverse
          (fun a => List.reverse_reverse a))
          (fun a => tupleProb k a * c (syracVal a k))
    _ = ∑' a : List ℕ, ∑ X : ZMod (3^k), c X *
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a k = X
            then (1 / 2 : ℝ) ^ a.sum else 0) := by
        congr 1
        ext a
        exact (hinner a).symm
    _ = ∑ X : ZMod (3^k), ∑' a : List ℕ, c X *
          (if a.length = k ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a k = X
            then (1 / 2 : ℝ) ^ a.sum else 0) :=
        Summable.tsum_finsetSum (fun X _ => (hfib X).mul_left (c X))
    _ = ∑ X : ZMod (3^k), c X * syracProb k X := by
        congr 1
        ext X
        rw [tsum_mul_left]
        rfl

/-- Aff evaluation (5.18)-(5.19), unconditional: sharp normalizer
applied to `aff_prob_eval_of_sharp`. -/
lemma aff_prob_eval :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ E : Finset ℕ, ∀ n ∈ Iy x y, ∀ a : List ℕ,
        fpGoodTuple x (n - m₀ x) a → ∀ M ∈ E' x E,
        |logEventProb y (fun N => affVal a N = (M : ℚ)) -
          (if (M : ZMod (3 ^ (n - m₀ x))) = syrOffsetResidue a (n - m₀ x)
           then (1/2 : ℝ) ^ a.sum * 3 ^ (n - m₀ x)
                  / (M * ((alpha - 1) / 2) * Real.log y)
           else 0)|
        ≤ x ^ (-(1/100 : ℝ)) * (1/2 : ℝ) ^ a.sum * 3 ^ (n - m₀ x)
            / (M * ((alpha - 1) / 2) * Real.log y) :=
  aff_prob_eval_of_sharp logInterval_harmonic_sharp

/-! ### Proposition 1.11 (1.20), Chunk 5a: harmonic AP and CRT (scratch_120f.lean, transplanted 2026-12-07) -/

/-! Chunk 5a of (1.20): harmonic AP bound (5.25), CRT single-class
lemma, valuation-class lemma for Lemma 5.3. -/

/-- One step of the AP harmonic bound: for `A ≥ 1`, `q ≥ 1`,
`1/(A + q*(s+1)) ≤ (1/q) * (log (A + q*(s+1)) - log (A + q*s))`. -/
lemma ap_term_le {A q s : ℕ} (hA : 1 ≤ A) (hq : 1 ≤ q) :
    (1 : ℝ) / (A + q * (s + 1))
      ≤ (1 / q) * (Real.log (A + q * (s + 1)) - Real.log (A + q * s)) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < A + q * (s + 1) := by positivity
  have hpos' : (0 : ℝ) < A + q * s := by positivity
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (A + q * s) / (A + q * (s + 1)) by positivity)
  rw [Real.log_div (ne_of_gt hpos') (ne_of_gt hpos)] at h
  have hfrac : ((A : ℝ) + q * s) / (A + q * (s + 1)) - 1
      = -(q / (A + q * (s + 1))) := by
    field_simp
    ring
  rw [hfrac] at h
  have h2 : q / ((A : ℝ) + q * (s + 1))
      ≤ Real.log (A + q * (s + 1)) - Real.log (A + q * s) := by linarith
  have h3 : (1 : ℝ) / (A + q * (s + 1))
      = (1 / q) * (q / (A + q * (s + 1))) := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Telescoped AP harmonic bound over `t = 0..T`. -/
lemma ap_sum_le {A q : ℕ} (hA : 1 ≤ A) (hq : 1 ≤ q) (T : ℕ) :
    ∑ t ∈ Finset.Icc 0 T, (1 : ℝ) / (A + q * t)
      ≤ 1 / A + (1 / q) * (Real.log (A + q * T) - Real.log A) := by
  induction T with
  | zero =>
    simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _)]
    push_cast
    have hterm := ap_term_le hA hq (s := T)
    have hq0 : (0 : ℝ) ≤ 1 / q := by positivity
    calc (∑ t ∈ Finset.Icc 0 T, (1 : ℝ) / (A + q * t))
          + 1 / (A + q * (T + 1))
        ≤ (1 / A + (1 / q) * (Real.log (A + q * T) - Real.log A))
          + (1 / q) * (Real.log (A + q * (T + 1))
            - Real.log (A + q * T)) :=
          add_le_add ih hterm
      _ = 1 / A + (1 / q) * (Real.log (A + q * (T + 1))
            - Real.log A) := by ring

/-- Harmonic sum over one residue class mod `q` in `[A, B]` (5.25):
`∑_{M ∈ [A,B], M ≡ r (mod q)} 1/M ≤ 1/A + (1/q) log (B/A)`. -/
lemma harmonic_ap_le {A B q r : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (hq : 1 ≤ q) :
    ∑ M ∈ (Finset.Icc A B).filter (fun M => M ≡ r [MOD q]), (1 : ℝ) / M
      ≤ 1 / A + (1 / q) * Real.log (B / A) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hB0 : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le hA hAB
  have hinj : Set.InjOn (fun M => (M - A) / q)
      ↑((Finset.Icc A B).filter (fun M => M ≡ r [MOD q])) := by
    intro M₁ hM₁ M₂ hM₂ he
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      at hM₁ hM₂
    wlog hle : M₁ ≤ M₂ generalizing M₁ M₂ with H
    · exact (H he.symm hM₂ hM₁ (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : M₁ < M₂ := lt_of_le_of_ne hle hne
    have hdvd : q ∣ M₂ - M₁ :=
      (Nat.modEq_iff_dvd' hle).mp (hM₁.2.trans hM₂.2.symm)
    have hge : q ≤ M₂ - M₁ :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    have h1 : (M₁ - A + q) / q ≤ (M₂ - A) / q := by
      apply Nat.div_le_div_right
      omega
    have h2 : (M₁ - A + q) / q = (M₁ - A) / q + 1 := by
      have hmod := Nat.mod_lt (M₁ - A) hq
      have hdm := Nat.div_add_mod (M₁ - A) q
      refine Nat.div_eq_of_lt_le ?_ ?_
      · have : ((M₁ - A) / q + 1) * q = q * ((M₁ - A) / q) + q := by ring
        omega
      · have : ((M₁ - A) / q + 1 + 1) * q
            = q * ((M₁ - A) / q) + 2 * q := by ring
        omega
    have he' : (M₁ - A) / q = (M₂ - A) / q := he
    omega
  have hsum := Finset.sum_le_sum_of_injOn (fun M : ℕ => (M - A) / q) hinj
    (s := (Finset.Icc A B).filter (fun M => M ≡ r [MOD q]))
    (t := Finset.Icc 0 ((B - A) / q))
    (f := fun M : ℕ => (1 : ℝ) / M)
    (g := fun t : ℕ => (1 : ℝ) / (A + q * t)) ?_ ?_ ?_
  · refine le_trans hsum ?_
    refine le_trans (ap_sum_le hA hq ((B - A) / q)) ?_
    have hle : A + q * ((B - A) / q) ≤ B := by
      have h := Nat.mul_div_le (B - A) q
      omega
    have hlog : Real.log ((A : ℝ) + q * (((B - A) / q : ℕ) : ℝ)) - Real.log A
        ≤ Real.log (B / A) := by
      rw [Real.log_div (ne_of_gt hB0) (ne_of_gt hA0)]
      have hpos : (0 : ℝ) < (A : ℝ) + q * (((B - A) / q : ℕ) : ℝ) := by positivity
      have hmono : Real.log ((A : ℝ) + q * (((B - A) / q : ℕ) : ℝ)) ≤ Real.log B :=
        Real.log_le_log hpos (by exact_mod_cast hle)
      linarith
    have hq0 : (0 : ℝ) ≤ 1 / q := by positivity
    have := mul_le_mul_of_nonneg_left hlog hq0
    linarith
  · intro t ht
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨M, ⟨⟨hMA, hMB⟩, -⟩, rfl⟩ := ht
    simp only [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.sub_le_sub_right hMB A)⟩
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_Icc] at hM
    have hle : A + q * ((M - A) / q) ≤ M := by
      have h := Nat.mul_div_le (M - A) q
      omega
    have hpos : (0 : ℝ) < (A : ℝ) + q * (((M - A) / q : ℕ) : ℝ) := by positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  · intro t _ _
    positivity

/-- CRT: a class mod `2^k` and a class mod `3^j` combine into a
single class mod `2^k * 3^j`. -/
lemma crt_class {k j r₁ r₂ : ℕ} : ∃ r : ℕ, ∀ M : ℕ,
    (M ≡ r₁ [MOD 2 ^ k] ∧ M ≡ r₂ [MOD 3 ^ j])
      ↔ M ≡ r [MOD 2 ^ k * 3 ^ j] := by
  have hcop : Nat.Coprime (2 ^ k) (3 ^ j) :=
    Nat.Coprime.pow k j (by decide)
  obtain ⟨r, hr₁, hr₂⟩ := Nat.chineseRemainder hcop r₁ r₂
  refine ⟨r, fun M => ?_⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h₁.trans hr₁.symm, h₂.trans hr₂.symm⟩
  · intro h
    have h' := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr h
    exact ⟨h'.1.trans hr₁, h'.2.trans hr₂⟩

/-- Integer affine identity for the actual tuple:
`2^(b.sum) * Syr^[b.length] M = 3^(b.length) * M + offsetNum b`. -/
lemma tuple_affine_nat {b : List ℕ} {M : ℕ} (hM : Odd M)
    (hb : syrValList M b.length = b) :
    2 ^ b.sum * Syr^[b.length] M
      = 3 ^ b.length * M + offsetNum b := by
  have h := affVal_eq (syrValList M b.length) M
  rw [affVal_syrValList hM, syrValList_length, hb] at h
  have h' : ((2 ^ b.sum * Syr^[b.length] M : ℕ) : ℚ)
      = ((3 ^ b.length * M + offsetNum b : ℕ) : ℚ) := by
    push_cast
    linarith [h]
  exact_mod_cast h'

/-- Valuation class: odd `M, M'` with the same valuation tuple `b`
lie in one class mod `2^(b.sum + 1)` (the quotient `Syr^[b.length]`
is odd, so `3^(b.length) * M + offsetNum b ≡ 2^(b.sum)`). -/
lemma syrValList_class {b : List ℕ} {M M' : ℕ} (hM : Odd M)
    (hM' : Odd M') (hb : syrValList M b.length = b)
    (hb' : syrValList M' b.length = b) :
    M ≡ M' [MOD 2 ^ (b.sum + 1)] := by
  have key : ∀ N : ℕ, Odd N → syrValList N b.length = b →
      3 ^ b.length * N + offsetNum b ≡ 2 ^ b.sum [MOD 2 ^ (b.sum + 1)] := by
    intro N hN hbN
    rw [← tuple_affine_nat hN hbN]
    obtain ⟨t, ht⟩ := syr_iterate_odd hN b.length
    rw [ht]
    have hdvd : 2 ^ (b.sum + 1) ∣ 2 ^ b.sum * (2 * t + 1) - 2 ^ b.sum := by
      use t
      have h1 : 2 ^ b.sum * (2 * t + 1)
          = 2 ^ b.sum + t * 2 ^ (b.sum + 1) := by
        rw [pow_succ]; ring
      rw [h1, Nat.add_sub_cancel_left, Nat.mul_comm]
    exact ((Nat.modEq_iff_dvd' (by
      have : 2 ^ b.sum ≤ 2 ^ b.sum * (2 * t + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact this)).mpr hdvd).symm
  have h1 := key M hM hb
  have h2 := key M' hM' hb'
  have h3 : 3 ^ b.length * M ≡ 3 ^ b.length * M' [MOD 2 ^ (b.sum + 1)] :=
    Nat.ModEq.add_right_cancel' (offsetNum b) (h1.trans h2.symm)
  have hcop : Nat.gcd (2 ^ (b.sum + 1)) (3 ^ b.length) = 1 :=
    Nat.Coprime.pow (b.sum + 1) b.length (by decide)
  exact Nat.ModEq.cancel_left_of_coprime hcop h3

/-- Combined class for Lemma 5.3: given tuple `b` and class
`X mod 3^j`, all odd `M` with `syrValList M b.length = b` and
`M ≡ X [MOD 3^j]` lie in a single class mod `2^(b.sum+1) * 3^j`
(the class is nonempty iff some such `M` exists; stated via a
witness `M₀`). -/
lemma tuple_class_mod_mul {b : List ℕ} {j X M₀ : ℕ} (hM₀ : Odd M₀)
    (hb₀ : syrValList M₀ b.length = b) (hX₀ : M₀ ≡ X [MOD 3 ^ j]) :
    ∃ r : ℕ, ∀ M : ℕ, Odd M → syrValList M b.length = b →
      M ≡ X [MOD 3 ^ j] → M ≡ r [MOD 2 ^ (b.sum + 1) * 3 ^ j] := by
  obtain ⟨r, hr⟩ := crt_class (k := b.sum + 1) (j := j)
    (r₁ := M₀) (r₂ := X)
  refine ⟨r, fun M hM hb hX => (hr M).mp ⟨?_, hX⟩⟩
  exact (syrValList_class hM hM₀ hb hb₀).trans
    (Nat.ModEq.refl M₀)

/-! ### Proposition 1.11 (1.20), Chunk 5b: Lemma 5.3 (scratch_120g.lean, transplanted 2026-12-07) -/

def lastVal (b : List ℕ) : ℕ := b.getLast?.getD 0

/-- Tail bound via `geom_mgf` at `t = 1/2`. NOTE: the constant is
`(exp (1/2) / (2 - exp (1/2)))^m`; the variant with
`(1 / (2 - exp (1/2)))^m` is false (it is smaller by `exp (m/2)`, and
large-deviation rate at mean `a ≈ 5.69` beats it). -/
lemma tsum_tail_le (m : ℕ) (S : ℝ) :
    (∑' b : List ℕ, if b.length = m ∧ (∀ x ∈ b, 1 ≤ x) ∧ S < (b.sum : ℝ)
      then (1 / 2 : ℝ) ^ b.sum else 0)
      ≤ Real.exp (-(1 / 2) * S) * (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ m := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9, h2]
  have hmgf := geom_mgf (1 / 2) hexp m
  have hle : ∀ b : List ℕ, (if b.length = m ∧ (∀ x ∈ b, 1 ≤ x) ∧ S < (b.sum : ℝ)
        then (1 / 2 : ℝ) ^ b.sum else 0)
      ≤ Real.exp ((m : ℝ) - S / 2) * (if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
        then (1 / 2 : ℝ) ^ b.sum
          * Real.exp ((1 / 2) * ((b.sum : ℝ) - 2 * (m : ℝ))) else 0) := by
    intro b
    by_cases hb : b.length = m ∧ (∀ x ∈ b, 1 ≤ x) ∧ S < (b.sum : ℝ)
    · rw [ite_eq_left hb, ite_eq_left ⟨hb.1, hb.2.1⟩]
      have hexp1 : (1 : ℝ) ≤ Real.exp (((b.sum : ℝ) - S) / 2) :=
        Real.one_le_exp (by linarith [hb.2.2])
      have hmul : Real.exp ((m : ℝ) - S / 2)
            * Real.exp ((1 / 2) * ((b.sum : ℝ) - 2 * (m : ℝ)))
          = Real.exp (((b.sum : ℝ) - S) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hfactor : Real.exp ((m : ℝ) - S / 2)
            * ((1 / 2 : ℝ) ^ b.sum
              * Real.exp ((1 / 2) * ((b.sum : ℝ) - 2 * (m : ℝ))))
          = (1 / 2 : ℝ) ^ b.sum * Real.exp (((b.sum : ℝ) - S) / 2) := by
        calc Real.exp ((m : ℝ) - S / 2)
              * ((1 / 2 : ℝ) ^ b.sum
                * Real.exp ((1 / 2) * ((b.sum : ℝ) - 2 * (m : ℝ))))
            = (1 / 2 : ℝ) ^ b.sum * (Real.exp ((m : ℝ) - S / 2)
                * Real.exp ((1 / 2) * ((b.sum : ℝ) - 2 * (m : ℝ)))) := by ring
          _ = (1 / 2 : ℝ) ^ b.sum * Real.exp (((b.sum : ℝ) - S) / 2) := by
              rw [hmul]
      rw [hfactor]
      exact le_mul_of_one_le_right (by positivity) hexp1
    · rw [ite_eq_right hb]
      apply mul_nonneg (Real.exp_pos _).le
      split_ifs <;> positivity
  have hsumL : Summable (fun b : List ℕ =>
      if b.length = m ∧ (∀ x ∈ b, 1 ≤ x) ∧ S < (b.sum : ℝ)
        then (1 / 2 : ℝ) ^ b.sum else 0) :=
    Summable.of_nonneg_of_le (fun b => by split_ifs <;> positivity) hle
      (hmgf.1.mul_left _)
  have e1 : (Real.exp (-(1 / 2 : ℝ))) ^ m = Real.exp (-(m : ℝ) / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 : (Real.exp (1 / 2 : ℝ)) ^ m = Real.exp ((m : ℝ) / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : Real.exp ((m : ℝ) - S / 2) * Real.exp (-(m : ℝ) / 2)
      = Real.exp (-(1 / 2) * S) * Real.exp ((m : ℝ) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (∑' b : List ℕ, if b.length = m ∧ (∀ x ∈ b, 1 ≤ x) ∧ S < (b.sum : ℝ)
          then (1 / 2 : ℝ) ^ b.sum else 0)
      ≤ ∑' b : List ℕ, Real.exp ((m : ℝ) - S / 2)
          * (if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
            then (1 / 2 : ℝ) ^ b.sum
              * Real.exp ((1 / 2) * ((b.sum : ℝ) - 2 * (m : ℝ))) else 0) :=
        Summable.tsum_le_tsum hle hsumL (hmgf.1.mul_left _)
    _ = Real.exp ((m : ℝ) - S / 2)
          * (Real.exp (-(1 / 2)) / (2 - Real.exp (1 / 2))) ^ m := by
        rw [tsum_mul_left, hmgf.2]
    _ = (Real.exp ((m : ℝ) - S / 2) * Real.exp (-(m : ℝ) / 2))
          / (2 - Real.exp (1 / 2)) ^ m := by
        rw [div_pow, e1]; ring
    _ = (Real.exp (-(1 / 2) * S) * Real.exp ((m : ℝ) / 2))
          / (2 - Real.exp (1 / 2)) ^ m := by
        rw [hprod]
    _ = Real.exp (-(1 / 2) * S)
          * (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ m := by
        rw [div_pow, e2]; ring

lemma tsum_lastVal_le {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun b : List ℕ => if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
      then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) ∧
    (∑' b : List ℕ, if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
      then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) ≤ 4 := by
  set f : ℕ → ℝ := fun j => if 1 ≤ j then (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ j else 0
    with hf_def
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  have h1 : Summable (fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  have h0 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum1 : Summable (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) := by
    refine (h1.add h0).congr (fun j => ?_); ring
  have htsum1 : (∑' j : ℕ, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) = 4 := by
    have h := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    have heq : (∑' j : ℕ, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j)
        = ∑' j : ℕ, (((j + 1).choose 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j :=
      tsum_congr (fun j => by rw [Nat.choose_one_right]; push_cast; ring)
    rw [heq, h]; norm_num
  have hind : Summable (fun j : ℕ => if j = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro b hb
      simp only [Finset.mem_singleton] at hb
      rw [ite_eq_right hb])
  have hf_eq : f = fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j
      - (if j = 0 then (1 : ℝ) else 0) := by
    funext j
    by_cases hj : j = 0
    · subst hj; simp [hf_def]
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      show (if 1 ≤ j then (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ j else 0) = _
      rw [ite_eq_left hj1, ite_eq_right hj]; ring
  have hsumm_f : Summable f := by
    rw [hf_eq]; exact hsum1.sub hind
  have htsum_f : (∑' j : ℕ, f j) = 3 := by
    rw [hf_eq, Summable.tsum_sub hsum1 hind, htsum1, tsum_ite_eq]
    norm_num
  have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := by
    intro j
    show 0 ≤ (if 1 ≤ j then (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ j else 0)
    split_ifs <;> positivity
  have htp_nonneg : ∀ d : List ℕ, 0 ≤ tupleProb (m - 1) d := by
    intro d
    unfold tupleProb
    split_ifs <;> positivity
  have hG : Summable (fun p : ℕ × List ℕ => f p.1 * tupleProb (m - 1) p.2) :=
    Summable.mul_of_nonneg hsumm_f (summable_tupleProb _) hf_nonneg htp_nonneg
  have hi : Function.Injective
      (fun p : Function.support (fun p : ℕ × List ℕ =>
        f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) := by
    intro ⟨p, _⟩ ⟨q, _⟩ h
    dsimp only at h
    injection h with h1 h2
    exact Subtype.ext (Prod.ext h1 h2)
  have hf : Function.support (fun c : List ℕ =>
        if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
          then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0) ⊆
      Set.range (fun p : Function.support (fun p : ℕ × List ℕ =>
        f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) := by
    intro c hc
    have hne : (if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
        then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0) ≠ 0 := hc
    by_cases hcond : c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
    · obtain ⟨j, d, rfl⟩ : ∃ j d, c = j :: d := by
        cases c with
        | nil => simp at hcond; omega
        | cons j d => exact ⟨j, d, rfl⟩
      have hj : 1 ≤ j := hcond.2 j (by simp)
      have hdlen : d.length = m - 1 := by
        have h2 : (j :: d).length = m := hcond.1
        simp at h2; omega
      have hdpos : ∀ x ∈ d, 1 ≤ x :=
        fun x hx => hcond.2 x (List.mem_cons_of_mem j hx)
      have hGne : f j * tupleProb (m - 1) d ≠ 0 := by
        apply mul_ne_zero
        · show (if 1 ≤ j then (1 + (j : ℝ)) * (1 / 2 : ℝ) ^ j else 0) ≠ 0
          rw [ite_eq_left hj]; positivity
        · unfold tupleProb
          rw [ite_eq_left ⟨hdlen, hdpos⟩]
          positivity
      exact ⟨⟨(j, d), hGne⟩, rfl⟩
    · exact absurd (ite_eq_right hcond) hne
  have hfg : ∀ x : Function.support (fun p : ℕ × List ℕ =>
        f p.1 * tupleProb (m - 1) p.2),
      (if ((fun p : Function.support (fun p : ℕ × List ℕ =>
            f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) x).length = m
          ∧ (∀ y ∈ (fun p : Function.support (fun p : ℕ × List ℕ =>
            f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) x, 1 ≤ y)
        then (1 + (((fun p : Function.support (fun p : ℕ × List ℕ =>
            f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) x).head?.getD 0 : ℝ))
          * (1 / 2 : ℝ) ^ ((fun p : Function.support (fun p : ℕ × List ℕ =>
            f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) x).sum
        else 0)
      = f x.1.1 * tupleProb (m - 1) x.1.2 := by
    intro ⟨p, hp⟩
    have hpne : f p.1 * tupleProb (m - 1) p.2 ≠ 0 := hp
    obtain ⟨hfne, htpne⟩ := mul_ne_zero_iff.mp hpne
    have hj : 1 ≤ p.1 := by
      by_contra h
      apply hfne
      show (if 1 ≤ p.1 then (1 + (p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.1 else 0) = 0
      rw [ite_eq_right h]
    have hd : p.2.length = m - 1 ∧ (∀ x ∈ p.2, 1 ≤ x) := by
      by_contra h
      apply htpne
      unfold tupleProb
      rw [ite_eq_right h]
    show (if (p.1 :: p.2).length = m ∧ (∀ y ∈ p.1 :: p.2, 1 ≤ y)
        then (1 + ((p.1 :: p.2).head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ (p.1 :: p.2).sum
        else 0) = f p.1 * tupleProb (m - 1) p.2
    have hcond : (p.1 :: p.2).length = m ∧ (∀ y ∈ p.1 :: p.2, 1 ≤ y) := by
      constructor
      · simp [hd.1]; omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hj
        · exact hd.2 y hy
    rw [ite_eq_left hcond]
    show (1 + (p.1 : ℝ)) * (1 / 2 : ℝ) ^ (p.1 + p.2.sum)
      = f p.1 * tupleProb (m - 1) p.2
    have hfp : f p.1 = (1 + (p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.1 := by
      show (if 1 ≤ p.1 then (1 + (p.1 : ℝ)) * (1 / 2 : ℝ) ^ p.1 else 0) = _
      rw [ite_eq_left hj]
    have htp : tupleProb (m - 1) p.2 = (1 / 2 : ℝ) ^ p.2.sum := by
      unfold tupleProb
      rw [ite_eq_left hd]
    rw [hfp, htp, pow_add]; ring
  have hval : (∑' c : List ℕ, if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
        then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0)
      = ∑' p : ℕ × List ℕ, f p.1 * tupleProb (m - 1) p.2 :=
    tsum_eq_tsum_of_ne_zero_bij
      (fun p : Function.support (fun p : ℕ × List ℕ =>
        f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) hi hf hfg
  have hsumF' : Summable (fun c : List ℕ =>
      if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
        then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0) := by
    obtain ⟨s, hs⟩ := hG
    exact ⟨s, (hasSum_iff_hasSum_of_ne_zero_bij
      (fun p : Function.support (fun p : ℕ × List ℕ =>
        f p.1 * tupleProb (m - 1) p.2) => p.1.1 :: p.1.2) hi hf hfg).mpr hs⟩
  have htsumF' : (∑' c : List ℕ, if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
        then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0) = 3 := by
    rw [hval, ← Summable.tsum_mul_tsum hsumm_f (summable_tupleProb _) hG,
      htsum_f, tsum_tupleProb]
    norm_num
  have hrev : ∀ c : List ℕ,
      (if c.reverse.length = m ∧ (∀ x ∈ c.reverse, 1 ≤ x)
        then (1 + (lastVal c.reverse : ℝ)) * (1 / 2 : ℝ) ^ c.reverse.sum else 0)
      = (if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
        then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0) := by
    intro c
    have hpos : (∀ x ∈ c.reverse, 1 ≤ x) ↔ (∀ x ∈ c, 1 ≤ x) := by
      constructor <;> intro h x hx
      · exact h x (by rwa [List.mem_reverse])
      · exact h x (by rwa [List.mem_reverse] at hx)
    have hlast : lastVal c.reverse = c.head?.getD 0 := by
      unfold lastVal
      rw [List.getLast?_reverse]
    rw [List.length_reverse, List.sum_reverse, hlast]
    by_cases hc : c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
    · rw [ite_eq_left ⟨hc.1, hpos.mpr hc.2⟩, ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ⟨h.1, hpos.mp h.2⟩), ite_eq_right hc]
  let e : List ℕ ≃ List ℕ :=
    ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
  have hsumF : Summable (fun b : List ℕ =>
      if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
        then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) := by
    have hcomp : Summable ((fun b : List ℕ =>
        if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
          then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) ∘ e) := by
      have heq : ((fun b : List ℕ =>
            if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
              then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) ∘ e)
          = (fun c : List ℕ => if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
              then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0) :=
        funext hrev
      rw [heq]
      exact hsumF'
    exact (Equiv.summable_iff e).mp hcomp
  have htsumF : (∑' b : List ℕ, if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
        then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) = 3 := by
    calc (∑' b : List ℕ, if b.length = m ∧ (∀ x ∈ b, 1 ≤ x)
            then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0)
        = ∑' c : List ℕ, (if (e c).length = m ∧ (∀ x ∈ e c, 1 ≤ x)
            then (1 + (lastVal (e c) : ℝ)) * (1 / 2 : ℝ) ^ (e c).sum else 0) :=
          (Equiv.tsum_eq e _).symm
      _ = ∑' c : List ℕ, if c.length = m ∧ (∀ x ∈ c, 1 ≤ x)
            then (1 + (c.head?.getD 0 : ℝ)) * (1 / 2 : ℝ) ^ c.sum else 0 :=
          tsum_congr hrev
      _ = 3 := htsumF'
  exact ⟨hsumF, by rw [htsumF]; norm_num⟩


/-- The last valuation in `syrValList M (k+1)` is `syrVal (Syr^[k] M)`. -/
lemma lastVal_syrValList : ∀ (k M : ℕ),
    lastVal (syrValList M (k + 1)) = syrVal (Syr^[k] M) := by
  intro k
  induction k with
  | zero =>
    intro M
    simp [lastVal, syrValList]
  | succ k ih =>
    intro M
    have h1 : syrValList M (k + 1 + 1)
        = syrVal M :: syrValList (Syr M) (k + 1) := rfl
    have h2 : syrValList (Syr M) (k + 1)
        = syrVal (Syr M) :: syrValList (Syr (Syr M)) k := rfl
    rw [h1, h2]
    have h3 : lastVal (syrVal M :: syrVal (Syr M)
        :: syrValList (Syr (Syr M)) k)
        = lastVal (syrVal (Syr M) :: syrValList (Syr (Syr M)) k) := by
      simp [lastVal]
    rw [h3, ← h2, ih (Syr M)]
    congr 1

lemma alpha_coeff : (alpha - 1) / 100 = 1 / 100000 := by
  unfold alpha; norm_num

lemma exp100000_facts {x : ℝ} (hx : Real.exp 100000 ≤ x) :
    1 ≤ x ∧ 100000 ≤ Real.log x := by
  constructor
  · calc (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp 100000 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ x := hx
  · have h := Real.log_le_log (Real.exp_pos 100000) hx
    rwa [Real.log_exp] at h

lemma m₀_le_div {x : ℝ} (hx : 1 ≤ x) :
    (m₀ x : ℝ) ≤ Real.log x / 100000 := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  unfold m₀
  rw [alpha_coeff]
  have h := Nat.floor_le (show (0 : ℝ) ≤ 1 / 100000 * Real.log x by
    positivity)
  refine le_trans h (le_of_eq ?_)
  ring

lemma one_le_m₀_of_exp_le {x : ℝ} (hx : Real.exp 100000 ≤ x) :
    1 ≤ m₀ x := by
  obtain ⟨hx1, ht⟩ := exp100000_facts hx
  unfold m₀
  rw [alpha_coeff]
  apply Nat.le_floor
  have h1 : (1 : ℝ) ≤ Real.log x / 100000 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have heq : (1 : ℝ) / 100000 * Real.log x = Real.log x / 100000 := by ring
  rw [heq]
  exact_mod_cast h1

lemma pow_three_half_m₀_le {x : ℝ} (hx : Real.exp 100000 ≤ x) :
    (3 / 2 : ℝ) ^ (m₀ x) ≤ x / 2 := by
  obtain ⟨hx1, ht⟩ := exp100000_facts hx
  have hxpos : 0 < x := by linarith
  have hm := m₀_le_div hx1
  have hlog32nn : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hlog32 : Real.log (3 / 2) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have key : (m₀ x : ℝ) * Real.log (3 / 2) ≤ Real.log x - Real.log 2 := by
    calc (m₀ x : ℝ) * Real.log (3 / 2)
        ≤ (Real.log x / 100000) * (1 / 2) :=
          mul_le_mul hm hlog32 hlog32nn
            (div_nonneg (Real.log_nonneg hx1) (by norm_num))
      _ ≤ Real.log x - Real.log 2 := by linarith
  have e1 : (3 / 2 : ℝ) ^ (m₀ x)
      = Real.exp ((m₀ x : ℝ) * Real.log (3 / 2)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e2 : x / 2 = Real.exp (Real.log x - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log hxpos, Real.exp_log (by norm_num)]
  rw [e1, e2]
  exact Real.exp_le_exp.mpr key

lemma three_pow_mul_exp_le_sqrt {x : ℝ} {n : ℕ}
    (hx : Real.exp 100000 ≤ x) (hn : n ≤ n₀ x) :
    (3 : ℝ) ^ n * Real.exp ((Real.log x) ^ (7 / 10 : ℝ))
      ≤ Real.sqrt x := by
  obtain ⟨hx1, ht⟩ := exp100000_facts hx
  have hxpos : 0 < x := by linarith
  have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have htpos : 0 < Real.log x := by linarith
  have hlog2gt : (0.69 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hn₀ : (n₀ x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
    unfold n₀
    exact Nat.floor_le (div_nonneg hlognn (by positivity))
  have hn_real : (n : ℝ) ≤ Real.log x / (10 * Real.log 2) :=
    le_trans (by exact_mod_cast hn) hn₀
  have hlog3nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog3le : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hprod : (0.69 : ℝ) * Real.log x ≤ Real.log 2 * Real.log x :=
    mul_le_mul_of_nonneg_right hlog2gt.le hlognn
  have hnlog3 : (n : ℝ) * Real.log 3 ≤ 3 * Real.log x / 10 := by
    calc (n : ℝ) * Real.log 3
        ≤ (Real.log x / (10 * Real.log 2)) * 2 :=
          mul_le_mul hn_real hlog3le hlog3nn
            (div_nonneg hlognn (by positivity))
      _ ≤ 3 * Real.log x / 10 := by
          rw [div_mul_eq_mul_div,
            div_le_iff₀ (show (0 : ℝ) < 10 * Real.log 2 by positivity)]
          nlinarith [hprod, ht]
  have hge : (10 : ℝ) ≤ (Real.log x) ^ (3 / 10 : ℝ) := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (10 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((10 : ℝ) ^ 5) ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_natCast (10 : ℝ) 5,
            ← Real.rpow_mul (by norm_num)]
          congr 1; norm_num
      _ ≤ (Real.log x) ^ (3 / 10 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (by have h5 : (10 : ℝ) ^ 5 = 100000 := by norm_num
                rw [h5]; exact ht) (by norm_num)
  have hrpow : (Real.log x) ^ (7 / 10 : ℝ) ≤ Real.log x / 10 := by
    have hsplit : (Real.log x) ^ (7 / 10 : ℝ)
        = Real.log x / (Real.log x) ^ (3 / 10 : ℝ) := by
      have h := Real.rpow_sub htpos (1 : ℝ) (3 / 10)
      rw [show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num,
        Real.rpow_one] at h
      exact h
    rw [hsplit]
    exact div_le_div_of_nonneg_left hlognn (by norm_num) hge
  have key : (n : ℝ) * Real.log 3 + (Real.log x) ^ (7 / 10 : ℝ)
      ≤ Real.log x / 2 := by linarith
  have e1 : (3 : ℝ) ^ n * Real.exp ((Real.log x) ^ (7 / 10 : ℝ))
      = Real.exp ((n : ℝ) * Real.log 3
          + (Real.log x) ^ (7 / 10 : ℝ)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e2 : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]
    congr 1; ring
  rw [e1, e2]
  exact Real.exp_le_exp.mpr key

/-- Basic facts for a fiber element `M ∈ E'`. -/
lemma fiber_mem_basic {x : ℝ} {E : Finset ℕ} {M : ℕ}
    (hx : Real.exp 100000 ≤ x) (hM : M ∈ E' x E) :
    Odd M ∧ 1 ≤ M ∧
      Real.exp (-(Real.log x) ^ (7 / 10 : ℝ)) * (4 / 3) ^ (m₀ x) * x
        ≤ (M : ℝ) ∧
      (Syr^[m₀ x] M : ℝ) ≤ x ∧ x < (Syr^[m₀ x - 1] M : ℝ) := by
  have hm1 : 1 ≤ m₀ x := one_le_m₀_of_exp_le hx
  unfold E' at hM
  rw [Finset.mem_filter] at hM
  obtain ⟨hIcc, hodd, hfirst, -, hA1⟩ := hM
  have h1M : 1 ≤ M := (Finset.mem_Icc.mp hIcc).1
  obtain ⟨hpass, hbefore⟩ := firstPassTime_eq_nat_iff.mp hfirst
  exact ⟨hodd, h1M, hA1, hpass, hbefore (m₀ x - 1) (by omega)⟩

/-- Upper bound `M ≤ 2^{b.sum} x / 3^{m₀}` from the affine identity. -/
lemma fiber_upper {x : ℝ} {M : ℕ} {b : List ℕ}
    (hodd : Odd M) (hb : syrValList M (m₀ x) = b)
    (hblen : b.length = m₀ x) (hpass : (Syr^[m₀ x] M : ℝ) ≤ x) :
    (M : ℝ) ≤ (2 : ℝ) ^ b.sum * x / (3 : ℝ) ^ (m₀ x) := by
  have haff := tuple_affine_nat hodd (b := b) (M := M)
    (by rw [hblen]; exact hb)
  rw [hblen] at haff
  have haffR : (2 : ℝ) ^ b.sum * (Syr^[m₀ x] M : ℝ)
      = (3 : ℝ) ^ (m₀ x) * M + (offsetNum b : ℝ) := by
    exact_mod_cast haff
  have hle : (3 : ℝ) ^ (m₀ x) * M ≤ (2 : ℝ) ^ b.sum * x := by
    have h1 : (2 : ℝ) ^ b.sum * (Syr^[m₀ x] M : ℝ)
        ≤ (2 : ℝ) ^ b.sum * x :=
      mul_le_mul_of_nonneg_left hpass (by positivity)
    have h2 : (0 : ℝ) ≤ (offsetNum b : ℝ) := by positivity
    linarith
  rw [le_div_iff₀ (show (0 : ℝ) < (3 : ℝ) ^ (m₀ x) by positivity),
    mul_comm (M : ℝ) ((3 : ℝ) ^ (m₀ x))]
  exact hle

/-- Prefix tuple `b' = b.take (m-1)` facts. -/
lemma prefix_list_facts {M m : ℕ} {b : List ℕ} (hm1 : 1 ≤ m)
    (hb : syrValList M m = b) (hblen : b.length = m)
    (hbpos : ∀ j ∈ b, 1 ≤ j) :
    ∃ b' : List ℕ, b'.length = m - 1 ∧ (∀ j ∈ b', 1 ≤ j) ∧
      syrValList M (m - 1) = b' ∧ b.sum = b'.sum + lastVal b ∧
      lastVal b = syrVal (Syr^[m - 1] M) := by
  refine ⟨b.take (m - 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_take, hblen]
    exact Nat.min_eq_left (Nat.sub_le m 1)
  · intro j hj
    exact hbpos j (List.mem_of_mem_take hj)
  · have h := syrValList_take M (m - 1) 1
    rw [show m - 1 + 1 = m by omega, hb] at h
    exact h
  · obtain ⟨a, ha⟩ : ∃ a, b.drop (m - 1) = [a] := by
      apply List.length_eq_one_iff.mp
      rw [List.length_drop, hblen]
      omega
    have happ : b = b.take (m - 1) ++ [a] := by
      rw [← ha]
      exact (List.take_append_drop (m - 1) b).symm
    have hlast : lastVal b = a := by
      rw [happ]; simp [lastVal]
    conv_lhs => rw [happ]
    rw [List.sum_append, List.sum_singleton, hlast]
  · have h := lastVal_syrValList (m - 1) M
    rw [show m - 1 + 1 = m by omega, hb] at h
    exact h

/-- Key lower bounds: `2^{b.sum-lastVal} x/2 ≤ 3^{m₀-1} M` and
`2^{b.sum}/8 ≤ 3^{m₀-1} M` for a fiber element. -/
lemma fiber_prefix_keys {x : ℝ} {M : ℕ} {b : List ℕ}
    (hx : Real.exp 100000 ≤ x) (hodd : Odd M)
    (hb : syrValList M (m₀ x) = b) (hblen : b.length = m₀ x)
    (hbpos : ∀ j ∈ b, 1 ≤ j)
    (hbefore : x < (Syr^[m₀ x - 1] M : ℝ)) :
    (2 : ℝ) ^ (b.sum - lastVal b) * x / 2 ≤ (3 : ℝ) ^ (m₀ x - 1) * M ∧
      (2 : ℝ) ^ b.sum / 8 ≤ (3 : ℝ) ^ (m₀ x - 1) * M := by
  obtain ⟨b', hb'len, hb'pos, htake, hsum, hlast⟩ :=
    prefix_list_facts (one_le_m₀_of_exp_le hx) hb hblen hbpos
  have hbsum : b.sum - lastVal b = b'.sum := by omega
  rw [hbsum]
  have haff := tuple_affine_nat hodd (b := b') (M := M)
    (by rw [hb'len]; exact htake)
  rw [hb'len] at haff
  have haffR : (2 : ℝ) ^ b'.sum * (Syr^[m₀ x - 1] M : ℝ)
      = (3 : ℝ) ^ (m₀ x - 1) * M + (offsetNum b' : ℝ) := by
    exact_mod_cast haff
  have hoffset : (offsetNum b' : ℝ)
      ≤ (2 : ℝ) ^ b'.sum * (3 / 2) ^ (m₀ x - 1) := by
    have hQ : (offsetNum b' : ℚ)
        ≤ (2 : ℚ) ^ b'.sum * (3 / 2) ^ (m₀ x - 1) := by
      have h1 := affVal_eq b' 0
      have h2 : affVal b' 0 = syrOffset b' := by
        unfold affVal; simp
      rw [h2] at h1
      simp at h1
      have h3 := syrOffset_le b' hb'pos
      rw [hb'len] at h3
      rw [← h1]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hR : ((offsetNum b' : ℚ) : ℝ)
        ≤ (((2 : ℚ) ^ b'.sum * (3 / 2) ^ (m₀ x - 1) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    push_cast at hR
    exact hR
  have h32 : (3 / 2 : ℝ) ^ (m₀ x - 1) ≤ x / 2 :=
    le_trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (pow_three_half_m₀_le hx)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ b'.sum := by positivity
  have hS1 : (1 : ℝ) ≤ (Syr^[m₀ x - 1] M : ℝ) := by
    obtain ⟨k, hk⟩ := syr_iterate_odd hodd (m₀ x - 1)
    have h : 1 ≤ Syr^[m₀ x - 1] M := by omega
    exact_mod_cast h
  have key1 : (2 : ℝ) ^ b'.sum * x / 2 ≤ (3 : ℝ) ^ (m₀ x - 1) * M := by
    have h1 : (2 : ℝ) ^ b'.sum * x
        ≤ (2 : ℝ) ^ b'.sum * (Syr^[m₀ x - 1] M : ℝ) :=
      mul_le_mul_of_nonneg_left hbefore.le hP
    have h2 : (offsetNum b' : ℝ) ≤ (2 : ℝ) ^ b'.sum * (x / 2) :=
      le_trans hoffset (mul_le_mul_of_nonneg_left h32 hP)
    linarith
  have key2 : (2 : ℝ) ^ b.sum / 8 ≤ (3 : ℝ) ^ (m₀ x - 1) * M := by
    have h2l : (2 : ℝ) ^ lastVal b
        ≤ 4 * (Syr^[m₀ x - 1] M : ℝ) := by
      have hmul := syr_mul (Syr^[m₀ x - 1] M)
      rw [← hlast] at hmul
      have hSm_eq : Syr^[m₀ x] M = Syr (Syr^[m₀ x - 1] M) := by
        conv_lhs => rw [show m₀ x = (m₀ x - 1) + 1 by
          have h := one_le_m₀_of_exp_le hx; omega]
        exact Function.iterate_succ_apply' Syr (m₀ x - 1) M
      rw [← hSm_eq] at hmul
      have hmulR : (2 : ℝ) ^ lastVal b * (Syr^[m₀ x] M : ℝ)
          = 3 * (Syr^[m₀ x - 1] M : ℝ) + 1 := by
        exact_mod_cast hmul
      have hSm1 : (1 : ℝ) ≤ (Syr^[m₀ x] M : ℝ) := by
        obtain ⟨k, hk⟩ := syr_iterate_odd hodd (m₀ x)
        have h : 1 ≤ Syr^[m₀ x] M := by omega
        exact_mod_cast h
      have hle : (2 : ℝ) ^ lastVal b
          ≤ (2 : ℝ) ^ lastVal b * (Syr^[m₀ x] M : ℝ) :=
        le_mul_of_one_le_right (by positivity) hSm1
      linarith
    have hhalf : (2 : ℝ) ^ b'.sum * (Syr^[m₀ x - 1] M : ℝ) / 2
        ≤ (3 : ℝ) ^ (m₀ x - 1) * M := by
      have h32S : (3 / 2 : ℝ) ^ (m₀ x - 1)
          ≤ (Syr^[m₀ x - 1] M : ℝ) / 2 :=
        le_trans h32 (by linarith [hbefore.le])
      have h2 : (offsetNum b' : ℝ)
          ≤ (2 : ℝ) ^ b'.sum * ((Syr^[m₀ x - 1] M : ℝ) / 2) :=
        le_trans hoffset (mul_le_mul_of_nonneg_left h32S hP)
      linarith
    have hP2 : (2 : ℝ) ^ b'.sum * (2 : ℝ) ^ lastVal b
        = (2 : ℝ) ^ b.sum := by
      rw [← pow_add]; congr 1; omega
    have h3 : (2 : ℝ) ^ b.sum / 8
        ≤ (2 : ℝ) ^ b'.sum * (Syr^[m₀ x - 1] M : ℝ) / 2 := by
      have h4 : (2 : ℝ) ^ b'.sum * (2 : ℝ) ^ lastVal b
          ≤ (2 : ℝ) ^ b'.sum * (4 * (Syr^[m₀ x - 1] M : ℝ)) :=
        mul_le_mul_of_nonneg_left h2l hP
      rw [hP2] at h4
      linarith
    linarith
  exact ⟨key1, key2⟩

lemma lastVal_le_sum (b : List ℕ) : lastVal b ≤ b.sum := by
  unfold lastVal
  cases h : b.getLast? with
  | none => simp
  | some a =>
    simp only [Option.getD_some]
    exact List.single_le_sum (fun j _ => Nat.zero_le j) a
      (List.mem_of_getLast? h)

/-- All interval bounds for a fiber element. -/
lemma fiber_bounds_all {x : ℝ} {E : Finset ℕ} {M : ℕ} {b : List ℕ}
    (hx : Real.exp 100000 ≤ x) (hM : M ∈ E' x E)
    (hb : syrValList M (m₀ x) = b) (hblen : b.length = m₀ x)
    (hbpos : ∀ j ∈ b, 1 ≤ j) :
    Odd M ∧ 1 ≤ M ∧
      Real.exp (-(Real.log x) ^ (7 / 10 : ℝ)) * (4 / 3) ^ (m₀ x) * x
        ≤ (M : ℝ) ∧
      (M : ℝ) ≤ (2 : ℝ) ^ b.sum * x / (3 : ℝ) ^ (m₀ x) ∧
      (2 : ℝ) ^ (b.sum - lastVal b) * x / (2 * (3 : ℝ) ^ (m₀ x - 1))
        ≤ (M : ℝ) ∧
      (3 / 8 : ℝ) * (2 : ℝ) ^ b.sum / (3 : ℝ) ^ (m₀ x) ≤ (M : ℝ) := by
  obtain ⟨hodd, h1M, hA1, hpass, hbefore⟩ := fiber_mem_basic hx hM
  have hup := fiber_upper hodd hb hblen hpass
  obtain ⟨key1, key2⟩ := fiber_prefix_keys hx hodd hb hblen hbpos hbefore
  refine ⟨hodd, h1M, hA1, hup, ?_, ?_⟩
  · rw [div_le_iff₀ (show (0 : ℝ) < 2 * (3 : ℝ) ^ (m₀ x - 1)
      by positivity)]
    linarith [key1]
  · rw [div_le_iff₀ (show (0 : ℝ) < (3 : ℝ) ^ (m₀ x) by positivity)]
    have h3m : (3 : ℝ) ^ (m₀ x) = 3 * (3 : ℝ) ^ (m₀ x - 1) := by
      conv_lhs => rw [show m₀ x = (m₀ x - 1) + 1 by
        have h := one_le_m₀_of_exp_le hx; omega, pow_succ']
    rw [h3m]
    linarith [key2]

/-- Per-tuple fiber bound for Lemma 5.3 (A1 fix): the harmonic mass
of `E'` in one class mod `3^(n-m₀)` with fixed valuation tuple `b`
is `≤ K(1+lastVal b)2^{-b.sum}`, plus a regime-2 term
`K 3^n 2^{-b.sum}` when `2^{b.sum} > √x`. -/
lemma cN_fiber_le : ∃ K X₁ : ℝ, 0 < K ∧ ∀ (x : ℝ) (E : Finset ℕ) (n : ℕ)
    (X : ZMod (3 ^ (n - m₀ x))) (b : List ℕ), X₁ ≤ x →
    m₀ x ≤ n → n ≤ n₀ x → b.length = m₀ x → (∀ j ∈ b, 1 ≤ j) →
    (3 : ℝ) ^ (n - m₀ x) *
      ∑ M ∈ (E' x E).filter (fun M : ℕ =>
        ((M : ZMod (3 ^ (n - m₀ x))) = X) ∧ syrValList M (m₀ x) = b),
        (M : ℝ)⁻¹
      ≤ K * (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum
        + (if (x : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
           then K * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0) := by
  refine ⟨3, Real.exp 100000, by norm_num, ?_⟩
  intro x E n X b hx hm_le hn_le hblen hbpos
  obtain ⟨hx1, ht⟩ := exp100000_facts hx
  have hxpos : 0 < x := by linarith
  set A1 : ℝ := Real.exp (-(Real.log x) ^ (7 / 10 : ℝ))
    * (4 / 3) ^ (m₀ x) * x with hA1def
  set B1 : ℝ := (2 : ℝ) ^ b.sum * x / (3 : ℝ) ^ (m₀ x) with hB1def
  set A2 : ℝ := (2 : ℝ) ^ (b.sum - lastVal b) * x
    / (2 * (3 : ℝ) ^ (m₀ x - 1)) with hA2def
  set A3 : ℝ := (3 / 8 : ℝ) * (2 : ℝ) ^ b.sum / (3 : ℝ) ^ (m₀ x)
    with hA3def
  by_cases hF : ((E' x E).filter (fun M : ℕ =>
      ((M : ZMod (3 ^ (n - m₀ x))) = X)
        ∧ syrValList M (m₀ x) = b)).Nonempty
  · obtain ⟨M₀, hM₀⟩ := hF
    have hbound : ∀ M ∈ (E' x E).filter (fun M : ℕ =>
        ((M : ZMod (3 ^ (n - m₀ x))) = X)
          ∧ syrValList M (m₀ x) = b),
        Odd M ∧ 1 ≤ M ∧ A1 ≤ (M : ℝ) ∧ (M : ℝ) ≤ B1 ∧
          A2 ≤ (M : ℝ) ∧ A3 ≤ (M : ℝ) := by
      intro M hM
      rw [Finset.mem_filter] at hM
      obtain ⟨hME, -, hbM⟩ := hM
      exact fiber_bounds_all hx hME hbM hblen hbpos
    obtain ⟨hodd₀, h1M₀, -, hup₀, -, -⟩ := hbound M₀ hM₀
    have hM₀mem := hM₀
    rw [Finset.mem_filter] at hM₀mem
    obtain ⟨-, hZX₀, hbM₀⟩ := hM₀mem
    have hmod : ∀ M : ℕ, ((M : ZMod (3 ^ (n - m₀ x))) = X) →
        M ≡ X.val [MOD 3 ^ (n - m₀ x)] := by
      intro M hM
      have hval : ((X.val : ℕ) : ZMod (3 ^ (n - m₀ x))) = X :=
        @ZMod.natCast_zmod_val _ ⟨pow_ne_zero _ (by norm_num)⟩ X
      rw [← ZMod.natCast_eq_natCast_iff, hM]
      exact hval.symm
    obtain ⟨r, hr⟩ := tuple_class_mod_mul hodd₀ (b := b)
      (j := n - m₀ x) (X := X.val) (M₀ := M₀)
      (by rw [hblen]; exact hbM₀) (hmod M₀ hZX₀)
    set Anat : ℕ := max 1 (max ⌈A1⌉₊ (max ⌈A2⌉₊ ⌈A3⌉₊)) with hAnat
    set Bnat : ℕ := ⌈B1⌉₊ with hBnat
    have h1le : 1 ≤ Anat := by rw [hAnat]; omega
    have hA1le : ⌈A1⌉₊ ≤ Anat := by rw [hAnat]; omega
    have hA2le : ⌈A2⌉₊ ≤ Anat := by rw [hAnat]; omega
    have hA3le : ⌈A3⌉₊ ≤ Anat := by rw [hAnat]; omega
    have hAnat_pos : (0 : ℝ) < Anat := by
      have h : 0 < Anat := by omega
      exact_mod_cast h
    have hAnat_ge_A1 : A1 ≤ Anat :=
      le_trans (Nat.le_ceil A1) (by exact_mod_cast hA1le)
    have hAnat_ge_A2 : A2 ≤ Anat :=
      le_trans (Nat.le_ceil A2) (by exact_mod_cast hA2le)
    have hAnat_ge_A3 : A3 ≤ Anat :=
      le_trans (Nat.le_ceil A3) (by exact_mod_cast hA3le)
    have hsubset : (E' x E).filter (fun M : ℕ =>
          ((M : ZMod (3 ^ (n - m₀ x))) = X)
            ∧ syrValList M (m₀ x) = b)
        ⊆ (Finset.Icc Anat Bnat).filter
          (fun M => M ≡ r [MOD 2 ^ (b.sum + 1) * 3 ^ (n - m₀ x)]) := by
      intro M hM
      obtain ⟨hodd, h1M, hA1, hup, hA2, hA3⟩ := hbound M hM
      have hMmem := hM
      rw [Finset.mem_filter] at hMmem
      obtain ⟨-, hZX, hbM⟩ := hMmem
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hr M hodd (by rw [hblen]; exact hbM)
        (hmod M hZX)⟩
      · rw [hAnat]
        exact max_le h1M (max_le (Nat.ceil_le.mpr hA1)
          (max_le (Nat.ceil_le.mpr hA2) (Nat.ceil_le.mpr hA3)))
      · rw [hBnat]
        have h := le_trans hup (Nat.le_ceil B1)
        exact_mod_cast h
    have hAB : Anat ≤ Bnat := by
      have h := hsubset hM₀
      rw [Finset.mem_filter, Finset.mem_Icc] at h
      exact le_trans h.1.1 h.1.2
    have hsum_le : ∑ M ∈ (E' x E).filter (fun M : ℕ =>
          ((M : ZMod (3 ^ (n - m₀ x))) = X)
            ∧ syrValList M (m₀ x) = b), (M : ℝ)⁻¹
        ≤ 1 / (Anat : ℝ)
          + (1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
            * Real.log ((Bnat : ℝ) / (Anat : ℝ)) := by
      calc ∑ M ∈ (E' x E).filter (fun M : ℕ =>
              ((M : ZMod (3 ^ (n - m₀ x))) = X)
                ∧ syrValList M (m₀ x) = b), (M : ℝ)⁻¹
          = ∑ M ∈ (E' x E).filter (fun M : ℕ =>
              ((M : ZMod (3 ^ (n - m₀ x))) = X)
                ∧ syrValList M (m₀ x) = b), 1 / (M : ℝ) :=
            Finset.sum_congr rfl (fun M _ => by rw [one_div])
        _ ≤ ∑ M ∈ (Finset.Icc Anat Bnat).filter
              (fun M => M ≡ r [MOD 2 ^ (b.sum + 1) * 3 ^ (n - m₀ x)]),
              1 / (M : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset
              (fun M _ _ => by positivity)
        _ ≤ 1 / (Anat : ℝ)
            + (1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
              * Real.log ((Bnat : ℝ) / (Anat : ℝ)) :=
            harmonic_ap_le h1le hAB (Nat.one_le_iff_ne_zero.mpr (by simp))
    have hB1ge1 : (1 : ℝ) ≤ B1 :=
      le_trans (by exact_mod_cast h1M₀) hup₀
    have hBnat_le : (Bnat : ℝ) ≤ 2 * B1 := by
      have h1 := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ B1 by rw [hB1def]; positivity)
      rw [← hBnat] at h1
      linarith
    have h3m : (3 : ℝ) ^ (m₀ x) = 3 * (3 : ℝ) ^ (m₀ x - 1) := by
      conv_lhs => rw [show m₀ x = (m₀ x - 1) + 1 by
        have h := one_le_m₀_of_exp_le hx; omega, pow_succ']
    have hB1_le : B1 ≤ (2 : ℝ) ^ lastVal b * A2 := by
      have h2s : (2 : ℝ) ^ b.sum
          = (2 : ℝ) ^ (b.sum - lastVal b) * (2 : ℝ) ^ lastVal b := by
        rw [← pow_add]; congr 1
        have hl := lastVal_le_sum b; omega
      have heq : (2 : ℝ) ^ lastVal b * A2 = (3 / 2) * B1 := by
        rw [hA2def, hB1def, h2s, h3m]
        field_simp [pow_ne_zero _ (show (3 : ℝ) ≠ 0 by norm_num)]
      have hB1nn : (0 : ℝ) ≤ B1 := by rw [hB1def]; positivity
      linarith
    have hlog : Real.log ((Bnat : ℝ) / (Anat : ℝ))
        ≤ (lastVal b : ℝ) + 1 := by
      have hBA : (Bnat : ℝ) / (Anat : ℝ)
          ≤ (2 : ℝ) ^ (lastVal b + 1) := by
        rw [div_le_iff₀ hAnat_pos]
        calc (Bnat : ℝ) ≤ 2 * B1 := hBnat_le
          _ ≤ 2 * ((2 : ℝ) ^ lastVal b * A2) := by
              linarith [hB1_le]
          _ ≤ 2 * ((2 : ℝ) ^ lastVal b * (Anat : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hAnat_ge_A2
                (by positivity)
          _ = (2 : ℝ) ^ (lastVal b + 1) * (Anat : ℝ) := by
              rw [pow_succ]; ring
      have hBnat_pos : (0 : ℝ) < Bnat := by
        have h : 0 < Bnat := lt_of_lt_of_le (by omega) hAB
        exact_mod_cast h
      calc Real.log ((Bnat : ℝ) / (Anat : ℝ))
          ≤ Real.log ((2 : ℝ) ^ (lastVal b + 1)) :=
            Real.log_le_log (by positivity) hBA
        _ = ((lastVal b : ℝ) + 1) * Real.log 2 := by
            rw [Real.log_pow]; push_cast; ring
        _ ≤ (lastVal b : ℝ) + 1 := by
            have hlog2 : Real.log 2 ≤ 1 := by
              have h := Real.log_le_sub_one_of_pos
                (show (0 : ℝ) < 2 by norm_num)
              linarith
            calc ((lastVal b : ℝ) + 1) * Real.log 2
                ≤ ((lastVal b : ℝ) + 1) * 1 :=
                  mul_le_mul_of_nonneg_left hlog2 (by positivity)
              _ = (lastVal b : ℝ) + 1 := mul_one _
    have h3jpos : (0 : ℝ) < (3 : ℝ) ^ (n - m₀ x) := by positivity
    have hhalf_s : (1 / 2 : ℝ) ^ b.sum = 1 / (2 : ℝ) ^ b.sum := by
      rw [div_pow, one_pow]
    have hlogterm : (3 : ℝ) ^ (n - m₀ x)
        * ((1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
          * Real.log ((Bnat : ℝ) / (Anat : ℝ)))
        ≤ (1 / 2) * (1 + (lastVal b : ℝ)) * (1 / 2) ^ b.sum := by
      have h1 : (1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
            * Real.log ((Bnat : ℝ) / (Anat : ℝ))
          ≤ (1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
            * ((lastVal b : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 h3jpos.le
      refine le_trans h2 (le_of_eq ?_)
      push_cast
      rw [hhalf_s, pow_succ]
      field_simp [pow_ne_zero _ (show (2 : ℝ) ≠ 0 by norm_num),
        pow_ne_zero _ (show (3 : ℝ) ≠ 0 by norm_num)]
      ring
    have hA1pos : 0 < A1 := by rw [hA1def]; positivity
    have hA3pos : 0 < A3 := by rw [hA3def]; positivity
    have hinvterm : (3 : ℝ) ^ (n - m₀ x) * (1 / (Anat : ℝ))
        ≤ (1 / 2 : ℝ) ^ b.sum
          + (if x ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
             then 3 * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0) := by
      by_cases hreg : x ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
      · rw [ite_eq_left hreg]
        have h1 : (3 : ℝ) ^ (n - m₀ x) * (1 / (Anat : ℝ))
            ≤ (3 : ℝ) ^ (n - m₀ x) / A3 := by
          conv_rhs => rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le hA3pos hAnat_ge_A3) h3jpos.le
        refine le_trans h1 ?_
        have h2 : (3 : ℝ) ^ (n - m₀ x) / A3
            ≤ 3 * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum := by
          rw [div_le_iff₀ hA3pos]
          have h3n : (3 : ℝ) ^ n
              = (3 : ℝ) ^ (n - m₀ x) * (3 : ℝ) ^ (m₀ x) := by
            rw [← pow_add]; congr 1; omega
          rw [h3n, hhalf_s, hA3def]
          field_simp [pow_ne_zero _ (show (2 : ℝ) ≠ 0 by norm_num),
            pow_ne_zero _ (show (3 : ℝ) ≠ 0 by norm_num)]
          nlinarith [mul_pos h3jpos
            (mul_pos (show (0 : ℝ) < (2 : ℝ) ^ b.sum by positivity)
              (show (0 : ℝ) < (3 : ℝ) ^ (m₀ x) by positivity))]
        have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b.sum := by positivity
        linarith
      · rw [ite_eq_right hreg, add_zero]
        push Not at hreg
        have hsqrt : x ^ (1 / 2 : ℝ) = Real.sqrt x := by
          rw [Real.sqrt_eq_rpow]
        rw [hsqrt] at hreg
        have h1 : (3 : ℝ) ^ (n - m₀ x) * (1 / (Anat : ℝ))
            ≤ (3 : ℝ) ^ (n - m₀ x) / A1 := by
          conv_rhs => rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le hA1pos hAnat_ge_A1) h3jpos.le
        refine le_trans h1 ?_
        rw [div_le_iff₀ hA1pos]
        have hhalf_ge : (1 : ℝ) / Real.sqrt x ≤ (1 / 2 : ℝ) ^ b.sum := by
          rw [hhalf_s]
          exact one_div_le_one_div_of_le (by positivity) hreg
        refine le_trans ?_
          (mul_le_mul_of_nonneg_right hhalf_ge hA1pos.le)
        rw [one_div, inv_mul_eq_div,
          le_div_iff₀ (Real.sqrt_pos.mpr hxpos)]
        have h3j_le : (3 : ℝ) ^ (n - m₀ x) ≤ (3 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le n _)
        have hexp := three_pow_mul_exp_le_sqrt hx hn_le
        have h3jexp : (3 : ℝ) ^ (n - m₀ x)
            * Real.exp ((Real.log x) ^ (7 / 10 : ℝ))
            ≤ Real.sqrt x :=
          le_trans (mul_le_mul_of_nonneg_right h3j_le
            (Real.exp_pos _).le) hexp
        have hA1eq : A1 = (4 / 3) ^ (m₀ x) * x
            / Real.exp ((Real.log x) ^ (7 / 10 : ℝ)) := by
          rw [hA1def, Real.exp_neg, div_eq_mul_inv]; ring
        rw [hA1eq, le_div_iff₀ (Real.exp_pos _)]
        calc (3 : ℝ) ^ (n - m₀ x) * Real.sqrt x
              * Real.exp ((Real.log x) ^ (7 / 10 : ℝ))
            = ((3 : ℝ) ^ (n - m₀ x)
                * Real.exp ((Real.log x) ^ (7 / 10 : ℝ)))
              * Real.sqrt x := by ring
          _ ≤ Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_right h3jexp (Real.sqrt_nonneg x)
          _ = x := Real.mul_self_sqrt hxpos.le
          _ ≤ (4 / 3) ^ (m₀ x) * x := by
              have h43 : (1 : ℝ) ≤ (4 / 3) ^ (m₀ x) :=
                one_le_pow₀ (by norm_num)
              calc x = 1 * x := by ring
                _ ≤ (4 / 3) ^ (m₀ x) * x :=
                    mul_le_mul_of_nonneg_right h43 hxpos.le
    calc (3 : ℝ) ^ (n - m₀ x)
          * ∑ M ∈ (E' x E).filter (fun M : ℕ =>
              ((M : ZMod (3 ^ (n - m₀ x))) = X)
                ∧ syrValList M (m₀ x) = b), (M : ℝ)⁻¹
        ≤ (3 : ℝ) ^ (n - m₀ x)
            * (1 / (Anat : ℝ)
              + (1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
                * Real.log ((Bnat : ℝ) / (Anat : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le h3jpos.le
      _ = (3 : ℝ) ^ (n - m₀ x) * (1 / (Anat : ℝ))
          + (3 : ℝ) ^ (n - m₀ x)
            * ((1 / ((2 ^ (b.sum + 1) * 3 ^ (n - m₀ x) : ℕ) : ℝ))
              * Real.log ((Bnat : ℝ) / (Anat : ℝ))) := by ring
      _ ≤ ((1 / 2 : ℝ) ^ b.sum
            + (if x ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
               then 3 * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0))
          + (1 / 2) * (1 + (lastVal b : ℝ)) * (1 / 2) ^ b.sum :=
          add_le_add hinvterm hlogterm
      _ ≤ 3 * (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum
          + (if x ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
             then 3 * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0) := by
          have hpos_s : (0 : ℝ) < (1 / 2 : ℝ) ^ b.sum := by positivity
          have hprod : (0 : ℝ)
              ≤ (lastVal b : ℝ) * (1 / 2 : ℝ) ^ b.sum :=
            mul_nonneg (by positivity) hpos_s.le
          split_ifs <;> nlinarith [hpos_s.le, hprod]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp only [Finset.sum_empty, mul_zero]
    split_ifs <;> positivity


/-- Regime-2 factor: `3^n` times the Chernoff tail at
`S = log x / (2 log 2)` is at most `1` for `n ≤ n₀ x`. -/
lemma regime2_factor_le {x : ℝ} {n : ℕ} (hx : Real.exp 100000 ≤ x)
    (hn : n ≤ n₀ x) :
    (3 : ℝ) ^ n * (Real.exp (-(1 / 2) * (Real.log x / (2 * Real.log 2)))
      * (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ (m₀ x)) ≤ 1 := by
  obtain ⟨hx1, ht⟩ := exp100000_facts hx
  have hlog2gt : (0.69 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2lt : Real.log 2 < (0.7 : ℝ) :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog27 : Real.log 2.7 ≤ 1.05 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2.7 / 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have hlog3 : Real.log 3 ≤ 1.2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2.7 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have hn₀ : (n₀ x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
    unfold n₀
    exact Nat.floor_le (by positivity)
  have hnR : (n : ℝ) ≤ Real.log x / (10 * Real.log 2) :=
    le_trans (by exact_mod_cast hn) hn₀
  have hm := m₀_le_div hx1
  have hratio : Real.exp (1 / 2) / (2 - Real.exp (1 / 2)) ≤ 5 := by
    have he : Real.exp (1 / 2 : ℝ) ≤ 1.65 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [div_le_iff₀ (by linarith [Real.exp_pos (1 / 2 : ℝ)])]
    linarith
  have hratiopos : (0 : ℝ) < Real.exp (1 / 2) / (2 - Real.exp (1 / 2)) := by
    apply div_pos (Real.exp_pos _)
    have he : Real.exp (1 / 2 : ℝ) ≤ 1.65 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith

  have hlogratio : Real.log (Real.exp (1 / 2) / (2 - Real.exp (1 / 2)))
      ≤ 2 := by
    refine le_trans (Real.log_le_log hratiopos hratio) ?_
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 2.7 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith
  have hlog3nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have key : (n : ℝ) * Real.log 3
      + (-(1 / 2) * (Real.log x / (2 * Real.log 2)))
      + (m₀ x : ℝ)
        * Real.log (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ≤ 0 := by
    have h1 : (n : ℝ) * Real.log 3
        ≤ (Real.log x / (10 * Real.log 2)) * 1.2 :=
      mul_le_mul hnR hlog3 hlog3nn (by positivity)
    have h2 : (m₀ x : ℝ)
        * Real.log (Real.exp (1 / 2) / (2 - Real.exp (1 / 2)))
        ≤ (Real.log x / 100000) * 2 := by
      apply mul_le_mul hm hlogratio _ (by positivity)
      -- log ratio ≥ 0 since ratio ≥ 1
      apply Real.log_nonneg
      rw [le_div_iff₀ (by
        have he : Real.exp (1 / 2 : ℝ) ≤ 1.65 := by
          have h := Real.exp_one_lt_d9
          have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith)]
      have he1 : (1 : ℝ) ≤ Real.exp (1 / 2) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by norm_num)
      linarith
    have h3 : (Real.log x / (10 * Real.log 2)) * 1.2
        ≤ Real.log x * (1.2 / (10 * 0.69)) := by
      have heq1 : (Real.log x / (10 * Real.log 2)) * 1.2
          = (Real.log x * 1.2) / (10 * Real.log 2) := by ring
      have heq2 : Real.log x * (1.2 / (10 * 0.69))
          = (Real.log x * 1.2) / (10 * 0.69) := by ring
      rw [heq1, heq2]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith)
    have h4 : Real.log x / (4 * Real.log 2) ≥ Real.log x / (4 * 0.7) := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      nlinarith [hlog2lt]
    have heq3 : (1 / 2 : ℝ) * (Real.log x / (2 * Real.log 2))
        = Real.log x / (4 * Real.log 2) := by ring
    have h5 : Real.log x * (1.2 / (10 * 0.69)) ≤ Real.log x / 5 := by
      have : Real.log x * (1.2 / (10 * 0.69)) = Real.log x * (12 / 69) := by
        ring
      rw [this]
      nlinarith [ht]
    have h6 : Real.log x / (4 * 0.7) ≥ Real.log x / 3 := by
      have : Real.log x / (4 * 0.7) = Real.log x * (10 / 28) := by ring
      rw [this]
      nlinarith [ht]
    nlinarith [ht, h1, h2, h3, h4, heq3, h5, h6]
  have e1 : (3 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e2 : (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ (m₀ x)
      = Real.exp ((m₀ x : ℝ)
        * Real.log (Real.exp (1 / 2) / (2 - Real.exp (1 / 2)))) := by
    rw [Real.exp_nat_mul, Real.exp_log hratiopos]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  have key' : (n : ℝ) * Real.log 3
      + (-(1 / 2) * (Real.log x / (2 * Real.log 2))
        + (m₀ x : ℝ)
          * Real.log (Real.exp (1 / 2) / (2 - Real.exp (1 / 2)))) ≤ 0 := by
    linarith [key]
  refine le_trans (Real.exp_le_exp.mpr key') (by simp)


/-- Lemma 5.3: `c_n(X) ≪ 1` uniformly in `E, X` and
`m₀ x ≤ n ≤ n₀ x`, for large `x`. (Paper's final sum corrected:
keep `2^{-b.sum}(1+b_{m₀})`, regime-2 `3^n` term via Chernoff
tail — audit flag A1.) -/
theorem lemma_5_3 : ∃ C X₀ : ℝ, 0 < C ∧ ∀ (x : ℝ) (E : Finset ℕ) (n : ℕ)
    (X : ZMod (3 ^ (n - m₀ x))), X₀ ≤ x → m₀ x ≤ n → n ≤ n₀ x →
    cN x E n X ≤ C := by
  obtain ⟨K, X₁, hK, hfiber⟩ := cN_fiber_le
  refine ⟨5 * K, max X₁ (Real.exp 100000), by positivity, ?_⟩
  intro x E n X hx hm₀n hn₀
  have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp 100000 ≤ x := le_trans (le_max_right _ _) hx
  have hm₀1 : 1 ≤ m₀ x := one_le_m₀_of_exp_le hxexp
  set F := (E' x E).filter
    (fun M : ℕ => ((M : ZMod (3 ^ (n - m₀ x))) = X)) with hF
  set g : ℕ → List ℕ := fun M => syrValList M (m₀ x) with hg
  have hsplit : ∑ M ∈ F, (M : ℝ)⁻¹
      = ∑ b ∈ F.image g, ∑ M ∈ F.filter (fun M => g M = b), (M : ℝ)⁻¹ := by
    exact ((Finset.sum_fiberwise_of_maps_to
      (fun M hM => Finset.mem_image_of_mem g hM))
      (fun M : ℕ => (M : ℝ)⁻¹)).symm
  have hfiber_eq : ∀ b : List ℕ, F.filter (fun M => g M = b)
      = (E' x E).filter (fun M : ℕ =>
          ((M : ZMod (3 ^ (n - m₀ x))) = X) ∧ syrValList M (m₀ x) = b) := by
    intro b
    ext M
    simp only [hF, Finset.mem_filter, hg]
    tauto
  unfold cN
  rw [← hF, hsplit, Finset.mul_sum]

  have hb_facts : ∀ b ∈ F.image g, b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j) := by
    intro b hb
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hb
    rw [hF, Finset.mem_filter] at hM
    have hModd : Odd M := by
      have := hM.1
      unfold E' at this
      rw [Finset.mem_filter] at this
      exact this.2.1
    exact ⟨syrValList_length M (m₀ x), syrValList_pos hModd (m₀ x)⟩
  have hterm : ∀ b ∈ F.image g,
      (3 : ℝ) ^ (n - m₀ x) * ∑ M ∈ F.filter (fun M => g M = b), (M : ℝ)⁻¹
        ≤ K * (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum
          + (if (x : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
             then K * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0) := by
    intro b hb
    obtain ⟨hlen, hpos⟩ := hb_facts b hb
    rw [hfiber_eq b]
    exact hfiber x E n X b hx1 hm₀n hn₀ hlen hpos
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib]
  have hfirst : ∑ b ∈ F.image g,
        K * (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum ≤ 4 * K := by
    obtain ⟨hsum, hle⟩ := tsum_lastVal_le hm₀1
    have h1 : ∑ b ∈ F.image g,
          K * (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum
        = K * ∑ b ∈ F.image g,
          (if b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j)
           then (1 + (lastVal b : ℝ)) * (1 / 2 : ℝ) ^ b.sum else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hlen, hpos⟩ := hb_facts b hb
      rw [ite_eq_left ⟨hlen, hpos⟩]
      ring
    rw [h1]
    have h2 := Summable.sum_le_tsum (F.image g)
      (fun b _ => by split_ifs <;> positivity) hsum
    nlinarith [hle, h2, hK]

  have hsecond : ∑ b ∈ F.image g,
        (if (x : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
         then K * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0) ≤ K := by
    obtain ⟨hx1', ht⟩ := exp100000_facts hxexp
    have hxpos : (0 : ℝ) < x := by linarith
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hcond : ∀ b : List ℕ, (x : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
        → Real.log x / (2 * Real.log 2) < (b.sum : ℝ) := by
      intro b hb
      have h := Real.log_lt_log (by positivity : (0:ℝ) < x ^ (1/2:ℝ)) hb
      rw [Real.log_rpow hxpos, Real.log_pow] at h
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [h]
    have h1 : ∑ b ∈ F.image g,
          (if (x : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
           then K * (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ b.sum else 0)
        ≤ K * (3 : ℝ) ^ n * ∑ b ∈ F.image g,
          (if b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j)
             ∧ Real.log x / (2 * Real.log 2) < (b.sum : ℝ)
           then (1 / 2 : ℝ) ^ b.sum else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hlen, hpos⟩ := hb_facts b hb
      by_cases hc : (x : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ b.sum
      · rw [ite_eq_left hc, ite_eq_left ⟨hlen, hpos, hcond b hc⟩]
      · rw [ite_eq_right hc]
        split_ifs <;> positivity
    refine le_trans h1 ?_
    have htail := tsum_tail_le (m₀ x) (Real.log x / (2 * Real.log 2))
    have hsum_tail : Summable (fun b : List ℕ =>
        if b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j)
          ∧ Real.log x / (2 * Real.log 2) < (b.sum : ℝ)
        then (1 / 2 : ℝ) ^ b.sum else 0) := by
      apply summable_of_le_tupleProb
      · intro b; split_ifs <;> positivity
      · intro b
        unfold tupleProb
        split_ifs with h1 h2 <;>
          first
            | exact le_refl _
            | exact absurd ⟨h1.1, h1.2.1⟩ h2
            | positivity
    have h2 := Summable.sum_le_tsum (F.image g)
      (fun b _ => by split_ifs <;> positivity) hsum_tail
    have h3 : K * (3 : ℝ) ^ n * ∑ b ∈ F.image g,
          (if b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j)
             ∧ Real.log x / (2 * Real.log 2) < (b.sum : ℝ)
           then (1 / 2 : ℝ) ^ b.sum else 0)
        ≤ K * ((3 : ℝ) ^ n
          * (Real.exp (-(1 / 2) * (Real.log x / (2 * Real.log 2)))
            * (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ (m₀ x))) := by
      have h4 : ∑ b ∈ F.image g,
            (if b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j)
               ∧ Real.log x / (2 * Real.log 2) < (b.sum : ℝ)
             then (1 / 2 : ℝ) ^ b.sum else 0)
          ≤ Real.exp (-(1 / 2) * (Real.log x / (2 * Real.log 2)))
            * (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ (m₀ x) :=
        le_trans h2 htail
      have h5 : K * (3 : ℝ) ^ n * ∑ b ∈ F.image g,
            (if b.length = m₀ x ∧ (∀ j ∈ b, 1 ≤ j)
               ∧ Real.log x / (2 * Real.log 2) < (b.sum : ℝ)
             then (1 / 2 : ℝ) ^ b.sum else 0)
          ≤ K * (3 : ℝ) ^ n
            * (Real.exp (-(1 / 2) * (Real.log x / (2 * Real.log 2)))
              * (Real.exp (1 / 2) / (2 - Real.exp (1 / 2))) ^ (m₀ x)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      refine le_trans h5 (le_of_eq ?_)
      ring
    refine le_trans h3 ?_
    have h6 := regime2_factor_le hxexp hn₀
    nlinarith [h6, hK]
  linarith [hfirst, hsecond]

/-! ### Proposition 1.11 (1.20), Chunk 6: equation (5.20) (scratch_120h.lean, transplanted 2026-12-07) -/

/-- `Z` of (5.21): `∑_{M ∈ E'} 3^{m₀} · P(Syrac(Z/3^{m₀}) = M mod 3^{m₀}) / M`. -/
noncomputable def Zval (x : ℝ) (E : Finset ℕ) : ℝ :=
  ∑ M ∈ E' x E, 3 ^ (m₀ x) * syracProb (m₀ x) ((M : ZMod (3 ^ (m₀ x)))) / M

/-- Per-`n` good-tuple expectation `∑_{a ∈ 𝒜} tupleProb · c_n(F(a))`,
the quantity (5.20) evaluates (before the `1/(((α-1)/2) log y)` factor). -/
noncomputable def goodSum (x : ℝ) (E : Finset ℕ) (n : ℕ) : ℝ :=
  ∑' a : List ℕ, if fpGoodTuple x (n - m₀ x) a then
    tupleProb (n - m₀ x) a * cN x E n (syrOffsetResidue a (n - m₀ x)) else 0

/-- Oscillation applied to a bounded test function: replacing `p` by its
class averages mod `3^m` changes `∑ c·p` by at most `sup|c| · osc m n p`. -/
lemma osc_apply_le {m n : ℕ} (c p : ZMod (3 ^ n) → ℝ) {B : ℝ}
    (hc : ∀ Y, |c Y| ≤ B) :
    |(∑ Y, c Y * p Y) - ∑ Y, c Y * ((1 / 3 : ℝ) ^ (n - m) *
      ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
        p Y')| ≤ B * osc m n p := by
  have hdiff : (∑ Y, c Y * p Y) - ∑ Y, c Y * ((1 / 3 : ℝ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          p Y')
      = ∑ Y, c Y * (p Y - (1 / 3 : ℝ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          p Y') := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun Y _ => by ring
  rw [hdiff, osc]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc Y) (abs_nonneg _)

lemma cN_nonneg (x : ℝ) (E : Finset ℕ) (n : ℕ) (X : ZMod (3 ^ (n - m₀ x))) :
    0 ≤ cN x E n X := by
  unfold cN
  positivity

/-- Class average of `syracProb k` mod `3^m` via marginal consistency
(audit flag A4: `syracProb_marginal` in TaoFourier). -/
lemma syracProb_avg_eq {m k : ℕ} (hmk : m ≤ k) (Y : ZMod (3 ^ k)) :
    (1 / 3 : ℝ) ^ (k - m) *
      ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
        syracProb k Y'
    = (1 / 3 : ℝ) ^ (k - m) *
        syracProb m (((Y.val % 3 ^ m : ℕ)) : ZMod (3 ^ m)) := by
  congr 1
  have hval : (((Y.val % 3 ^ m : ℕ)) : ZMod (3 ^ m)).val = Y.val % 3 ^ m :=
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity))
  rw [← syracProb_marginal hmk (((Y.val % 3 ^ m : ℕ)) : ZMod (3 ^ m)), hval]

/-- Residue of `M` mod `3^k`, reduced mod `3^m`, is `M` mod `3^m`. -/
lemma cast_val_mod_cast {m k M : ℕ} (hmk : m ≤ k) :
    (((M : ZMod (3 ^ k)).val % 3 ^ m : ℕ) : ZMod (3 ^ m))
      = (M : ZMod (3 ^ m)) := by
  have h1 : (M : ZMod (3 ^ k)).val = M % 3 ^ k := ZMod.val_natCast (3 ^ k) M
  have h2 : M % 3 ^ k % 3 ^ m = M % 3 ^ m :=
    Nat.mod_mod_of_dvd M (pow_dvd_pow 3 hmk)
  rw [h1, h2]
  exact ZMod.natCast_mod M (3 ^ m)

/-- `∑_X c_n(X) · (class average of syracProb (n-m₀) at X) = Z` (5.21):
unfold `cN`, swap sums, each `M ∈ E'` counted once with
`3^(n-m₀) · 3^(2m₀-n) = 3^m₀`. -/
lemma sum_cN_avg_eq_Zval (x : ℝ) (E : Finset ℕ) (n : ℕ)
    (h2m : 2 * m₀ x ≤ n) :
    (∑ X : ZMod (3 ^ (n - m₀ x)), cN x E n X *
      ((1 / 3 : ℝ) ^ ((n - m₀ x) - m₀ x) *
        ∑ Y' ∈ Finset.univ.filter
          (fun Y' => Y'.val % 3 ^ (m₀ x) = X.val % 3 ^ (m₀ x)),
          syracProb (n - m₀ x) Y')) = Zval x E := by
  have hmk : m₀ x ≤ n - m₀ x := by omega
  have hcoeff : (3 : ℝ) ^ (n - m₀ x) * (1 / 3 : ℝ) ^ ((n - m₀ x) - m₀ x)
      = 3 ^ (m₀ x) := by
    have hsplit : (3 : ℝ) ^ (n - m₀ x)
        = 3 ^ (m₀ x) * 3 ^ ((n - m₀ x) - m₀ x) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, div_pow, one_pow]
    field_simp
  have hterm : ∀ X : ZMod (3 ^ (n - m₀ x)), cN x E n X *
        ((1 / 3 : ℝ) ^ ((n - m₀ x) - m₀ x) *
          ∑ Y' ∈ Finset.univ.filter
            (fun Y' => Y'.val % 3 ^ (m₀ x) = X.val % 3 ^ (m₀ x)),
            syracProb (n - m₀ x) Y')
      = ∑ M ∈ E' x E, if (M : ZMod (3 ^ (n - m₀ x))) = X then
          3 ^ (m₀ x) * syracProb (m₀ x) ((M : ZMod (3 ^ (m₀ x)))) / M
        else 0 := by
    intro X
    rw [syracProb_avg_eq hmk X, cN, Finset.sum_filter, mul_assoc,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hMX : (M : ZMod (3 ^ (n - m₀ x))) = X
    · rw [ite_eq_left hMX, ite_eq_left hMX, ← hMX, cast_val_mod_cast hmk,
        div_eq_mul_inv, ← hcoeff]
      ring
    · rw [ite_eq_right hMX, ite_eq_right hMX]; ring
  rw [Finset.sum_congr rfl (fun X _ => hterm X), Finset.sum_comm]
  unfold Zval
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (M : ZMod (3 ^ (n - m₀ x)))]
  simp

lemma Zval_nonneg (x : ℝ) (E : Finset ℕ) : 0 ≤ Zval x E := by
  unfold Zval
  refine Finset.sum_nonneg fun M _ => ?_
  exact div_nonneg (mul_nonneg (by positivity) (syracProb_nonneg _ _))
    (by positivity)

/-- `cN` with the level explicit, for transport along `2*m₀ - m₀ = m₀`. -/
noncomputable def cN' (x : ℝ) (E : Finset ℕ) (k : ℕ) (X : ZMod (3 ^ k)) : ℝ :=
  3 ^ k * ∑ M ∈ (E' x E).filter (fun M : ℕ => ((M : ZMod (3 ^ k)) = X)),
    (M : ℝ)⁻¹

lemma cN_eq_cN' (x : ℝ) (E : Finset ℕ) (n : ℕ)
    (X : ZMod (3 ^ (n - m₀ x))) : cN x E n X = cN' x E (n - m₀ x) X := rfl

lemma cN'_cast {x : ℝ} {E : Finset ℕ} {k m : ℕ} (h : k = m)
    (X : ZMod (3 ^ m)) : cN' x E k (h.symm ▸ X) = cN' x E m X := by
  subst h; rfl

/-- `Z = ∑_X c'_{m₀}(X) · syracProb m₀ X`, for the `Z = O(1)` bound
(`c'_{m₀}(X) = cN x E (2*m₀) (transport X) ≤ C` by Lemma 5.3). -/
lemma Zval_eq_sum_cN' (x : ℝ) (E : Finset ℕ) :
    Zval x E = ∑ X : ZMod (3 ^ (m₀ x)),
      cN' x E (m₀ x) X * syracProb (m₀ x) X := by
  have hterm : ∀ X : ZMod (3 ^ (m₀ x)),
      cN' x E (m₀ x) X * syracProb (m₀ x) X
      = ∑ M ∈ E' x E, if (M : ZMod (3 ^ (m₀ x))) = X then
          3 ^ (m₀ x) * syracProb (m₀ x) ((M : ZMod (3 ^ (m₀ x)))) / M
        else 0 := by
    intro X
    unfold cN'
    rw [Finset.sum_filter, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hMX : (M : ZMod (3 ^ (m₀ x))) = X
    · rw [ite_eq_left hMX, ite_eq_left hMX, ← hMX, div_eq_mul_inv]; ring
    · rw [ite_eq_right hMX, ite_eq_right hMX]; ring
  rw [Finset.sum_congr rfl (fun X _ => hterm X), Finset.sum_comm]
  unfold Zval
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (M : ZMod (3 ^ (m₀ x)))]
  simp

lemma scale_facts {x : ℝ} (hx : Real.exp 200000 ≤ x) :
    Real.log x / 200000 ≤ (m₀ x : ℝ) ∧ 2 * m₀ x ≤ n₀ x ∧
      1 ≤ Real.log x ∧ 1 ≤ m₀ x := by
  have hx1 : (1 : ℝ) ≤ x := by
    calc (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp 200000 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ x := hx
  have hlog : 200000 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 200000) hx
    rwa [Real.log_exp] at h
  have hm₀lo : Real.log x / 100000 < (m₀ x : ℝ) + 1 := by
    unfold m₀
    rw [alpha_coeff]
    have heq : (1 : ℝ) / 100000 * Real.log x = Real.log x / 100000 := by ring
    rw [heq]
    exact Nat.lt_floor_add_one _
  have hm₀hi : (m₀ x : ℝ) ≤ Real.log x / 100000 := m₀_le_div hx1
  have hn₀lo : Real.log x / 10 < (n₀ x : ℝ) + 1 := by
    unfold n₀
    have h := Nat.lt_floor_add_one (Real.log x / (10 * Real.log 2))
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2le : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hfrac : Real.log x / 10 ≤ Real.log x / (10 * Real.log 2) := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · have h : ((2 * m₀ x : ℕ) : ℝ) ≤ (n₀ x : ℝ) := by
      push_cast; linarith
    exact_mod_cast h
  · have h : (1 : ℝ) ≤ (m₀ x : ℝ) := by linarith
    exact_mod_cast h

/-- Dropping the good-tuple indicator in `goodSum` costs
`≤ C53 · (Geom bad mass)`, and the full sum is `∑ cN · syracProb`. -/
lemma goodSum_sub_le {x : ℝ} {E : Finset ℕ} {n : ℕ} {C53 : ℝ}
    (hC53 : 0 ≤ C53)
    (hcN : ∀ X, cN x E n X ≤ C53) :
    |goodSum x E n - ∑ X : ZMod (3 ^ (n - m₀ x)),
        cN x E n X * syracProb (n - m₀ x) X|
      ≤ C53 * ∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then 0 else tupleProb (n - m₀ x) a) := by
  set k := n - m₀ x with hk
  have hbound : ∀ a : List ℕ,
      |tupleProb k a * cN x E n (syrOffsetResidue a k)|
        ≤ C53 * tupleProb k a := by
    intro a
    rw [abs_mul, abs_of_nonneg (tupleProb_nonneg k a),
      abs_of_nonneg (cN_nonneg x E n _)]
    rw [mul_comm C53]; exact mul_le_mul_of_nonneg_left (hcN _) (tupleProb_nonneg k a)
  have hsumm_full : Summable (fun a : List ℕ =>
      tupleProb k a * cN x E n (syrOffsetResidue a k)) := by
    refine Summable.of_norm_bounded
      (Summable.mul_left C53 (summable_tupleProb k)) ?_
    intro a; rw [Real.norm_eq_abs]; exact hbound a
  have hsumm_good : Summable (fun a : List ℕ =>
      if fpGoodTuple x k a then
        tupleProb k a * cN x E n (syrOffsetResidue a k) else 0) := by
    refine Summable.of_norm_bounded
      (Summable.mul_left C53 (summable_tupleProb k)) ?_
    intro a; rw [Real.norm_eq_abs]
    split_ifs
    · exact hbound a
    · simp [mul_nonneg hC53 (tupleProb_nonneg k a)]
  have hdiff_summ : Summable (fun a : List ℕ =>
      (if fpGoodTuple x k a then
        tupleProb k a * cN x E n (syrOffsetResidue a k) else 0)
      - tupleProb k a * cN x E n (syrOffsetResidue a k)) :=
    hsumm_good.sub hsumm_full
  have hbad_summ : Summable (fun a : List ℕ =>
      C53 * (if fpGoodTuple x k a then 0 else tupleProb k a)) := by
    refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_)
      (Summable.mul_left C53 (summable_tupleProb k))
    · split_ifs <;> simp [mul_nonneg hC53 (tupleProb_nonneg k a)]
    · split_ifs <;> simp [mul_nonneg hC53 (tupleProb_nonneg k a)]
  have hterm_bound : ∀ a : List ℕ, ‖(if fpGoodTuple x k a then
        tupleProb k a * cN x E n (syrOffsetResidue a k) else 0)
      - tupleProb k a * cN x E n (syrOffsetResidue a k)‖
      ≤ C53 * (if fpGoodTuple x k a then 0 else tupleProb k a) := by
    intro a
    rw [Real.norm_eq_abs]
    split_ifs with hgood
    · simp
    · simp only [zero_sub, abs_neg]
      exact hbound a
  rw [← geom_cN_eq k (cN x E n), goodSum,
    ← Summable.tsum_sub hsumm_good hsumm_full, ← Real.norm_eq_abs]
  refine le_trans (norm_tsum_le_tsum_norm ?_) ?_
  · exact Summable.of_nonneg_of_le (fun a => norm_nonneg _) hterm_bound
      hbad_summ
  · rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm_bound
      (Summable.of_nonneg_of_le (fun a => norm_nonneg _) hterm_bound
        hbad_summ) hbad_summ

/-- (5.20): the good-tuple expectation equals `Z` up to
`O((log x)^{-1/10})`, uniformly for `2m₀ ≤ n ≤ n₀` (in particular
`n ∈ I_y`), and `Z = O(1)`. -/
theorem eq_5_20 : ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ (E : Finset ℕ) (n : ℕ), 2 * m₀ x ≤ n → n ≤ n₀ x →
    |goodSum x E n - Zval x E| ≤ C * (Real.log x) ^ (-(1 / 10 : ℝ)) ∧
    Zval x E ≤ C := by
  obtain ⟨C53, X53, hC53, h53⟩ := lemma_5_3
  obtain ⟨Cg, Xg, hCg, hg⟩ := good_event_compl_geom
  obtain ⟨C14, h14⟩ := prop_1_14 1 (by norm_num)
  set C14' := |C14| + 1 with hC14'
  refine ⟨C53 * Cg + C53 * C14' * 200000 + C53 + 1,
    max (max X53 Xg) (Real.exp 200000), by positivity, ?_⟩
  intro x hx E n h2m hn₀
  have hx53 : X53 ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hxg : Xg ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxexp : Real.exp 200000 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hm₀lo, h2m₀n₀, hlog1, hm₀1⟩ := scale_facts hxexp
  have hm₀n : m₀ x ≤ n := by omega
  have hcN : ∀ X, cN x E n X ≤ C53 := fun X => h53 x E n X hx53 hm₀n hn₀
  have hlogpow : ∀ r : ℝ, r ≤ -(1 / 10 : ℝ) →
      (Real.log x) ^ r ≤ (Real.log x) ^ (-(1 / 10 : ℝ)) :=
    fun r hr => Real.rpow_le_rpow_of_exponent_le hlog1 hr
  -- Error 1: dropping the good indicator.
  have herr1 : |goodSum x E n - ∑ X : ZMod (3 ^ (n - m₀ x)),
        cN x E n X * syracProb (n - m₀ x) X|
      ≤ C53 * Cg * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
    refine le_trans (goodSum_sub_le hC53.le hcN) ?_
    have hbad := hg x hxg (n - m₀ x) (by omega)
    calc C53 * ∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then 0 else tupleProb (n - m₀ x) a)
        ≤ C53 * (Cg * (Real.log x) ^ (-11 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbad hC53.le
      _ = (C53 * Cg) * (Real.log x) ^ (-11 : ℝ) := by ring
      _ ≤ C53 * Cg * (Real.log x) ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (hlogpow (-11) (by norm_num)) (mul_nonneg hC53.le hCg.le)
  -- Error 2: oscillation (Prop 1.14 at A = 1).
  have herr2 : |(∑ X : ZMod (3 ^ (n - m₀ x)),
        cN x E n X * syracProb (n - m₀ x) X) - Zval x E|
      ≤ C53 * C14' * 200000 * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
    rw [← sum_cN_avg_eq_Zval x E n h2m]
    refine le_trans (osc_apply_le (cN x E n) (syracProb (n - m₀ x))
      (fun X => abs_le.mpr ⟨by linarith [cN_nonneg x E n X], hcN X⟩)) ?_
    have hosc := h14 (m₀ x) (n - m₀ x) hm₀1 (by omega)
    have hm₀pos : (0 : ℝ) < m₀ x := by exact_mod_cast hm₀1
    have hinv : ((m₀ x : ℝ)) ^ (-(1 : ℝ)) ≤ 200000 * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
      rw [Real.rpow_neg_one]
      calc (m₀ x : ℝ)⁻¹ ≤ (Real.log x / 200000)⁻¹ :=
            (inv_le_inv₀ hm₀pos
              (by positivity : (0 : ℝ) < Real.log x / 200000)).mpr hm₀lo
        _ = 200000 * (Real.log x)⁻¹ := by rw [inv_div]; ring
        _ = 200000 * (Real.log x) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]
        _ ≤ 200000 * (Real.log x) ^ (-(1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlogpow (-1) (by norm_num))
              (by norm_num)
    calc C53 * osc (m₀ x) (n - m₀ x) (syracProb (n - m₀ x))
        ≤ C53 * (C14' * ((m₀ x : ℝ)) ^ (-(1 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC53.le
          refine le_trans hosc ?_
          exact mul_le_mul_of_nonneg_right
            (by rw [hC14']; linarith [le_abs_self C14])
            (Real.rpow_nonneg hm₀pos.le _)
      _ ≤ C53 * C14' * 200000 * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
          have h1 : C53 * (C14' * ((m₀ x : ℝ)) ^ (-(1 : ℝ)))
              ≤ C53 * (C14' * (200000 * (Real.log x) ^ (-(1 / 10 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv (by rw [hC14']; positivity))
              hC53.le
          refine le_trans h1 (le_of_eq ?_); ring
  -- Z = O(1) via Lemma 5.3 at n = 2m₀.
  have hZ : Zval x E ≤ C53 := by
    rw [Zval_eq_sum_cN']
    have hexp : 2 * m₀ x - m₀ x = m₀ x := by omega
    have hcN' : ∀ X : ZMod (3 ^ (m₀ x)), cN' x E (m₀ x) X ≤ C53 := by
      intro X
      have h := h53 x E (2 * m₀ x) (hexp.symm ▸ X) hx53 (by omega) h2m₀n₀
      rwa [cN_eq_cN', cN'_cast hexp X] at h
    calc ∑ X : ZMod (3 ^ (m₀ x)), cN' x E (m₀ x) X * syracProb (m₀ x) X
        ≤ ∑ X : ZMod (3 ^ (m₀ x)), C53 * syracProb (m₀ x) X :=
          Finset.sum_le_sum fun X _ =>
            mul_le_mul_of_nonneg_right (hcN' X) (syracProb_nonneg _ _)
      _ = C53 := by rw [← Finset.mul_sum, syracProb_sum, mul_one]
  constructor
  · have hpow_nn : (0 : ℝ) ≤ (Real.log x) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    calc |goodSum x E n - Zval x E|
        ≤ |goodSum x E n - ∑ X : ZMod (3 ^ (n - m₀ x)),
            cN x E n X * syracProb (n - m₀ x) X|
          + |(∑ X : ZMod (3 ^ (n - m₀ x)),
            cN x E n X * syracProb (n - m₀ x) X) - Zval x E| :=
          abs_sub_le _ _ _
      _ ≤ (C53 * Cg + C53 * C14' * 200000 + C53 + 1)
            * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
          have h := add_le_add herr1 herr2
          refine le_trans h ?_
          have : C53 * Cg * (Real.log x) ^ (-(1 / 10 : ℝ))
              + C53 * C14' * 200000 * (Real.log x) ^ (-(1 / 10 : ℝ))
              ≤ (C53 * Cg + C53 * C14' * 200000 + C53 + 1)
                * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
            have hC14'nn : (0 : ℝ) ≤ C14' := by rw [hC14']; positivity
            nlinarith [hpow_nn, hC53.le, hCg.le, hC14'nn]
          exact this
  · linarith [hZ, hC53.le, hCg.le,
      mul_nonneg hC53.le hCg.le,
      mul_nonneg (mul_nonneg hC53.le (by rw [hC14']; positivity :
        (0 : ℝ) ≤ C14')) (by norm_num : (0 : ℝ) ≤ 200000)]

/-! ### Proposition 1.11 (1.20), Chunk 7: assembly (scratch_120i.lean, transplanted 2026-12-07) -/

/-- `(log x)^r` is eventually above any constant, for `r > 0`. -/
lemma eventually_const_le_log_rpow (K r : ℝ) (hr : 0 < r) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → K ≤ (Real.log x) ^ r := by
  have htend : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ r)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop
  exact Filter.eventually_atTop.mp (htend.eventually_ge_atTop K)

/-- `#Iy = ((α-1)/log(4/3))·log y + O((log x)^{4/5})`. -/
lemma card_Iy_asymp :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      |((Iy x y).card : ℝ)
        - (alpha - 1) / Real.log (4 / 3) * Real.log y|
        ≤ 3 * (Real.log x) ^ (4 / 5 : ℝ) := by
  obtain ⟨Xa, ha⟩ := eventually_const_le_log_rpow 1000 (1 / 5 : ℝ)
    (by norm_num)
  refine ⟨max Xa (Real.exp 1), fun x hx y hy => ?_⟩
  have hxa : Xa ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxexp
    rwa [Real.log_exp] at h
  have hx1 : (1 : ℝ) ≤ x := by
    have h2 : Real.exp 1 ≤ x := hxexp
    have h3 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨hlogy_low, -, hxy⟩ := log_y_bounds hx1 hy
  have hlogy : Real.log x ≤ Real.log y := by
    have hα : (1 : ℝ) ≤ alpha := alpha_gt_one.le
    nlinarith [hlogy_low, hlogx, hα]
  have hLpos : (0 : ℝ) < Real.log (4 / 3) :=
    Real.log_pos (by norm_num)
  have hLle : Real.log (4 / 3) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  set A : ℝ := Real.log (y / x) / Real.log (4 / 3)
    + (Real.log x) ^ (4 / 5 : ℝ) with hAdef
  set B : ℝ := Real.log (y ^ alpha / x) / Real.log (4 / 3)
    - (Real.log x) ^ (4 / 5 : ℝ) with hBdef
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogyx : Real.log (y / x) = Real.log y - Real.log x :=
    Real.log_div (ne_of_gt hy0) (ne_of_gt hx0)
  have hlogyax : Real.log (y ^ alpha / x)
      = alpha * Real.log y - Real.log x := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy0 alpha))
      (ne_of_gt hx0), Real.log_rpow hy0]
  have hBA : B - A = (alpha - 1) / Real.log (4 / 3) * Real.log y
      - 2 * (Real.log x) ^ (4 / 5 : ℝ) := by
    rw [hAdef, hBdef, hlogyx, hlogyax]
    field_simp
    ring
  have hpow45 : (1 : ℝ) ≤ (Real.log x) ^ (4 / 5 : ℝ) :=
    Real.one_le_rpow hlogx (by norm_num)
  have hsplit : (Real.log x) ^ (4 / 5 : ℝ) * (Real.log x) ^ (1 / 5 : ℝ)
      = Real.log x := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < Real.log x)]
    norm_num
  have hmain_ge : (3 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ)
      ≤ (alpha - 1) / Real.log (4 / 3) * Real.log y := by
    have hcoeff : (3 : ℝ) / 1000
        ≤ (alpha - 1) / Real.log (4 / 3) := by
      rw [le_div_iff₀ hLpos]
      unfold alpha
      nlinarith [hLle]
    have h1 : (3 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ)
        ≤ (3 / 1000) * Real.log x := by
      have h1000 := ha x hxa
      nlinarith [hsplit, hpow45, h1000,
        mul_le_mul_of_nonneg_left h1000
          (le_trans zero_le_one hpow45)]
    refine le_trans h1 ?_
    exact mul_le_mul hcoeff hlogy (by linarith)
      (le_trans (by norm_num) hcoeff)
  have hAB : A + 1 ≤ B := by
    have : (1 : ℝ) ≤ B - A := by
      rw [hBA]; linarith [hmain_ge, hpow45]
    linarith
  have hA0 : (0 : ℝ) ≤ A := by
    rw [hAdef]
    apply add_nonneg _ (Real.rpow_nonneg (by linarith) _)
    apply div_nonneg _ hLpos.le
    rw [hlogyx]; linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  set a : ℕ := ⌈A⌉₊ with hadef
  set b : ℕ := ⌊B⌋₊ with hbdef
  have haA : A ≤ a := Nat.le_ceil A
  have haA1 : (a : ℝ) < A + 1 := Nat.ceil_lt_add_one hA0
  have hbB : (b : ℝ) ≤ B := Nat.floor_le hB0
  have hBb : B < b + 1 := Nat.lt_floor_add_one B
  have hab : a ≤ b := by
    by_contra h
    push_neg at h
    have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    linarith
  have hcard : ((Iy x y).card : ℝ) = b + 1 - a := by
    unfold Iy
    rw [Nat.card_Icc]
    have h : b + 1 - a = (b + 1) - a := by omega
    rw [h]
    push_cast [Nat.cast_sub (by omega : a ≤ b + 1)]
    ring
  have hdiff : |((Iy x y).card : ℝ) - (B - A)| ≤ 1 := by
    rw [hcard, abs_le]
    constructor <;> linarith
  calc |((Iy x y).card : ℝ)
        - (alpha - 1) / Real.log (4 / 3) * Real.log y|
      ≤ |((Iy x y).card : ℝ) - (B - A)|
        + |(B - A) - (alpha - 1) / Real.log (4 / 3) * Real.log y| := by
        have h := abs_add_le (((Iy x y).card : ℝ) - (B - A))
          ((B - A) - (alpha - 1) / Real.log (4 / 3) * Real.log y)
        convert h using 2 <;> ring
    _ ≤ 1 + 2 * (Real.log x) ^ (4 / 5 : ℝ) := by
        apply add_le_add hdiff
        rw [hBA]
        have : (alpha - 1) / Real.log (4 / 3) * Real.log y
            - 2 * (Real.log x) ^ (4 / 5 : ℝ)
            - (alpha - 1) / Real.log (4 / 3) * Real.log y
            = -(2 * (Real.log x) ^ (4 / 5 : ℝ)) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
    _ ≤ 3 * (Real.log x) ^ (4 / 5 : ℝ) := by linarith [hpow45]


lemma goodSum_nonneg (x : ℝ) (E : Finset ℕ) (n : ℕ) :
    0 ≤ goodSum x E n := by
  unfold goodSum
  apply tsum_nonneg
  intro a
  split_ifs
  · exact mul_nonneg (tupleProb_nonneg _ _) (cN_nonneg x E n _)
  · exact le_rfl

/-- Per-`n` aff evaluation summed over `a, M`: the stepped-back sum is
`goodSum / (((α-1)/2) log y)` up to relative error `x^{-1/100}`. -/
lemma aff_sum_close :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ (E : Finset ℕ) (n : ℕ), n ∈ Iy x y →
      |∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
          ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
        else 0)
        - goodSum x E n / (((alpha - 1) / 2) * Real.log y)|
      ≤ x ^ (-(1 / 100 : ℝ))
        * (goodSum x E n / (((alpha - 1) / 2) * Real.log y)) := by
  obtain ⟨Xaff, haff⟩ := aff_prob_eval
  obtain ⟨C53, X53, hC53, h53⟩ := lemma_5_3
  obtain ⟨Xm, hm⟩ := mem_Iy_bounds
  refine ⟨max (max Xaff X53) (max Xm (Real.exp 1)), fun x hx y hy E n hn => ?_⟩
  have hxaff : Xaff ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx53 : X53 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxm : Xm ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hxexp : Real.exp 1 ≤ x :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxexp
    rwa [Real.log_exp] at h
  have hx1 : (1 : ℝ) ≤ x := by
    have h3 := Real.add_one_le_exp (1 : ℝ)
    linarith
  obtain ⟨hlogy_low, -, -⟩ := log_y_bounds hx1 hy
  have hlogy : (0 : ℝ) < Real.log y := by
    have hα : (1 : ℝ) < alpha := alpha_gt_one
    nlinarith [hlogy_low, hlogx]
  set D : ℝ := ((alpha - 1) / 2) * Real.log y with hDdef
  have hD : (0 : ℝ) < D := by
    rw [hDdef]
    apply mul_pos _ hlogy
    unfold alpha; norm_num
  set k : ℕ := n - m₀ x with hkdef
  set δ : ℝ := x ^ (-(1 / 100 : ℝ)) with hδdef
  have hδ : (0 : ℝ) ≤ δ := Real.rpow_nonneg (by linarith) _
  obtain ⟨hmn, hn0, -⟩ := hm x hxm y hy n hn
  set f : List ℕ → ℝ := fun a => if fpGoodTuple x k a then
    ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ)) else 0
    with hfdef
  set g : List ℕ → ℝ := fun a => if fpGoodTuple x k a then
    tupleProb k a * cN x E n (syrOffsetResidue a k) / D else 0 with hgdef
  have hg_nonneg : ∀ a, 0 ≤ g a := by
    intro a
    simp only [hgdef]
    split_ifs
    · exact div_nonneg (mul_nonneg (tupleProb_nonneg _ _)
        (cN_nonneg x E n _)) hD.le
    · exact le_rfl
  have hf_nonneg : ∀ a, 0 ≤ f a := by
    intro a
    simp only [hfdef]
    split_ifs
    · exact Finset.sum_nonneg fun M _ => logEventProb_nonneg' _
    · exact le_rfl
  -- Pointwise bound `|f a - g a| ≤ δ * g a`.
  have hfg : ∀ a : List ℕ, |f a - g a| ≤ δ * g a := by
    intro a
    by_cases hgood : fpGoodTuple x k a
    · have hgood0 := hgood
      obtain ⟨hlen, hpos, -⟩ := hgood
      have htp : tupleProb k a = (1 / 2 : ℝ) ^ a.sum := by
        unfold tupleProb
        rw [if_pos ⟨hlen, hpos⟩]
      set main : ℕ → ℝ := fun M =>
        if (M : ZMod (3 ^ k)) = syrOffsetResidue a k then
          (1 / 2 : ℝ) ^ a.sum * 3 ^ k / (M * D) else 0 with hmaindef
      have hmain_sum : ∑ M ∈ E' x E, main M = g a := by
        have h1 : ∑ M ∈ E' x E, main M
            = ∑ M ∈ (E' x E).filter
                (fun M : ℕ => ((M : ZMod (3 ^ k)) = syrOffsetResidue a k)),
              (1 / 2 : ℝ) ^ a.sum * 3 ^ k / (M * D) := by
          rw [Finset.sum_filter]
        have h2 : ∑ M ∈ (E' x E).filter
              (fun M : ℕ => ((M : ZMod (3 ^ k)) = syrOffsetResidue a k)),
            (1 / 2 : ℝ) ^ a.sum * 3 ^ k / (M * D)
            = ((1 / 2 : ℝ) ^ a.sum * 3 ^ k / D)
              * ∑ M ∈ (E' x E).filter
                (fun M : ℕ => ((M : ZMod (3 ^ k)) = syrOffsetResidue a k)),
                (M : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro M _
          rw [div_eq_mul_inv, mul_inv_rev]
          ring
        rw [h1, h2]; simp only [hgdef]; rw [if_pos hgood0, htp]
        unfold cN
        ring
      have hperM : ∀ M ∈ E' x E,
          |logEventProb y (fun N => affVal a N = (M : ℚ)) - main M|
            ≤ δ * main M := by
        intro M hM
        by_cases hmatch : (M : ZMod (3 ^ k)) = syrOffsetResidue a k
        · have hmainM : main M
              = (1 / 2 : ℝ) ^ a.sum * 3 ^ k / (M * D) := by
            simp only [hmaindef]; rw [if_pos hmatch]
          rw [hmainM, hkdef, hDdef, hδdef]
          have h := haff x hxaff y hy E n hn a hgood0 M hM
          rw [if_pos hmatch] at h
          have hMpos : (M : ℝ) ≠ 0 := by
            have hM' := hM
            unfold E' at hM'
            simp only [Finset.mem_filter, Finset.mem_Icc] at hM'
            exact_mod_cast (by omega : M ≠ 0)
          have heq1 : (1 / 2 : ℝ) ^ a.sum * 3 ^ (n - m₀ x)
                / (M * ((alpha - 1) / 2 * Real.log y))
              = (1 / 2 : ℝ) ^ a.sum * 3 ^ (n - m₀ x)
                / (M * ((alpha - 1) / 2) * Real.log y) := by
            congr 1
            ring
          have heq2 : x ^ (-(1 / 100 : ℝ)) * ((1 / 2 : ℝ) ^ a.sum
                * 3 ^ (n - m₀ x) / (M * ((alpha - 1) / 2) * Real.log y))
              = x ^ (-(1 / 100 : ℝ)) * (1 / 2 : ℝ) ^ a.sum
                * 3 ^ (n - m₀ x)
                / (M * ((alpha - 1) / 2) * Real.log y) := by
            rw [← mul_div_assoc]
            congr 1 <;> ring
          rw [heq1, heq2]
          exact h
        · have hmainM : main M = 0 := by
            simp only [hmaindef]; rw [if_neg hmatch]
          have hempty : logEventProb y
              (fun N => affVal a N = (M : ℚ)) = 0 :=
            logEventProb_eq_zero
              (fun N hN => hmatch (cong_of_affVal_eq hlen hN))
          rw [hmainM, hempty]
          simp
      have hf_eq : f a = ∑ M ∈ E' x E,
          logEventProb y (fun N => affVal a N = (M : ℚ)) := by
        simp only [hfdef]; rw [if_pos hgood0]
      rw [hf_eq, ← hmain_sum, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hperM
    · have hf0 : f a = 0 := by simp only [hfdef]; rw [if_neg hgood]
      have hg0 : g a = 0 := by simp only [hgdef]; rw [if_neg hgood]
      rw [hf0, hg0]
      simp
  -- Summability of `g` (via Lemma 5.3) and of `f` (domination).
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le hg_nonneg (fun a => ?_)
      (Summable.mul_left (C53 / D) (summable_tupleProb k))
    by_cases hgood : fpGoodTuple x k a
    · simp only [hgdef]; rw [if_pos hgood]
      have hcN : cN x E n (syrOffsetResidue a k) ≤ C53 :=
        h53 x E n _ hx53 hmn hn0
      rw [div_le_iff₀ hD]
      calc tupleProb k a * cN x E n (syrOffsetResidue a k)
          ≤ tupleProb k a * C53 :=
            mul_le_mul_of_nonneg_left hcN (tupleProb_nonneg _ _)
        _ = C53 / D * tupleProb k a * D := by
            field_simp
    · simp only [hgdef]; rw [if_neg hgood]
      exact mul_nonneg (div_nonneg hC53.le hD.le) (tupleProb_nonneg _ _)
  have hf_summ : Summable f := by
    refine Summable.of_nonneg_of_le hf_nonneg (fun a => ?_)
      (hg_summ.mul_left (1 + δ))
    have h := hfg a
    rw [abs_le] at h
    have : f a ≤ (1 + δ) * g a := by
      have hg := hg_nonneg a
      nlinarith [h.2]
    exact this
  have htsum_g : ∑' a, g a = goodSum x E n / D := by
    unfold goodSum
    rw [← tsum_div_const]
    apply tsum_congr
    intro a
    by_cases hgood : fpGoodTuple x k a
    · simp only [hgdef]; rw [if_pos hgood, if_pos hgood]
    · simp only [hgdef]; rw [if_neg hgood, if_neg hgood]
      simp
  have hnorm_summ : Summable (fun a => ‖f a - g a‖) := by
    refine Summable.of_nonneg_of_le (fun a => norm_nonneg _)
      (fun a => ?_) (hg_summ.mul_left δ)
    rw [Real.norm_eq_abs]
    exact hfg a
  calc |∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
          ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
        else 0)
        - goodSum x E n / (((alpha - 1) / 2) * Real.log y)|
      = |(∑' a, f a) - ∑' a, g a| := by rw [htsum_g]
    _ = |∑' a, (f a - g a)| := by
        rw [Summable.tsum_sub hf_summ hg_summ]
    _ ≤ ∑' a, ‖f a - g a‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' a, δ * g a := by
        apply Summable.tsum_le_tsum _ hnorm_summ (hg_summ.mul_left δ)
        intro a
        rw [Real.norm_eq_abs]
        exact hfg a
    _ = x ^ (-(1 / 100 : ℝ))
          * (goodSum x E n / (((alpha - 1) / 2) * Real.log y)) := by
        rw [tsum_mul_left, htsum_g, hDdef, hδdef]


set_option maxHeartbeats 3200000 in
/-- (5.7): event probability at either scale is `(2/log(4/3))·Z` up to
`O((log x)^{-1/10})`, uniformly in `E`. -/
theorem eq_5_7 :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∀ E : Finset ℕ, E ⊆ Finset.range (⌊x⌋₊ + 2) →
      |logEventProb y (fun N => passLoc x N ∈ E)
        - (2 / Real.log (4 / 3)) * Zval x E|
      ≤ C * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
  obtain ⟨C52, X52, hC52, h52⟩ := prop_5_2
  obtain ⟨C520, X520, hC520, h520⟩ := eq_5_20
  obtain ⟨Xaff, haff⟩ := aff_sum_close
  obtain ⟨Xcard2, hcard2⟩ := card_Iy_asymp
  obtain ⟨Xcard, hcard⟩ := card_Iy_le
  obtain ⟨Xm, hm⟩ := mem_Iy_bounds
  obtain ⟨Xδ, hδle⟩ := eventually_const_mul_log_le_rpow 1 (1 / 100 : ℝ)
    (by norm_num)
  refine ⟨C52 + 20000 * (C520 + 1),
    max (max (max X52 X520) (max Xaff Xcard2))
      (max (max Xcard Xm) (max Xδ (Real.exp 200000))),
    by positivity, fun x hx y hy E hE => ?_⟩
  have hx52 : X52 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hx520 : X520 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hxaff : Xaff ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hxcard2 : Xcard2 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hxcard : Xcard ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hxm : Xm ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hxδ : Xδ ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hxexp : Real.exp 200000 ≤ x := by
    refine le_trans ?_ hx
    exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlogx : (2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 200000) hxexp
    rw [Real.log_exp] at h
    linarith
  have hx1 : (1 : ℝ) ≤ x := by
    have h3 := Real.add_one_le_exp (200000 : ℝ)
    linarith [hxexp, Real.exp_pos 200000]
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨hlogy_low, -, -⟩ := log_y_bounds hx1 hy
  have hlogy_ge : Real.log x ≤ Real.log y := by
    have hα : (1 : ℝ) ≤ alpha := alpha_gt_one.le
    nlinarith [hlogy_low, hlogx, hα]
  have hlogy : (0 : ℝ) < Real.log y := by linarith
  set t : ℝ := (Real.log x) ^ (-(1 / 10 : ℝ)) with htdef
  have htpos : (0 : ℝ) < t := Real.rpow_pos_of_pos (by linarith) _
  have ht1 : t ≤ 1 := by
    rw [htdef]
    have h := Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ Real.log x by linarith)
      (show (-(1 / 10 : ℝ)) ≤ 0 by norm_num)
    rwa [Real.rpow_zero] at h
  set D : ℝ := ((alpha - 1) / 2) * Real.log y with hDdef
  have hD : (0 : ℝ) < D := by
    rw [hDdef]
    apply mul_pos _ hlogy
    unfold alpha; norm_num
  have hDge : Real.log x / 2000 ≤ D := by
    rw [hDdef]
    have hα : (alpha - 1) / 2 = 1 / 2000 := by
      unfold alpha; norm_num
    rw [hα]
    have : Real.log x / 2000 = (1 / 2000) * Real.log x := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlogy_ge (by norm_num)
  have hDinv : D⁻¹ ≤ 2000 / Real.log x := by
    have h := one_div_le_one_div_of_le
      (show (0 : ℝ) < Real.log x / 2000 by linarith) hDge
    rw [inv_eq_one_div]
    rwa [one_div_div] at h
  have hδt : x ^ (-(1 / 100 : ℝ)) ≤ t := by
    have h1 : Real.log x ≤ x ^ (1 / 100 : ℝ) := by
      have h := hδle x hxδ
      simpa using h
    have h2 : (Real.log x) ^ (1 / 10 : ℝ) ≤ Real.log x := by
      have h := Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ Real.log x by linarith)
        (show (1 / 10 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    rw [htdef, Real.rpow_neg hx0.le,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ Real.log x)]
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (by linarith) _) (le_trans h2 h1)
  obtain ⟨-, hcardle⟩ := hcard x hxcard y hy
  -- Per-`n` bound: stepped-back sum vs `Z / D`.
  have hpern : ∀ n ∈ Iy x y,
      |∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
          ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
        else 0) - Zval x E / D|
      ≤ 6000 * C520 * t / Real.log x := by
    intro n hn
    obtain ⟨hmn, hn0, hm0n⟩ := hm x hxm y hy n hn
    have h2m : 2 * m₀ x ≤ n := by omega
    obtain ⟨hgood_close, hZle⟩ := h520 x hx520 E n h2m hn0
    have hZnn : (0 : ℝ) ≤ Zval x E := Zval_nonneg x E
    have hgood_le : goodSum x E n ≤ 2 * C520 := by
      have h := abs_le.mp hgood_close
      nlinarith [h.2, hZle, ht1, hC520.le,
        mul_le_mul_of_nonneg_left ht1 hC520.le]
    have haffn := haff x hxaff y hy E n hn
    have htri : |∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0) - Zval x E / D|
        ≤ |∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0) - goodSum x E n / D|
          + |goodSum x E n / D - Zval x E / D| := by
      have h := abs_add_le
        ((∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0)) - goodSum x E n / D)
        (goodSum x E n / D - Zval x E / D)
      convert h using 2 <;> ring
    refine le_trans htri ?_
    have hterm1 : |∑' a : List ℕ, (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0) - goodSum x E n / D|
        ≤ 4000 * C520 * t / Real.log x := by
      refine le_trans haffn ?_
      have hgsD : goodSum x E n / D ≤ 4000 * C520 / Real.log x := by
        rw [div_le_iff₀ hD]
        calc goodSum x E n ≤ 2 * C520 := hgood_le
          _ ≤ 4000 * C520 / Real.log x * D := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith :
                (0 : ℝ) < Real.log x)]
              nlinarith [hDge, hC520.le, hlogx,
                mul_le_mul_of_nonneg_left hDge
                  (show (0 : ℝ) ≤ 4000 * C520 by positivity)]
      calc x ^ (-(1 / 100 : ℝ)) * (goodSum x E n / D)
          ≤ t * (4000 * C520 / Real.log x) :=
            mul_le_mul hδt hgsD
              (div_nonneg (goodSum_nonneg x E n) hD.le) htpos.le
        _ = 4000 * C520 * t / Real.log x := by ring
    have hterm2 : |goodSum x E n / D - Zval x E / D|
        ≤ 2000 * C520 * t / Real.log x := by
      have h : goodSum x E n / D - Zval x E / D
          = (goodSum x E n - Zval x E) / D := by ring
      rw [h, abs_div, abs_of_pos hD]
      calc |goodSum x E n - Zval x E| / D
          ≤ (C520 * t) / D :=
            div_le_div_of_nonneg_right hgood_close hD.le
        _ ≤ 2000 * C520 * t / Real.log x := by
            rw [div_le_iff₀ hD]
            rw [div_mul_eq_mul_div,
              le_div_iff₀ (by linarith : (0 : ℝ) < Real.log x)]
            nlinarith [hDge, hC520.le, htpos.le, hlogx,
              mul_le_mul_of_nonneg_left hDge
                (show (0 : ℝ) ≤ 2000 * C520 * t by positivity)]
    have : (4000 * C520 * t / Real.log x)
        + (2000 * C520 * t / Real.log x)
        = 6000 * C520 * t / Real.log x := by ring
    linarith [hterm1, hterm2, this.le, this.ge]
  -- Sum over `n ∈ Iy`.
  have hsum_bound : |∑ n ∈ Iy x y, ∑' a : List ℕ,
        (if fpGoodTuple x (n - m₀ x) a then
          ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
        else 0) - ((Iy x y).card : ℝ) * (Zval x E / D)|
      ≤ 12000 * C520 * t := by
    have hdiff : ∑ n ∈ Iy x y, ∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0) - ((Iy x y).card : ℝ) * (Zval x E / D)
        = ∑ n ∈ Iy x y, (∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0) - Zval x E / D) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hdiff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hpern) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardle2 : ((Iy x y).card : ℝ) ≤ 2 * Real.log x := by
      linarith [hcardle]
    calc ((Iy x y).card : ℝ) * (6000 * C520 * t / Real.log x)
        ≤ (2 * Real.log x) * (6000 * C520 * t / Real.log x) :=
          mul_le_mul_of_nonneg_right hcardle2
            (by positivity)
      _ = 12000 * C520 * t := by
          field_simp
          ring
  -- Main term: `#Iy · Z / D ≈ (2/log(4/3)) · Z`.
  have hmain_bound : |((Iy x y).card : ℝ) * (Zval x E / D)
        - (2 / Real.log (4 / 3)) * Zval x E|
      ≤ 6000 * C520 * t := by
    have hLpos : (0 : ℝ) < Real.log (4 / 3) :=
      Real.log_pos (by norm_num)
    have hZle : Zval x E ≤ C520 :=
      (h520 x hx520 E (2 * m₀ x) le_rfl (scale_facts hxexp).2.1).2
    have hZnn : (0 : ℝ) ≤ Zval x E := Zval_nonneg x E
    have hcard_err := hcard2 x hxcard2 y hy
    have heq : ((Iy x y).card : ℝ) * (Zval x E / D)
          - (2 / Real.log (4 / 3)) * Zval x E
        = Zval x E * (((Iy x y).card : ℝ)
            - (alpha - 1) / Real.log (4 / 3) * Real.log y) / D := by
      rw [hDdef]
      field_simp [hLpos.ne', hlogy.ne',
        show alpha - 1 ≠ 0 by unfold alpha; norm_num]
    rw [heq, abs_div, abs_of_pos hD, abs_mul, abs_of_nonneg hZnn]
    calc Zval x E * |((Iy x y).card : ℝ)
            - (alpha - 1) / Real.log (4 / 3) * Real.log y| / D
        ≤ C520 * (3 * (Real.log x) ^ (4 / 5 : ℝ)) / D := by
          apply div_le_div_of_nonneg_right _ hD.le
          exact mul_le_mul hZle hcard_err (abs_nonneg _) hC520.le
      _ ≤ 6000 * C520 * t := by
          rw [div_le_iff₀ hD]
          have hpow : (Real.log x) ^ (4 / 5 : ℝ)
              ≤ t * Real.log x := by
            rw [htdef, ← Real.rpow_add_one (ne_of_gt
              (show (0 : ℝ) < Real.log x by linarith))]
            apply Real.rpow_le_rpow_of_exponent_le
              (by linarith : (1 : ℝ) ≤ Real.log x)
            norm_num
          nlinarith [hDge, hpow, hC520.le, htpos.le, hlogx,
            mul_le_mul_of_nonneg_left hDge
              (show (0 : ℝ) ≤ 6000 * C520 * t by positivity),
            mul_le_mul_of_nonneg_left hpow
              (show (0 : ℝ) ≤ 3 * C520 by positivity)]
  have h52' := h52 x hx52 y hy E hE
  have htri : |logEventProb y (fun N => passLoc x N ∈ E)
        - (2 / Real.log (4 / 3)) * Zval x E|
      ≤ |logEventProb y (fun N => passLoc x N ∈ E)
          - ∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0)|
        + |∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0) - ((Iy x y).card : ℝ) * (Zval x E / D)|
        + |((Iy x y).card : ℝ) * (Zval x E / D)
            - (2 / Real.log (4 / 3)) * Zval x E| := by
    have h1 := abs_add_le
      (logEventProb y (fun N => passLoc x N ∈ E)
        - ∑ n ∈ Iy x y, ∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0))
      ((∑ n ∈ Iy x y, ∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0)) - (2 / Real.log (4 / 3)) * Zval x E)
    have h2 := abs_add_le
      ((∑ n ∈ Iy x y, ∑' a : List ℕ,
          (if fpGoodTuple x (n - m₀ x) a then
            ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
          else 0)) - ((Iy x y).card : ℝ) * (Zval x E / D))
      (((Iy x y).card : ℝ) * (Zval x E / D)
        - (2 / Real.log (4 / 3)) * Zval x E)
    have heq1 : (logEventProb y (fun N => passLoc x N ∈ E)
          - ∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0))
        + ((∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0)) - (2 / Real.log (4 / 3)) * Zval x E)
        = logEventProb y (fun N => passLoc x N ∈ E)
          - (2 / Real.log (4 / 3)) * Zval x E := by ring
    have heq2 : ((∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0)) - ((Iy x y).card : ℝ) * (Zval x E / D))
        + (((Iy x y).card : ℝ) * (Zval x E / D)
          - (2 / Real.log (4 / 3)) * Zval x E)
        = (∑ n ∈ Iy x y, ∑' a : List ℕ,
            (if fpGoodTuple x (n - m₀ x) a then
              ∑ M ∈ E' x E, logEventProb y (fun N => affVal a N = (M : ℚ))
            else 0)) - (2 / Real.log (4 / 3)) * Zval x E := by ring
    rw [heq1] at h1
    rw [heq2] at h2
    linarith [h1, h2]
  refine le_trans htri ?_
  have hC : C52 * t + 12000 * C520 * t + 6000 * C520 * t
      ≤ (C52 + 20000 * (C520 + 1)) * t := by
    nlinarith [htpos.le, hC520.le]
  refine le_trans (add_le_add (add_le_add h52' hsum_bound)
    hmain_bound) ?_
  exact hC


lemma sum_passProb_eq (x y : ℝ) (E : Finset ℕ) :
    ∑ M ∈ E, passProb x y M
      = logEventProb y (fun N => passLoc x N ∈ E) := by
  unfold passProb logEventProb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N _
  by_cases h : passLoc x N ∈ E
  · rw [if_pos h]
    rw [Finset.sum_eq_single (passLoc x N)]
    · rw [if_pos rfl]
    · intro M _ hM
      rw [if_neg (Ne.symm hM)]
    · intro hcon
      exact absurd h hcon
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro M hM
    rw [if_neg]
    intro heq
    exact h (heq ▸ hM)

lemma passLoc_lt (x : ℝ) (N : ℕ) : passLoc x N < ⌊x⌋₊ + 2 := by
  unfold passLoc
  split_ifs with h
  · have hspec := Nat.find_spec h
    have : Syr^[Nat.find h] N ≤ ⌊x⌋₊ := Nat.le_floor hspec
    omega
  · omega

lemma passProb_sum_eq_one :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      ∑ M ∈ Finset.range (⌊x⌋₊ + 2), passProb x y M = 1 := by
  obtain ⟨Y₀, hY₀⟩ := logInterval_harmonic_ge
  refine ⟨max Y₀ 1, fun x hx y hy => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, hxy⟩ := log_y_bounds hx1 hy
  have hyY : Y₀ ≤ y :=
    le_trans (le_trans (le_max_left _ _) hx) hxy
  have hne : (logInterval y).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have h := hY₀ y hyY
    rw [hcon] at h
    simp at h
    norm_num at h
  have h0 : 0 ∉ logInterval y := by
    intro h
    simp only [logInterval, Finset.mem_filter] at h
    exact Nat.not_odd_iff_even.mpr (by decide) h.2
  rw [sum_passProb_eq]
  have hev : logEventProb y
        (fun N => passLoc x N ∈ Finset.range (⌊x⌋₊ + 2))
      = ∑ N ∈ logInterval y, logProb (logInterval y) N := by
    unfold logEventProb
    apply Finset.sum_congr rfl
    intro N _
    rw [if_pos (Finset.mem_range.mpr (passLoc_lt x N))]
  rw [hev]
  exact logProb_sum_eq_one hne h0

/-- (1.20): TV distance between the two scales, via sup-over-`E`. -/
theorem prop_1_20 :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
      (∑ M ∈ Finset.range (⌊x⌋₊ + 2),
        |passProb x (x ^ alpha) M - passProb x (x ^ (alpha ^ 2)) M|)
      ≤ C * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
  obtain ⟨C7, X7, hC7, h7⟩ := eq_5_7
  obtain ⟨Xp, hp⟩ := passProb_sum_eq_one
  refine ⟨4 * C7, max X7 Xp, by positivity, fun x hx => ?_⟩
  have hx7 : X7 ≤ x := le_trans (le_max_left _ _) hx
  have hxp : Xp ≤ x := le_trans (le_max_right _ _) hx
  set p : ℕ → ℝ := passProb x (x ^ alpha) with hpdef
  set q : ℕ → ℝ := passProb x (x ^ (alpha ^ 2)) with hqdef
  set s : Finset ℕ := Finset.range (⌊x⌋₊ + 2) with hsdef
  set E : Finset ℕ := s.filter (fun M => q M ≤ p M) with hEdef
  have hsum_p : ∑ M ∈ s, p M = 1 := hp x hxp _ (Or.inl rfl)
  have hsum_q : ∑ M ∈ s, q M = 1 := hp x hxp _ (Or.inr rfl)
  have hTV : ∑ M ∈ s, |p M - q M|
      = 2 * ∑ M ∈ E, (p M - q M) := by
    have hsplit_abs := Finset.sum_filter_add_sum_filter_not s
      (fun M => q M ≤ p M) (fun M => |p M - q M|)
    have hsplit_p := Finset.sum_filter_add_sum_filter_not s
      (fun M => q M ≤ p M) p
    have hsplit_q := Finset.sum_filter_add_sum_filter_not s
      (fun M => q M ≤ p M) q
    have hE_abs : ∑ M ∈ E, |p M - q M| = ∑ M ∈ E, (p M - q M) := by
      apply Finset.sum_congr rfl
      intro M hM
      rw [hEdef] at hM
      simp only [Finset.mem_filter] at hM
      exact abs_of_nonneg (sub_nonneg.mpr hM.2)
    have hnot_abs : ∑ M ∈ s.filter (fun M => ¬ q M ≤ p M), |p M - q M|
        = ∑ M ∈ s.filter (fun M => ¬ q M ≤ p M), (q M - p M) := by
      apply Finset.sum_congr rfl
      intro M hM
      simp only [Finset.mem_filter] at hM
      have h : p M ≤ q M := le_of_not_ge hM.2
      rw [abs_of_nonpos (by linarith : p M - q M ≤ 0)]
      ring
    have hnot_sum : ∑ M ∈ s.filter (fun M => ¬ q M ≤ p M), (q M - p M)
        = (∑ M ∈ s.filter (fun M => ¬ q M ≤ p M), q M)
          - ∑ M ∈ s.filter (fun M => ¬ q M ≤ p M), p M :=
      Finset.sum_sub_distrib _ _
    have hE_sum : ∑ M ∈ E, (p M - q M)
        = (∑ M ∈ E, p M) - ∑ M ∈ E, q M :=
      Finset.sum_sub_distrib _ _
    rw [← hEdef] at hsplit_abs hsplit_p hsplit_q
    linarith [hsplit_abs, hsplit_p, hsplit_q, hE_abs, hnot_abs,
      hnot_sum, hE_sum, hsum_p, hsum_q]
  have hEsub : E ⊆ Finset.range (⌊x⌋₊ + 2) := by
    rw [hEdef, hsdef]
    exact Finset.filter_subset _ _
  have hprob : ∑ M ∈ E, (p M - q M)
      = logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
        - logEventProb (x ^ (alpha ^ 2)) (fun N => passLoc x N ∈ E) := by
    rw [Finset.sum_sub_distrib, hpdef, hqdef, sum_passProb_eq,
      sum_passProb_eq]
  have hbound1 := h7 x hx7 (x ^ alpha) (Or.inl rfl) E hEsub
  have hbound2 := h7 x hx7 (x ^ (alpha ^ 2)) (Or.inr rfl) E hEsub
  have hdiff_bound : |∑ M ∈ E, (p M - q M)|
      ≤ 2 * C7 * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
    rw [hprob]
    have htri : |logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
          - logEventProb (x ^ (alpha ^ 2)) (fun N => passLoc x N ∈ E)|
        ≤ |logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
            - (2 / Real.log (4 / 3)) * Zval x E|
          + |logEventProb (x ^ (alpha ^ 2))
              (fun N => passLoc x N ∈ E)
            - (2 / Real.log (4 / 3)) * Zval x E| := by
      have h := abs_add_le
        (logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
          - (2 / Real.log (4 / 3)) * Zval x E)
        ((2 / Real.log (4 / 3)) * Zval x E
          - logEventProb (x ^ (alpha ^ 2))
            (fun N => passLoc x N ∈ E))
      have heq : (logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
            - (2 / Real.log (4 / 3)) * Zval x E)
          + ((2 / Real.log (4 / 3)) * Zval x E
            - logEventProb (x ^ (alpha ^ 2))
              (fun N => passLoc x N ∈ E))
          = logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
            - logEventProb (x ^ (alpha ^ 2))
              (fun N => passLoc x N ∈ E) := by ring
      rw [heq] at h
      have habs : |(2 / Real.log (4 / 3)) * Zval x E
            - logEventProb (x ^ (alpha ^ 2))
              (fun N => passLoc x N ∈ E)|
          = |logEventProb (x ^ (alpha ^ 2))
              (fun N => passLoc x N ∈ E)
            - (2 / Real.log (4 / 3)) * Zval x E| := by
        rw [← abs_neg]
        congr 1
        ring
      linarith [h, habs.le, habs.ge]
    linarith [htri, hbound1, hbound2]
  calc ∑ M ∈ Finset.range (⌊x⌋₊ + 2),
        |passProb x (x ^ alpha) M - passProb x (x ^ (alpha ^ 2)) M|
      = 2 * ∑ M ∈ E, (p M - q M) := hTV
    _ ≤ 2 * |∑ M ∈ E, (p M - q M)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    _ ≤ 4 * C7 * (Real.log x) ^ (-(1 / 10 : ℝ)) := by
        linarith [hdiff_bound]

/-- Proposition 1.11 (stabilisation of first passage, §5).
For sufficiently large `x`, with `α = 1.001` and `N_y` log-uniform on
odd integers in `[y, y^α]`:
(1.19) `P(T_x(N_y) = ∞) ≤ C * x^{-c}` for `y = x^α` and `y = x^{α²}`;
(1.20) `d_TV(Pass_x(N_{x^α}), Pass_x(N_{x^{α²}})) ≤ C * (log x)^{-c}`,
TV in the paper's (1.9) normalisation (no factor `1/2`), written as the
finite sum over the support bound `passLoc x N ≤ max ⌊x⌋₊ 1`.
Constants `C, c, X₀` are absolute, quantified before `x`. -/
theorem prop_1_11 : ∃ C c X₀ : ℝ, 0 < c ∧ 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    (∀ y : ℝ, y = x ^ alpha ∨ y = x ^ (alpha ^ 2) →
      logEventProb y (fun N => firstPassTime x N = ⊤) ≤ C * x ^ (-c)) ∧
    (∑ M ∈ Finset.range (⌊x⌋₊ + 2),
      |passProb x (x ^ alpha) M - passProb x (x ^ (alpha ^ 2)) M|)
      ≤ C * (Real.log x) ^ (-c) := by
  obtain ⟨C1, c1, X1, hc1, hX1, h119⟩ := prop_1_19
  obtain ⟨C2, X2, hC2, h120⟩ := prop_1_20
  refine ⟨|C1| + |C2| + 1, min c1 (1 / 10), max (max X1 X2) (Real.exp 1),
    lt_min hc1 (by norm_num), ?_, fun x hx => ?_⟩
  · have h := Real.add_one_le_exp (1 : ℝ)
    have hexp : Real.exp 1 ≤ max (max X1 X2) (Real.exp 1) :=
      le_max_right _ _
    linarith
  · have hx1 : X1 ≤ x :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hx2 : X2 ≤ x :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxexp : Real.exp 1 ≤ x :=
      le_trans (le_max_right _ _) hx
    have hlogx : (1 : ℝ) ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hxexp
      rwa [Real.log_exp] at h
    have hx1' : (1 : ℝ) ≤ x := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith [hxexp, Real.exp_pos 1]
    constructor
    · intro y hy
      refine le_trans (h119 x hx1 y hy) ?_
      apply mul_le_mul _ _ (Real.rpow_nonneg (by linarith) _)
        (by positivity)
      · have h1 : C1 ≤ |C1| := le_abs_self C1
        have h2 : (0 : ℝ) ≤ |C2| := abs_nonneg C2
        linarith
      · apply Real.rpow_le_rpow_of_exponent_le hx1'
        have : min c1 (1 / 10 : ℝ) ≤ c1 := min_le_left _ _
        linarith
    · refine le_trans (h120 x hx2) ?_
      apply mul_le_mul _ _ (Real.rpow_nonneg (by linarith) _)
        (by positivity)
      · have h1 : C2 ≤ |C2| := le_abs_self C2
        have h2 : (0 : ℝ) ≤ |C1| := abs_nonneg C1
        linarith
      · apply Real.rpow_le_rpow_of_exponent_le hlogx
        have : min c1 (1 / 10 : ℝ) ≤ 1 / 10 := min_le_right _ _
        linarith


end Collatz.TaoFirstPassage

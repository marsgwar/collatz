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
  sorry

end Collatz.TaoFirstPassage

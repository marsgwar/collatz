import Collatz.TaoFirstPassage

/-!
# Tao 2019, slice 5: Theorem 3.1 and the headline assembly (§3, §1)

Skeleton: definitions and the statements of Theorem 3.1 (Syracuse and
Collatz forms), Theorem 1.6 and Theorem 1.3, proofs pending (`sorry`).
Design approved 2026-12-08 (`~/workspace/thm31-design.md`).
Check with `lake build Collatz.TaoMain` — 0 errors, only the skeleton
`sorry` warning(s).

## What this is

The fifth slice of Tao's "Almost all orbits of the Collatz map attain
almost bounded values" (arXiv:1909.03562): Theorem 3.1 (§3), the
quantitative first-passage estimate obtained by telescoping
Proposition 1.11 (`Collatz.TaoFirstPassage`, §5) over scales
`x, x^α, x^{α²}, …`, and the assembly of the headline Theorems 1.6
(Syracuse) and 1.3 (Collatz) from it via an `ε`-split.

## Paper references (arXiv v7)

- Definition 1.2: `Log(R)` log-uniform on finite nonempty `R ⊂ ℕ+1`;
  "almost all" = logarithmic density 1, equivalently
  `lim_{x→∞} P(P(Log([1,x]))) = 1`. We formalize the equivalent form
  directly (`AlmostAllOdd` / `AlmostAllPos`), avoiding `liminf` API.
- Theorem 3.1: for `N₀ ≥ 2`, `x ≥ 2`,
  `P(Syr_min(Log(odds ∩ [1,x])) > N₀) ≪ log^{-c} N₀`, uniform in both
  variables, and the `Col_min` analogue over `[1,x]`. Stated in
  bad-event form.
- Theorem 1.6 / 1.3: for `f → ∞`, `Syr_min(N) < f(N)` for almost all
  odd `N`, resp. `Col_min(N) < f(N)` for almost all `N`.
- `Col(N) = 3N+1` if `N` odd, `N/2` if `N` even;
  `Syr_min(N) = inf_n Syr^n(N)`, `Col_min(N) = inf_n Col^n(N)`.

Route note (design §2.4): the Col form of Theorem 3.1 is proved
directly by a harmonic odd-part transfer using only
`Col_min(N) ≤ Syr_min(oddPart N)`, not the exact identity (1.2); the
`f`-argument then runs twice.
-/

open Classical
open Collatz.TaoSyracuse
open Collatz.TaoMixing
open Collatz.TaoChernoff
open Collatz.TaoFourier
open Collatz.TaoFirstPassage
open scoped BigOperators

namespace Collatz.TaoMain

/-! ## Orbit minima and the Col map (design §2.1) -/

/-- The Collatz map: `3N+1` if `N` is odd, `N/2` if `N` is even. -/
def Col (N : ℕ) : ℕ := if Odd N then 3 * N + 1 else N / 2

/-- `Syr_min(N) = inf_n Syr^n(N)`, as a natural number (`sInf` on `ℕ`;
the orbit range is nonempty, so the infimum is attained). Junk at
`N = 0` (`syrMin 0 = 0`); statements quantify over odd `N` via the
supports below. -/
noncomputable def syrMin (N : ℕ) : ℕ :=
  sInf (Set.range fun n => Syr^[n] N)

/-- `Col_min(N) = inf_n Col^n(N)`, as a natural number. -/
noncomputable def colMin (N : ℕ) : ℕ :=
  sInf (Set.range fun n => Col^[n] N)

/-- `syrMin N` is below every point of the Syracuse orbit. -/
lemma syrMin_le_iterate (N n : ℕ) : syrMin N ≤ Syr^[n] N :=
  Nat.sInf_le ⟨n, rfl⟩

/-- `syrMin N ≤ N` (the `n = 0` orbit point). -/
lemma syrMin_le_self (N : ℕ) : syrMin N ≤ N := by
  simpa using syrMin_le_iterate N 0

/-- Orbit inclusion: the minimum over a later orbit is no smaller
(the deterministic heart of the §3 step lemma). -/
lemma syrMin_iterate_le (N k : ℕ) : syrMin N ≤ syrMin (Syr^[k] N) := by
  obtain ⟨m, hm⟩ := Nat.sInf_mem (s := Set.range fun n => Syr^[n] (Syr^[k] N))
    ⟨Syr^[k] N, 0, by simp⟩
  calc syrMin N ≤ Syr^[m + k] N := syrMin_le_iterate N (m + k)
    _ = Syr^[m] (Syr^[k] N) := by rw [Function.iterate_add_apply]
    _ = syrMin (Syr^[k] N) := hm

/-- For odd `N` the Syracuse orbit stays odd, so `1 ≤ syrMin N`. -/
lemma one_le_syrMin {N : ℕ} (hN : Odd N) : 1 ≤ syrMin N := by
  obtain ⟨n, hn⟩ := Nat.sInf_mem (s := Set.range fun n => Syr^[n] N)
    ⟨N, 0, by simp⟩
  unfold syrMin
  rw [← hn]
  change 1 ≤ Syr^[n] N
  have hodd : Odd (Syr^[n] N) := syr_iterate_odd hN n
  obtain ⟨k, hk⟩ := hodd
  omega

/-- `syrMin 1 = 1`. -/
lemma syrMin_one : syrMin 1 = 1 :=
  le_antisymm (syrMin_le_self 1) (one_le_syrMin odd_one)

/-- `colMin N` is below every point of the Collatz orbit. -/
lemma colMin_le_iterate (N n : ℕ) : colMin N ≤ Col^[n] N :=
  Nat.sInf_le ⟨n, rfl⟩

/-- `colMin N ≤ N` (the `n = 0` orbit point). -/
lemma colMin_le_self (N : ℕ) : colMin N ≤ N := by
  simpa using colMin_le_iterate N 0

/-- The Collatz orbit of a positive integer stays positive. -/
lemma one_le_Col_iterate {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    1 ≤ Col^[n] N := by
  induction n generalizing N with
  | zero => simpa using hN
  | succ n ih =>
    have ih' : 1 ≤ Col^[n] N := ih hN
    rw [Function.iterate_succ_apply']
    set M := Col^[n] N with hM
    unfold Col
    split_ifs with h
    · omega
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
      omega

/-- For positive `N`, `1 ≤ colMin N`. -/
lemma one_le_colMin {N : ℕ} (hN : 1 ≤ N) : 1 ≤ colMin N := by
  obtain ⟨n, hn⟩ := Nat.sInf_mem (s := Set.range fun n => Col^[n] N)
    ⟨N, 0, by simp⟩
  unfold colMin
  rw [← hn]
  change 1 ≤ Col^[n] N
  exact one_le_Col_iterate hN n

/-- `colMin 1 = 1`. -/
lemma colMin_one : colMin 1 = 1 :=
  le_antisymm (colMin_le_self 1) (one_le_colMin le_rfl)

/-! ## Log-uniform on `[1,x]`, almost-all (design §2.2) -/

/-- Odd integers in `[1, x]`: the support of `Log(2ℕ+1 ∩ [1,x])`. -/
noncomputable def oddUpTo (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Odd

/-- Positive integers in `[1, x]`: the support of `Log([1,x])`. -/
noncomputable def posUpTo (x : ℝ) : Finset ℕ := Finset.Icc 1 ⌊x⌋₊

/-- Event probability under the log-uniform law on odds in `[1, x]`
(paper Definition 1.2). Classical decidability, so no `DecidablePred`
burden downstream. Degenerate (identically `0`) if the support is
empty, which only happens for small `x`. -/
noncomputable def logProbOddUpTo (x : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ N ∈ oddUpTo x, if P N then logProb (oddUpTo x) N else 0

/-- Event probability under the log-uniform law on `[1, x]`. -/
noncomputable def logProbPosUpTo (x : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ N ∈ posUpTo x, if P N then logProb (posUpTo x) N else 0

/-- "`P N` for almost all odd `N`" in the sense of Definition 1.2,
via its equivalent form: the log-uniform probability over odds in
`[1, x]` tends to `1` as `x → ∞`. -/
def AlmostAllOdd (P : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun x => logProbOddUpTo x P) Filter.atTop (nhds 1)

/-- "`P N` for almost all `N`" (logarithmic density 1), equivalent
form as above. -/
def AlmostAllPos (P : ℕ → Prop) : Prop :=
  Filter.Tendsto (fun x => logProbPosUpTo x P) Filter.atTop (nhds 1)

/-- Generic sanity: an event probability under `logProb R` is at most
`1` when `R` is a nonempty finset of positive integers (weights sum
to `1`, `logProb_sum_eq_one`). -/
lemma logProb_event_le_one {R : Finset ℕ} (hR : R.Nonempty)
    (h0 : 0 ∉ R) (P : ℕ → Prop) :
    (∑ N ∈ R, if P N then logProb R N else 0) ≤ 1 := by
  calc (∑ N ∈ R, if P N then logProb R N else 0)
      ≤ ∑ N ∈ R, logProb R N := by
        apply Finset.sum_le_sum
        intro N _
        split_ifs
        · exact le_rfl
        · exact logProb_nonneg R N
    _ = 1 := logProb_sum_eq_one hR h0

/-- Generic sanity: event probabilities are nonnegative. -/
lemma logProb_event_nonneg (R : Finset ℕ) (P : ℕ → Prop) :
    0 ≤ ∑ N ∈ R, if P N then logProb R N else 0 := by
  apply Finset.sum_nonneg
  intro N _
  split_ifs
  · exact logProb_nonneg R N
  · exact le_rfl

/-- `logProbOddUpTo x P ≤ 1` when the support is nonempty. -/
lemma logProbOddUpTo_le_one {x : ℝ} (hx : (oddUpTo x).Nonempty)
    (P : ℕ → Prop) : logProbOddUpTo x P ≤ 1 := by
  apply logProb_event_le_one hx _ P
  simp [oddUpTo]

/-- `logProbPosUpTo x P ≤ 1` when the support is nonempty. -/
lemma logProbPosUpTo_le_one {x : ℝ} (hx : (posUpTo x).Nonempty)
    (P : ℕ → Prop) : logProbPosUpTo x P ≤ 1 := by
  apply logProb_event_le_one hx _ P
  simp [posUpTo]

/-- `logProbOddUpTo` is nonnegative. -/
lemma logProbOddUpTo_nonneg (x : ℝ) (P : ℕ → Prop) :
    0 ≤ logProbOddUpTo x P :=
  logProb_event_nonneg _ _

/-- `logProbPosUpTo` is nonnegative. -/
lemma logProbPosUpTo_nonneg (x : ℝ) (P : ℕ → Prop) :
    0 ≤ logProbPosUpTo x P :=
  logProb_event_nonneg _ _

/-- The trivial predicate holds for almost all odd `N` (probability
exactly `1` once the support is nonempty, i.e. for `x ≥ 1`). -/
lemma almostAllOdd_true : AlmostAllOdd (fun _ => True) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
  have h1 : 1 ∈ oddUpTo x := by
    simp [oddUpTo, Nat.le_floor (by exact_mod_cast hx : (1:ℝ) ≤ x)]
  have hsum := logProb_sum_eq_one (R := oddUpTo x) ⟨1, h1⟩ (by simp [oddUpTo])
  simp [logProbOddUpTo, hsum]

/-- The trivial predicate holds for almost all `N`. -/
lemma almostAllPos_true : AlmostAllPos (fun _ => True) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
  have h1 : 1 ∈ posUpTo x := by
    simp [posUpTo, Nat.le_floor (by exact_mod_cast hx : (1:ℝ) ≤ x)]
  have hsum := logProb_sum_eq_one (R := posUpTo x) ⟨1, h1⟩ (by simp [posUpTo])
  simp [logProbPosUpTo, hsum]

/-! ## Theorem statements (design §2.3, proofs pending) -/

/-! ### Theorem 3.1, Chunk 2: step lemma (scratch_31a.lean, transplanted 2026-12-08) -/

/-! Chunk 2 of §3 (design ~/workspace/thm31-design.md): deterministic
step + probabilistic step `P(B_{x^alpha}) ≥ P(B_x) − C₁(log x)^{−c}`,
where `B_t` is the event that the orbit of `N_{t^alpha}` first passes
below `t` at a location with `syrMin ≤ N₀`. -/

/-- The §3 step event probability `P(B_t)`: `N_{t^alpha}` log-uniform
on odds in `[t^alpha, t^{alpha^2}]`, first passage below `t` finite and
landing at a location whose Syracuse minimum is `≤ N₀`. -/
noncomputable def stepEventProb (N₀ t : ℝ) : ℝ :=
  logEventProb (t ^ alpha)
    (fun N => firstPassTime t N ≠ ⊤ ∧ (syrMin (passLoc t N) : ℝ) ≤ N₀)

/-- Finite first passage: `passLoc` is a genuine orbit point, at the
first time the orbit drops to `≤ x`. -/
lemma passLoc_eq_iterate_of_ne_top {x : ℝ} {N : ℕ}
    (h : firstPassTime x N ≠ ⊤) :
    ∃ k : ℕ, passLoc x N = Syr^[k] N ∧ (Syr^[k] N : ℝ) ≤ x ∧
      ∀ j : ℕ, j < k → x < (Syr^[j] N : ℝ) := by
  unfold firstPassTime at h
  by_cases hex : ∃ n : ℕ, (Syr^[n] N : ℝ) ≤ x
  · refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => ?_⟩
    · unfold passLoc
      rw [dif_pos hex]
    · by_contra hle
      push_neg at hle
      exact absurd (Nat.find_min' hex hle) (by omega)
  · rw [dif_neg hex] at h
    exact absurd rfl h

/-- If some orbit point drops to `≤ x`, first passage is finite. -/
lemma firstPassTime_ne_top_of_exists {x : ℝ} {N : ℕ}
    (h : ∃ n : ℕ, (Syr^[n] N : ℝ) ≤ x) :
    firstPassTime x N ≠ ⊤ := by
  unfold firstPassTime
  rw [dif_pos h]
  simp

/-- `x ≤ x^alpha` for `x ≥ 1` (since `alpha ≥ 1`). -/
lemma le_rpow_alpha {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ alpha := by
  have h := Real.rpow_le_rpow_of_exponent_le hx alpha_gt_one.le
  rwa [Real.rpow_one] at h

/-- Deterministic step (design §3.1): passage below `x` landing in
`E = {syrMin ≤ N₀}` implies passage below the larger threshold
`x^alpha` landing in `E` (earlier passage point, orbit inclusion). -/
lemma step_event_mono {N₀ x : ℝ} (hx : 1 ≤ x) {N : ℕ}
    (hfin : firstPassTime x N ≠ ⊤)
    (hE : (syrMin (passLoc x N) : ℝ) ≤ N₀) :
    firstPassTime (x ^ alpha) N ≠ ⊤ ∧
      (syrMin (passLoc (x ^ alpha) N) : ℝ) ≤ N₀ := by
  obtain ⟨k', hk'loc, hk'le, -⟩ := passLoc_eq_iterate_of_ne_top hfin
  have hk'le' : (Syr^[k'] N : ℝ) ≤ x ^ alpha :=
    le_trans hk'le (le_rpow_alpha hx)
  have hex : ∃ n : ℕ, (Syr^[n] N : ℝ) ≤ x ^ alpha := ⟨k', hk'le'⟩
  refine ⟨firstPassTime_ne_top_of_exists hex, ?_⟩
  set k := Nat.find hex with hk
  have hkk : k ≤ k' := Nat.find_min' hex hk'le'
  have hkloc : passLoc (x ^ alpha) N = Syr^[k] N := by
    unfold passLoc
    rw [dif_pos hex]
  have hsplit : passLoc x N = Syr^[k' - k] (passLoc (x ^ alpha) N) := by
    rw [hk'loc, hkloc, ← Function.iterate_add_apply]
    congr 1
    omega
  have hle : syrMin (passLoc (x ^ alpha) N) ≤ syrMin (passLoc x N) := by
    rw [hsplit]
    exact syrMin_iterate_le _ _
  exact le_trans (by exact_mod_cast hle) hE

/-- Event form of `passProb`: the probability that `Pass_x(N_y)` lands
in `E` is the `passProb` mass of `E` over the support range
`passLoc x N < ⌊x⌋₊ + 2` (`passLoc_lt`). -/
lemma logEventProb_passLoc_mem_eq_sum (x y : ℝ) (E : Set ℕ) :
    logEventProb y (fun N => passLoc x N ∈ E)
      = ∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x y M else 0 := by
  have h1 : logEventProb y (fun N => passLoc x N ∈ E)
      = ∑ N ∈ logInterval y, ∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E ∧ passLoc x N = M then logProb (logInterval y) N else 0 := by
    unfold logEventProb
    apply Finset.sum_congr rfl
    intro N _
    by_cases hE : passLoc x N ∈ E
    · rw [if_pos hE, Finset.sum_eq_single (passLoc x N)]
      · rw [if_pos ⟨hE, rfl⟩]
      · intro M _ hM
        rw [if_neg (fun h => hM h.2.symm)]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (passLoc_lt x N)) hmem
    · rw [if_neg hE]
      symm
      apply Finset.sum_eq_zero
      intro M _
      rw [if_neg (fun h : M ∈ E ∧ passLoc x N = M => hE (h.2 ▸ h.1))]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M _
  by_cases hME : M ∈ E
  · rw [if_pos hME]
    unfold passProb logEventProb
    apply Finset.sum_congr rfl
    intro N _
    by_cases hNM : passLoc x N = M
    · rw [if_pos ⟨hME, hNM⟩, if_pos hNM]
    · rw [if_neg (fun h => hNM h.2), if_neg hNM]
  · rw [if_neg hME]
    apply Finset.sum_eq_zero
    intro N _
    rw [if_neg (fun h => hME h.1)]

/-- Absorption: `x^{-c} ≤ (log x)^{-c}` for `x ≥ e`, `c > 0`
(since `1 ≤ log x ≤ x`). -/
lemma rpow_neg_le_log_rpow_neg {x c : ℝ} (hx : Real.exp 1 ≤ x)
    (hc : 0 < c) : x ^ (-c) ≤ (Real.log x) ^ (-c) := by
  have hx1 : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogx : Real.log x ≤ x := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < x)
    linarith
  rw [Real.rpow_neg (by linarith : (0:ℝ) ≤ x), Real.rpow_neg (by linarith : (0:ℝ) ≤ Real.log x)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) c)
    (Real.rpow_le_rpow (by linarith) hlogx hc.le)

/-- Probabilistic step (design §3.2): `P(B_{x^alpha}) ≥ P(B_x) −
C₁(log x)^{−c}` for large `x`, uniformly in `N₀`. From `prop_1_11`:
(1.20) + `tv_event_le` moves the scale `x^{alpha^2}` to `x^alpha`,
(1.19) discards infinite first passage, and the deterministic step
`step_event_mono` identifies the remaining event inside `B_{x^alpha}`. -/
theorem step_prob : ∃ C₁ c X₁ : ℝ, 0 < C₁ ∧ 0 < c ∧
    ∀ x : ℝ, X₁ ≤ x → ∀ N₀ : ℝ,
      stepEventProb N₀ x
        ≤ stepEventProb N₀ (x ^ alpha) + C₁ * (Real.log x) ^ (-c) := by
  obtain ⟨C, c, X₀, hc, hX₀, h111⟩ := prop_1_11
  refine ⟨2 * |C| + 1, c, max X₀ (Real.exp 1), by positivity, hc,
    fun x hx N₀ => ?_⟩
  have hxX : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  obtain ⟨h119, h120⟩ := h111 x hxX
  set E : Set ℕ := {M | (syrMin M : ℝ) ≤ N₀} with hEdef
  set t : ℝ := (Real.log x) ^ (-c) with htdef
  have ht0 : 0 ≤ t := by
    apply Real.rpow_nonneg
    have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < x)
    have hlog1 : (1 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hxe
    linarith
  -- (1.19) at scale x^{alpha^2}, absorbed into (log x)^{-c}
  have h119b : logEventProb (x ^ (alpha ^ 2))
        (fun N => firstPassTime x N = ⊤) ≤ |C| * t := by
    refine le_trans (h119 _ (Or.inr rfl)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)) ?_
    exact mul_le_mul_of_nonneg_left (rpow_neg_le_log_rpow_neg hxe hc)
      (abs_nonneg C)
  -- TV move: A' ≤ A + |C| t
  have htv : logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E)
      ≤ logEventProb (x ^ (alpha ^ 2)) (fun N => passLoc x N ∈ E)
        + |C| * t := by
    rw [logEventProb_passLoc_mem_eq_sum, logEventProb_passLoc_mem_eq_sum]
    have hdiff : (∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ alpha) M else 0)
        - (∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ (alpha ^ 2)) M else 0)
        = (∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ alpha) M
            - passProb x (x ^ (alpha ^ 2)) M else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro M _
      by_cases hME : M ∈ E <;> simp [hME]
    have hle : |(∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ alpha) M else 0)
        - ∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ (alpha ^ 2)) M else 0| ≤ |C| * t := by
      rw [hdiff]
      exact le_trans (tv_event_le (passProb x (x ^ alpha))
        (passProb x (x ^ (alpha ^ 2))) _ E)
        (le_trans h120 (mul_le_mul_of_nonneg_right (le_abs_self C) ht0))
    have := le_abs_self ((∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ alpha) M else 0)
        - ∑ M ∈ Finset.range (⌊x⌋₊ + 2),
          if M ∈ E then passProb x (x ^ (alpha ^ 2)) M else 0)
    linarith
  -- deterministic inclusion into B_{x^alpha}
  have hsupp : (x ^ alpha) ^ alpha = x ^ (alpha ^ 2) := by
    rw [← Real.rpow_mul (by linarith : (0:ℝ) ≤ x)]
    congr 1
    ring
  have hdet : logEventProb (x ^ (alpha ^ 2))
        (fun N => firstPassTime x N ≠ ⊤ ∧ passLoc x N ∈ E)
      ≤ stepEventProb N₀ (x ^ alpha) := by
    unfold stepEventProb
    rw [hsupp]
    apply logEventProb_mono
    intro N hN
    exact step_event_mono hx1 hN.1 hN.2
  -- A ≤ B_{x^alpha} + (1.19) term
  have hA : logEventProb (x ^ (alpha ^ 2)) (fun N => passLoc x N ∈ E)
      ≤ stepEventProb N₀ (x ^ alpha) + |C| * t := by
    refine le_trans ?_ (add_le_add hdet h119b)
    refine le_trans (logEventProb_mono (fun N hN => ?_)) logEventProb_union_le
    by_cases hfin : firstPassTime x N = ⊤
    · exact Or.inr hfin
    · exact Or.inl ⟨hfin, hN⟩
  -- B_x ≤ A'
  have hBx : stepEventProb N₀ x
      ≤ logEventProb (x ^ alpha) (fun N => passLoc x N ∈ E) := by
    unfold stepEventProb
    apply logEventProb_mono
    intro N hN
    exact hN.2
  have hmain : stepEventProb N₀ x
      ≤ stepEventProb N₀ (x ^ alpha) + 2 * |C| * t := by
    linarith [hBx, htv, hA]
  refine le_trans hmain ?_
  have : (2 * |C| + 1) * t = 2 * |C| * t + t := by ring
  rw [this]
  linarith [ht0]


/-! ### Theorem 3.1, Chunk 3: telescope (scratch_31b.lean, transplanted 2026-12-08) -/

/-! Chunk 3 of §3: telescope + base + bounded cases ⇒ interval bound
`logEventProb x (syrMin > N₀) ≤ C (log N₀)^{-c}` (design §3.3). -/

lemma mem_logInterval_bounds {y : ℝ} {N : ℕ} (hN : N ∈ logInterval y) :
    ⌈y⌉₊ ≤ N ∧ N ≤ ⌊y ^ alpha⌋₊ ∧ Odd N := by
  have h := hN
  simp only [logInterval, Finset.mem_filter, Finset.mem_Icc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma zero_not_mem_logInterval {y : ℝ} (hy : 1 ≤ y) :
    0 ∉ logInterval y := by
  intro h
  have h1 := (mem_logInterval_bounds h).1
  have h2 : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  omega

lemma logEventProb_add_le_one {y : ℝ} {P Q : ℕ → Prop} (hy : 1 ≤ y)
    (hne : (logInterval y).Nonempty)
    (hdisj : ∀ N : ℕ, ¬ (P N ∧ Q N)) :
    logEventProb y P + logEventProb y Q ≤ 1 := by
  unfold logEventProb
  rw [← Finset.sum_add_distrib, ← logProb_sum_eq_one hne
    (zero_not_mem_logInterval hy)]
  apply Finset.sum_le_sum
  intro N _
  by_cases hP : P N <;> by_cases hQ : Q N
  · exact absurd ⟨hP, hQ⟩ (hdisj N)
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ, logProb_nonneg]

lemma one_le_logEventProb_add {y : ℝ} {P Q : ℕ → Prop} (hy : 1 ≤ y)
    (hne : (logInterval y).Nonempty)
    (hcov : ∀ N ∈ logInterval y, P N ∨ Q N) :
    1 ≤ logEventProb y P + logEventProb y Q := by
  unfold logEventProb
  rw [← Finset.sum_add_distrib, ← logProb_sum_eq_one hne
    (zero_not_mem_logInterval hy)]
  apply Finset.sum_le_sum
  intro N hN
  rcases hcov N hN with hP | hQ
  · by_cases hQ : Q N <;> simp [hP, hQ, logProb_nonneg]
  · by_cases hP : P N <;> simp [hP, hQ, logProb_nonneg]

lemma logEventProb_le_one {y : ℝ} {P : ℕ → Prop} (hy : 1 ≤ y) :
    logEventProb y P ≤ 1 := by
  by_cases hne : (logInterval y).Nonempty
  · have h := logEventProb_add_le_one hy hne
      (P := P) (Q := fun _ => False) (fun N h => h.2)
    rw [logEventProb_eq_zero (fun N h => h), add_zero] at h
    exact h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    unfold logEventProb
    rw [hne]
    simp

/-- Base of the telescope: for `t ≤ N₀`, `B_t` holds unless first
passage below `t` is infinite, which (1.19) bounds. -/
theorem stepEventProb_base : ∃ C c X : ℝ, 0 < c ∧
    ∀ t N₀ : ℝ, X ≤ t → t ≤ N₀ →
      (logInterval (t ^ alpha)).Nonempty →
      1 - C * t ^ (-c) ≤ stepEventProb N₀ t := by
  obtain ⟨C, c, X₀, hc, hX₀, h111⟩ := prop_1_11
  refine ⟨|C|, c, max X₀ 1, hc, fun t N₀ ht htN hne => ?_⟩
  have htX : X₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_right _ _) ht
  have hta1 : (1 : ℝ) ≤ t ^ alpha := le_trans ht1 (le_rpow_alpha ht1)
  have hcov : ∀ N ∈ logInterval (t ^ alpha),
      (firstPassTime t N ≠ ⊤ ∧ (syrMin (passLoc t N) : ℝ) ≤ N₀) ∨
        firstPassTime t N = ⊤ := by
    intro N _
    by_cases hfin : firstPassTime t N = ⊤
    · exact Or.inr hfin
    · refine Or.inl ⟨hfin, ?_⟩
      obtain ⟨k, hk, hkle, -⟩ := passLoc_eq_iterate_of_ne_top hfin
      have h1 : (syrMin (passLoc t N) : ℝ) ≤ (passLoc t N : ℝ) := by
        exact_mod_cast syrMin_le_self _
      rw [hk]
      have h2 : (syrMin (Syr^[k] N) : ℝ) ≤ (Syr^[k] N : ℝ) := by
        exact_mod_cast syrMin_le_self _
      linarith
  have h1 := one_le_logEventProb_add hta1 hne hcov
  have h119 := (h111 t htX).1 (t ^ alpha) (Or.inl rfl)
  have h119' : logEventProb (t ^ alpha)
        (fun N => firstPassTime t N = ⊤) ≤ |C| * t ^ (-c) :=
    le_trans h119 (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg (by linarith) _))
  unfold stepEventProb
  linarith

/-- Telescope: iterating `step_prob` over scales `y, y^alpha, …`,
the errors `(log (y^{alpha^j}))^{-c} = alpha^{-cj} (log y)^{-c}`
sum geometrically. -/
theorem stepEventProb_telescope : ∃ C c X : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (y : ℝ) (J : ℕ) (N₀ : ℝ), X ≤ y →
      stepEventProb N₀ y
        ≤ stepEventProb N₀ (y ^ (alpha ^ J)) + C * (Real.log y) ^ (-c) := by
  obtain ⟨C₁, c, X₁, hC₁, hc, hstep⟩ := step_prob
  set r : ℝ := alpha ^ (-c) with hrdef
  have ha1 : (1 : ℝ) < alpha := alpha_gt_one
  have ha0 : (0 : ℝ) < alpha := by linarith
  have hr0 : 0 < r := Real.rpow_pos_of_pos ha0 _
  have hr1 : r < 1 := by
    rw [hrdef, Real.rpow_neg ha0.le]
    rw [inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow ha1 hc
  refine ⟨C₁ / (1 - r), c, max X₁ (Real.exp 1), by positivity, hc,
    fun y J N₀ hy => ?_⟩
  have hyX : X₁ ≤ y := le_trans (le_max_left _ _) hy
  have hye : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy1 : (1 : ℝ) ≤ y := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogy : (1 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hye
  -- sharper induction with the geometric partial sum
  have key : ∀ J : ℕ, stepEventProb N₀ y
      ≤ stepEventProb N₀ (y ^ (alpha ^ J))
        + (C₁ / (1 - r)) * (1 - r ^ J) * (Real.log y) ^ (-c) := by
    intro J
    induction J with
    | zero =>
      simp [Real.rpow_one]
    | succ J ih =>
      set t : ℝ := y ^ (alpha ^ J) with htdef
      have haJ : (1 : ℝ) ≤ alpha ^ J := one_le_pow₀ ha1.le
      have htge : y ≤ t := by
        rw [htdef]
        conv_lhs => rw [← Real.rpow_one y]
        exact Real.rpow_le_rpow_of_exponent_le hy1 haJ
      have htX : X₁ ≤ t := le_trans hyX htge
      have ht0 : (0 : ℝ) < t := Real.rpow_pos_of_pos hy0 _
      have htalpha : t ^ alpha = y ^ (alpha ^ (J + 1)) := by
        rw [htdef, ← Real.rpow_mul hy0.le, pow_succ]
      have hlogt : Real.log t = alpha ^ J * Real.log y := by
        rw [htdef, Real.log_rpow hy0]
      have herr : (Real.log t) ^ (-c) = r ^ J * (Real.log y) ^ (-c) := by
        rw [hlogt, Real.mul_rpow (by positivity) (by linarith)]
        congr 1
        rw [show ((alpha ^ J : ℝ)) = alpha ^ (J : ℝ) by
          rw [Real.rpow_natCast]]
        rw [← Real.rpow_mul ha0.le]
        rw [hrdef, ← Real.rpow_natCast _ J, ← Real.rpow_mul ha0.le]
        congr 1
        ring
      have hst := hstep t htX N₀
      rw [htalpha, herr] at hst
      have hL : (0 : ℝ) ≤ (Real.log y) ^ (-c) :=
        Real.rpow_nonneg (by linarith) _
      have hK : C₁ / (1 - r) * (1 - r ^ (J + 1))
          = C₁ / (1 - r) * (1 - r ^ J) + C₁ * r ^ J := by
        field_simp
        ring
      calc stepEventProb N₀ y
          ≤ stepEventProb N₀ t
            + C₁ / (1 - r) * (1 - r ^ J) * (Real.log y) ^ (-c) := ih
        _ ≤ (stepEventProb N₀ (y ^ (alpha ^ (J + 1)))
              + C₁ * (r ^ J * (Real.log y) ^ (-c)))
            + C₁ / (1 - r) * (1 - r ^ J) * (Real.log y) ^ (-c) := by
            linarith [hst]
        _ = stepEventProb N₀ (y ^ (alpha ^ (J + 1)))
            + C₁ / (1 - r) * (1 - r ^ (J + 1)) * (Real.log y) ^ (-c) := by
            rw [hK]; ring
  refine le_trans (key J) ?_
  have hL : (0 : ℝ) ≤ (Real.log y) ^ (-c) :=
    Real.rpow_nonneg (by linarith) _
  have hrJ : r ^ J ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hK0 : (0 : ℝ) ≤ C₁ / (1 - r) := by positivity
  have : C₁ / (1 - r) * (1 - r ^ J) * (Real.log y) ^ (-c)
      ≤ C₁ / (1 - r) * (Real.log y) ^ (-c) := by
    apply mul_le_mul_of_nonneg_right _ hL
    nlinarith [hK0, hrJ, pow_nonneg hr0.le J]
  linarith

lemma logEventProb_eq_zero_of_mem {y : ℝ} {P : ℕ → Prop}
    (h : ∀ N ∈ logInterval y, ¬ P N) : logEventProb y P = 0 := by
  unfold logEventProb
  apply Finset.sum_eq_zero
  intro N hN
  simp only [h N hN, ite_false]

lemma logInterval_nonempty_of_harmonic {Yh y : ℝ}
    (hyh : ∀ z : ℝ, Yh ≤ z → (1 : ℝ) / 8
      ≤ ∑ N ∈ logInterval z, (1 : ℝ) / N)
    (hy : Yh ≤ y) : (logInterval y).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h := hyh y hy
  rw [hne] at h
  simp at h
  norm_num at h

/-- Scale choice for the telescope: some `alpha^J` brings `L` into
`(M/alpha^2, M/alpha]`. -/
lemma exists_telescope_scale {L M : ℝ} (hM : 0 < M)
    (hL : M / alpha ^ 2 < L) :
    ∃ J : ℕ, M / alpha ^ 2 < L / alpha ^ J ∧ L / alpha ^ J ≤ M / alpha := by
  have ha1 : (1 : ℝ) < alpha := alpha_gt_one
  have ha0 : (0 : ℝ) < alpha := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (alpha * L / M) ha1
  set P : ℕ → Prop := fun J => alpha * L / M ≤ alpha ^ J with hPdef
  have hex : ∃ J, P J := ⟨n, hn.le⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have hJ := Nat.find_spec hex
    have hpow : (0 : ℝ) < alpha ^ Nat.find hex := by positivity
    by_cases hJ0 : Nat.find hex = 0
    · rw [hJ0] at hJ ⊢
      simp only [pow_zero, div_one] at hJ ⊢
      exact hL
    · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
        ⟨Nat.find hex - 1, by omega⟩
      have hmin : ¬ P k := Nat.find_min hex (by omega)
      simp only [hPdef] at hmin
      push Not at hmin
      have hlt : alpha ^ (k + 1) < alpha ^ 2 * L / M := by
        rw [pow_succ]
        have := mul_lt_mul_of_pos_right hmin ha0
        calc alpha ^ k * alpha < (alpha * L / M) * alpha := this
          _ = alpha ^ 2 * L / M := by field_simp
      rw [hk]
      rw [lt_div_iff₀ (by positivity : (0:ℝ) < alpha ^ (k + 1))]
      have hM2 : (0 : ℝ) < M / alpha ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left hlt hM2
      calc M / alpha ^ 2 * alpha ^ (k + 1)
          < M / alpha ^ 2 * (alpha ^ 2 * L / M) := this
        _ = L := by field_simp
  · have hJ := Nat.find_spec hex
    simp only [hPdef] at hJ
    have hpow : (0 : ℝ) < alpha ^ Nat.find hex := by positivity
    rw [div_le_iff₀ hpow]
    have h := mul_le_mul_of_nonneg_left hJ (le_of_lt (show (0:ℝ) < M / alpha by positivity))
    calc M / alpha * alpha ^ Nat.find hex
        ≥ M / alpha * (alpha * L / M) := h
      _ = L := by field_simp

lemma telescope_error_le {ct c M l : ℝ} (hM : 1 ≤ M)
    (hl : M / alpha ^ 2 < l) (hc0 : 0 < c) (hc : c ≤ ct) :
    l ^ (-ct) ≤ (alpha ^ 2) ^ ct * M ^ (-c) := by
  have ha0 : (0 : ℝ) < alpha := by linarith [alpha_gt_one]
  have hM0 : (0 : ℝ) < M := by linarith
  have hl0 : (0 : ℝ) < l := lt_trans (by positivity) hl
  calc l ^ (-ct) ≤ (M / alpha ^ 2) ^ (-ct) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hl.le (by linarith)
    _ = (alpha ^ 2) ^ ct * M ^ (-ct) := by
        rw [Real.div_rpow hM0.le (by positivity), Real.rpow_neg hM0.le,
          Real.rpow_neg (by positivity : (0:ℝ) ≤ alpha ^ 2)]
        field_simp
    _ ≤ (alpha ^ 2) ^ ct * M ^ (-c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)

lemma base_error_le {cb c M l : ℝ} (hM : 1 ≤ M) (hcb : 0 < cb)
    (hl : M / alpha ^ 2 < l) (hc : c ≤ cb / alpha ^ 2) :
    (Real.exp l) ^ (-cb) ≤ M ^ (-c) := by
  have ha0 : (0 : ℝ) < alpha := by linarith [alpha_gt_one]
  have h1 : (Real.exp l) ^ (-cb)
      ≤ (Real.exp (M / alpha ^ 2)) ^ (-cb) :=
    Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (Real.exp_le_exp.mpr hl.le)
      (by linarith)
  have h2 : (Real.exp (M / alpha ^ 2)) ^ (-cb)
      = (Real.exp M) ^ (-(cb / alpha ^ 2)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.log_exp]
    congr 1
    field_simp
  have h3 : (Real.exp M) ^ (-(cb / alpha ^ 2))
      ≤ (Real.log (Real.exp M)) ^ (-(cb / alpha ^ 2)) :=
    rpow_neg_le_log_rpow_neg
      (Real.exp_le_exp.mpr hM) (by positivity)
  rw [Real.log_exp] at h3
  exact le_trans h1 (le_trans (le_of_eq h2)
    (le_trans h3 (Real.rpow_le_rpow_of_exponent_le hM (by linarith))))

lemma one_le_const_mul_rpow_neg {C c M T : ℝ} (hc : 0 < c)
    (hT : 1 ≤ Real.log T)
    (hM : 0 < M) (hMle : M ≤ alpha ^ 2 * Real.log T)
    (hC : (alpha ^ 2 * Real.log T) ^ c ≤ C) :
    1 ≤ C * M ^ (-c) := by
  have ha0 : (0 : ℝ) < alpha := by linarith [alpha_gt_one]
  have hA : (0 : ℝ) < alpha ^ 2 * Real.log T := by positivity
  have h1 : (alpha ^ 2 * Real.log T) ^ (-c) ≤ M ^ (-c) :=
    Real.rpow_le_rpow_of_nonpos hM hMle (by linarith)
  have h2 : (alpha ^ 2 * Real.log T) ^ c
        * (alpha ^ 2 * Real.log T) ^ (-c)
      ≤ C * M ^ (-c) :=
    mul_le_mul hC h1 (Real.rpow_nonneg hA.le _)
      (le_trans (Real.rpow_nonneg hA.le _) hC)
  have h3 : (alpha ^ 2 * Real.log T) ^ c
        * (alpha ^ 2 * Real.log T) ^ (-c) = 1 := by
    rw [← Real.rpow_add hA]
    simp
  rwa [h3] at h2

/-- Interval bound (design §3.3): the log-uniform probability that
`Syr_min(N) > N₀` for `N` odd in `[x, x^alpha]` is
`O((log N₀)^{-c})`, uniformly in `N₀ ≥ 2` and `x ≥ 2`. Telescope
from scale `y ≍ N₀^{1/alpha^2}` (where `B_y ≈ 1` by (1.19)) up to
`x^{1/alpha}`; bounded `N₀` and `x^alpha ≤ N₀` are trivial. -/
theorem interval_bound : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ N₀ x : ℝ, 2 ≤ N₀ → 2 ≤ x →
      logEventProb x (fun N => N₀ < syrMin N)
        ≤ C * (Real.log N₀) ^ (-c) := by
  obtain ⟨Ct, ct, Xt, hCt, hct, htel⟩ := stepEventProb_telescope
  obtain ⟨Cb, cb, Xb, hcb, hbase⟩ := stepEventProb_base
  obtain ⟨Yh, hyh⟩ := logInterval_harmonic_ge
  set T : ℝ := max (max Xt Xb) (max Yh (Real.exp 1)) with hTdef
  have ha1 : (1 : ℝ) < alpha := alpha_gt_one
  have ha0 : (0 : ℝ) < alpha := by linarith
  have hTe : Real.exp 1 ≤ T :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hT1 : (1 : ℝ) ≤ T := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlogT : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hTe
  set c : ℝ := min ct (cb / alpha ^ 2) with hcdef
  have hc : 0 < c := lt_min hct (by positivity)
  set C : ℝ := Ct * (alpha ^ 2) ^ ct + |Cb|
    + (alpha ^ 2 * Real.log T) ^ c + 1 with hCdef
  have hC : 0 < C := by
    rw [hCdef]
    positivity
  refine ⟨C, c, hC, hc, fun N₀ x hN₀ hx => ?_⟩
  set M : ℝ := Real.log N₀ with hMdef
  have hN₀0 : (0 : ℝ) < N₀ := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hM0 : 0 < M := Real.log_pos (by linarith)
  have hRHS : (0 : ℝ) ≤ C * M ^ (-c) :=
    mul_nonneg hC.le (Real.rpow_nonneg hM0.le _)
  by_cases hcaseA : x ^ alpha ≤ N₀
  · -- support lies below `N₀`: bad event empty
    have h0 : logEventProb x (fun N => N₀ < syrMin N) = 0 := by
      apply logEventProb_eq_zero_of_mem
      intro N hN
      have hNle : (N : ℝ) ≤ x ^ alpha :=
        le_trans (by exact_mod_cast (mem_logInterval_bounds hN).2.1)
          (Nat.floor_le (by positivity))
      have hmin : (syrMin N : ℝ) ≤ N := by
        exact_mod_cast syrMin_le_self N
      simp only [not_lt]
      linarith
    rw [h0]
    exact hRHS
  by_cases hcaseB : N₀ ≤ T ^ (alpha ^ 2)
  · -- bounded `N₀`: trivial bound, `C` absorbs
    have hprob : logEventProb x (fun N => N₀ < syrMin N) ≤ 1 :=
      logEventProb_le_one (by linarith)
    have hMle : M ≤ alpha ^ 2 * Real.log T := by
      have h := Real.log_le_log hN₀0 hcaseB
      rw [Real.log_rpow (by linarith : (0:ℝ) < T)] at h
      exact h
    have hCge : (alpha ^ 2 * Real.log T) ^ c ≤ C := by
      rw [hCdef]
      have h1 : (0:ℝ) ≤ Ct * (alpha ^ 2) ^ ct := by positivity
      have h2 : (0:ℝ) ≤ |Cb| := abs_nonneg _
      linarith
    exact le_trans hprob
      (one_le_const_mul_rpow_neg hc hlogT hM0 hMle hCge)
  -- main case: `x^alpha > N₀ > T^(alpha^2)`
  push Not at hcaseA hcaseB
  have hMgt : alpha ^ 2 * Real.log T < M := by
    have h := Real.log_lt_log (by positivity : (0:ℝ) < T ^ (alpha ^ 2))
      hcaseB
    rwa [Real.log_rpow (by linarith : (0:ℝ) < T)] at h
  have hM1 : (1 : ℝ) ≤ M := by nlinarith [hMgt, hlogT, ha1]
  set s : ℝ := x ^ (1 / alpha) with hsdef
  have hs0 : (0 : ℝ) < s := Real.rpow_pos_of_pos hx0 _
  have hs_alpha : s ^ alpha = x := by
    rw [hsdef, ← Real.rpow_mul hx0.le]
    rw [show (1 / alpha) * alpha = 1 by field_simp, Real.rpow_one]
  have hlogs : Real.log s = Real.log x / alpha := by
    rw [hsdef, Real.log_rpow hx0]
    ring
  have hL : M / alpha ^ 2 < Real.log s := by
    have h1 : M < alpha * Real.log x := by
      have h := Real.log_lt_log hN₀0 hcaseA
      rwa [Real.log_rpow hx0] at h
    rw [hlogs, div_lt_div_iff₀ (by positivity) ha0]
    nlinarith [h1, ha0, hM0]
  obtain ⟨J, hl1, hl2⟩ := exists_telescope_scale hM0 hL
  set l : ℝ := Real.log s / alpha ^ J with hldef
  set y : ℝ := Real.exp l with hydef
  have hy0 : (0 : ℝ) < y := Real.exp_pos _
  have hlogy : Real.log y = l := Real.log_exp l
  have hyT : T < y := by
    have hlT : Real.log T < l := by
      have : Real.log T < M / alpha ^ 2 := by
        rw [lt_div_iff₀ (by positivity : (0:ℝ) < alpha ^ 2)]
        nlinarith [hMgt]
      linarith [hl1]
    calc T = Real.exp (Real.log T) := (Real.exp_log (by linarith)).symm
      _ < Real.exp l := Real.exp_lt_exp.mpr hlT
      _ = y := rfl
  have hy1 : (1 : ℝ) ≤ y := by linarith [hyT, hT1]
  have hyN₀ : y ≤ N₀ := by
    have hlM : l ≤ M := le_trans hl2 (by
      rw [div_le_iff₀ ha0]
      nlinarith [hM0, ha1])
    calc y = Real.exp l := rfl
      _ ≤ Real.exp M := Real.exp_le_exp.mpr hlM
      _ = N₀ := Real.exp_log hN₀0
  have hyXt : Xt ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hyT.le
  have hyXb : Xb ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hyT.le
  have hyYh : Yh ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hyT.le
  have hytop : y ^ (alpha ^ J) = s := by
    rw [hydef, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have hpow : (alpha : ℝ) ^ J ≠ 0 := by positivity
    rw [hldef, div_mul_cancel₀ _ hpow, Real.exp_log hs0]
  have hne_y : (logInterval (y ^ alpha)).Nonempty := by
    apply logInterval_nonempty_of_harmonic hyh
    exact le_trans hyYh (le_rpow_alpha hy1)
  have hbase' := hbase y N₀ hyXb hyN₀ hne_y
  have htel' := htel y J N₀ hyXt
  rw [hytop, hlogy] at htel'
  -- bad event on `[x, x^alpha]` is disjoint from `B_s`
  have hxYh : Yh ≤ x := by
    have hTx : T < x := by
      by_contra h
      push Not at h
      have h1 : x ^ alpha ≤ T ^ alpha :=
        Real.rpow_le_rpow hx0.le h ha0.le
      have h2 : T ^ alpha ≤ T ^ (alpha ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by nlinarith [ha1])
      linarith [hcaseA, hcaseB]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTx.le
  have hne_x : (logInterval x).Nonempty :=
    logInterval_nonempty_of_harmonic hyh hxYh
  have hdisj : logEventProb x (fun N => N₀ < syrMin N)
      + stepEventProb N₀ s ≤ 1 := by
    unfold stepEventProb
    rw [hs_alpha]
    apply logEventProb_add_le_one (by linarith) hne_x
    intro N h
    obtain ⟨hbad, hfin, hE⟩ := h
    obtain ⟨k, hk, -, -⟩ := passLoc_eq_iterate_of_ne_top hfin
    have hle : syrMin N ≤ syrMin (passLoc s N) := by
      rw [hk]
      exact syrMin_iterate_le N k
    have hle' : (syrMin N : ℝ) ≤ N₀ :=
      le_trans (by exact_mod_cast hle) hE
    linarith
  -- error conversions
  have hMc : (0 : ℝ) ≤ M ^ (-c) := Real.rpow_nonneg hM0.le _
  have htele_err : Ct * l ^ (-ct)
      ≤ (Ct * (alpha ^ 2) ^ ct) * M ^ (-c) := by
    have h := telescope_error_le (c := c) hM1 hl1 hc (min_le_left ct _)
    have := mul_le_mul_of_nonneg_left h hCt.le
    calc Ct * l ^ (-ct) ≤ Ct * ((alpha ^ 2) ^ ct * M ^ (-c)) := this
      _ = (Ct * (alpha ^ 2) ^ ct) * M ^ (-c) := by ring
  have hbase_err : Cb * y ^ (-cb) ≤ |Cb| * M ^ (-c) := by
    have h := base_error_le (c := c) hM1 hcb hl1 (min_le_right ct _)
    rw [hydef]
    exact mul_le_mul (le_abs_self Cb) h (Real.rpow_nonneg (Real.exp_pos l).le _) (abs_nonneg Cb)
  have hCeq : C * M ^ (-c) = (Ct * (alpha ^ 2) ^ ct) * M ^ (-c)
      + |Cb| * M ^ (-c)
      + ((alpha ^ 2 * Real.log T) ^ c + 1) * M ^ (-c) := by
    rw [hCdef]; ring
  have hnonneg : (0 : ℝ)
      ≤ ((alpha ^ 2 * Real.log T) ^ c + 1) * M ^ (-c) := by
    apply mul_nonneg _ hMc
    positivity
  rw [hCeq]
  linarith [hdisj, hbase', htel', htele_err, hbase_err, hnonneg]

/-! ### Theorem 3.1, Chunk 4: covering (scratch_31c.lean, transplanted 2026-12-08) -/

/-- Membership in a log-interval, unfolded. -/
lemma mem_logInterval_iff {y : ℝ} (hy : 0 ≤ y) {N : ℕ} :
    N ∈ logInterval y ↔ Odd N ∧ y ≤ (N : ℝ) ∧ (N : ℝ) ≤ y ^ alpha := by
  simp only [logInterval, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hodd⟩
    refine ⟨hodd, Nat.ceil_le.mp h1, ?_⟩
    exact (Nat.le_floor_iff (Real.rpow_nonneg hy alpha)).mp h2
  · rintro ⟨hodd, h1, h2⟩
    exact ⟨⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩, hodd⟩

/-- The covering scales `y_k = x ^ (alpha ^ (k+1))⁻¹`, so that
`logInterval (y_k) = odds in [x^{alpha^{-(k+1)}}, x^{alpha^{-k}}]`. -/
noncomputable def coverScale (x : ℝ) (k : ℕ) : ℝ :=
  x ^ ((alpha ^ (k + 1))⁻¹)

lemma coverScale_pow_alpha {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (coverScale x k) ^ alpha = x ^ ((alpha ^ k)⁻¹) := by
  have ha0 : (0:ℝ) < alpha := by linarith [alpha_gt_one]
  unfold coverScale
  rw [← Real.rpow_mul hx]
  congr 1
  rw [pow_succ]
  field_simp

/-- Event probability under `logProb R` as a ratio of harmonic masses. -/
lemma logProb_event_eq_div (R : Finset ℕ) (P : ℕ → Prop) :
    (∑ N ∈ R, if P N then logProb R N else 0)
      = (∑ N ∈ R, if P N then (N : ℝ)⁻¹ else 0)
        / (∑ N ∈ R, (N : ℝ)⁻¹) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro N hN
  by_cases hP : P N
  · rw [if_pos hP, if_pos hP]
    unfold logProb
    rw [if_pos hN]
  · rw [if_neg hP, if_neg hP, zero_div]

/-- `2 ^ alpha ≤ 3`, since `alpha = 1.001 ≤ 3/2` and `2^{3/2} = √8 ≤ 3`. -/
lemma two_rpow_alpha_le_three : (2:ℝ) ^ alpha ≤ 3 := by
  have ha : alpha ≤ 3 / 2 := by
    unfold alpha
    norm_num
  have h1 : (2:ℝ) ^ alpha ≤ (2:ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
  have h2 : (2:ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    have hsq : ((2:ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hnn : (0:ℝ) ≤ (2:ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith [hsq, hnn]
  exact le_trans h1 h2


/-- Some covering scale drops to `≤ 2`. -/
lemma exists_coverScale_le_two {x : ℝ} (hx : 2 ≤ x) :
    ∃ K : ℕ, coverScale x K ≤ 2 := by
  have ha1 : (1:ℝ) < alpha := alpha_gt_one
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.log x / Real.log 2) ha1
  refine ⟨m, ?_⟩
  have hpow : Real.log x / Real.log 2 ≤ alpha ^ (m + 1) := by
    calc Real.log x / Real.log 2 ≤ alpha ^ m := hm.le
      _ ≤ alpha ^ (m + 1) := by
          rw [pow_succ]
          nlinarith [pow_pos (by linarith : (0:ℝ) < alpha) m, ha1]
  have hexp : (alpha ^ (m + 1))⁻¹ * Real.log x ≤ Real.log 2 := by
    rw [inv_mul_le_iff₀ (pow_pos (by linarith : (0:ℝ) < alpha) _)]
    rw [div_le_iff₀ hlog2] at hpow
    linarith [hpow]
  unfold coverScale
  rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < x)]
  calc Real.exp (Real.log x * (alpha ^ (m + 1))⁻¹)
      ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm]
        exact hexp
    _ = 2 := Real.exp_log (by norm_num)

/-- Every bad-sized `N ≤ x` lies in some covering interval
`[coverScale x k, x ^ (alpha^k)⁻¹]` with `k ≤ K`. -/
lemma exists_cover_mem {x : ℝ} {N K : ℕ} (hx : 2 ≤ x)
    (hK : coverScale x K ≤ 2) (hNx : (N : ℝ) ≤ x) (hN3 : 3 ≤ N) :
    ∃ k : ℕ, k ≤ K ∧ coverScale x k ≤ (N : ℝ)
      ∧ (N : ℝ) ≤ x ^ ((alpha ^ k)⁻¹) := by
  have hex : ∃ k : ℕ, coverScale x k ≤ (N : ℝ) :=
    ⟨K, le_trans hK (by exact_mod_cast le_trans (by norm_num : 2 ≤ 3) hN3)⟩
  set k := Nat.find hex with hkdef
  have hkN : coverScale x k ≤ (N : ℝ) := Nat.find_spec hex
  have hkK : k ≤ K := Nat.find_min' hex (le_trans hK
    (by exact_mod_cast le_trans (by norm_num : 2 ≤ 3) hN3))
  refine ⟨k, hkK, hkN, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0]
    simp only [pow_zero, inv_one, Real.rpow_one]
    exact hNx
  · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hmin : ¬ coverScale x k' ≤ (N : ℝ) :=
      Nat.find_min hex (by omega)
    push_neg at hmin
    unfold coverScale at hmin
    rw [hk']
    exact hmin.le

/-- Two covering intervals containing `N` have indices within `1`. -/
lemma cover_index_le {x : ℝ} {N k j : ℕ} (hx : 2 ≤ x)
    (hk : N ∈ logInterval (coverScale x k))
    (hj : N ∈ logInterval (coverScale x j)) :
    j ≤ k + 1 := by
  have ha1 : (1:ℝ) < alpha := alpha_gt_one
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hcs : ∀ i : ℕ, 0 ≤ coverScale x i := fun i =>
    Real.rpow_nonneg hx0 _
  rw [mem_logInterval_iff (hcs k)] at hk
  rw [mem_logInterval_iff (hcs j)] at hj
  rw [coverScale_pow_alpha hx0] at hk hj
  have hle : x ^ ((alpha ^ (k + 1))⁻¹) ≤ x ^ ((alpha ^ j)⁻¹) :=
    le_trans hk.2.1 hj.2.2
  have hexp : (alpha ^ (k + 1))⁻¹ ≤ (alpha ^ j)⁻¹ := by
    by_contra h
    push_neg at h
    have := Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1:ℝ) < x) h
    linarith
  have hpow : alpha ^ j ≤ alpha ^ (k + 1) := by
    have h1 : (0:ℝ) < alpha ^ j := pow_pos (by linarith) j
    have h2 : (0:ℝ) < alpha ^ (k + 1) := pow_pos (by linarith) _
    exact (inv_le_inv₀ h2 h1).mp hexp
  exact (pow_le_pow_iff_right₀ ha1).mp hpow


/-- Covering intervals sit inside `oddUpTo x`. -/
lemma logInterval_coverScale_subset {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    logInterval (coverScale x k) ⊆ oddUpTo x := by
  intro N hN
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hcs : 0 ≤ coverScale x k := Real.rpow_nonneg hx0 _
  rw [mem_logInterval_iff hcs, coverScale_pow_alpha hx0] at hN
  have hexp : (alpha ^ k)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ alpha_gt_one.le)
  have hNx : (N : ℝ) ≤ x := by
    calc (N : ℝ) ≤ x ^ ((alpha ^ k)⁻¹) := hN.2.2
      _ ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ = x := Real.rpow_one x
  have hN1 : 1 ≤ N := by
    rcases hN.1 with ⟨m, hm⟩
    omega
  simp only [oddUpTo, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hN1, Nat.le_floor hNx⟩, hN.1⟩

/-- Number of covering intervals (among the first `K+1`) containing `N`. -/
noncomputable def coverCount (x : ℝ) (K N : ℕ) : ℕ :=
  ((Finset.range (K + 1)).filter
    (fun k => N ∈ logInterval (coverScale x k))).card

/-- Sum over covering intervals, swapped to a weighted sum over `[1,x]`. -/
lemma sum_cover_eq {x : ℝ} (hx : 2 ≤ x) (K : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (K + 1),
        ∑ N ∈ logInterval (coverScale x k), g N)
      = ∑ N ∈ oddUpTo x, (coverCount x K N : ℝ) * g N := by
  have step1 : ∀ k : ℕ, (∑ N ∈ logInterval (coverScale x k), g N)
      = ∑ N ∈ oddUpTo x,
          if N ∈ logInterval (coverScale x k) then g N else 0 := by
    intro k
    calc (∑ N ∈ logInterval (coverScale x k), g N)
        = ∑ N ∈ logInterval (coverScale x k),
            if N ∈ logInterval (coverScale x k) then g N else 0 :=
          Finset.sum_congr rfl (fun N hN => (if_pos hN).symm)
      _ = ∑ N ∈ oddUpTo x,
            if N ∈ logInterval (coverScale x k) then g N else 0 :=
          (Finset.sum_subset (logInterval_coverScale_subset hx k)
            (fun N _ hN => if_neg hN))
  rw [Finset.sum_congr rfl (fun k _ => step1 k), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N _
  rw [← Finset.sum_filter]
  simp [coverCount, Finset.sum_const, nsmul_eq_mul]

/-- Each `N` lies in at most two covering intervals. -/
lemma coverCount_le_two {x : ℝ} (hx : 2 ≤ x) (K N : ℕ) :
    coverCount x K N ≤ 2 := by
  set s := (Finset.range (K + 1)).filter
    (fun k => N ∈ logInterval (coverScale x k)) with hsdef
  have hcount : coverCount x K N = s.card := rfl
  rw [hcount]
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · have hsub : s ⊆ Finset.Icc (s.min' hs) (s.min' hs + 1) := by
      intro j hj
      have hjmem : N ∈ logInterval (coverScale x j) := by
        have := Finset.mem_filter.mp hj
        exact this.2
      have hminmem : N ∈ logInterval (coverScale x (s.min' hs)) := by
        have := Finset.mem_filter.mp (s.min'_mem hs)
        exact this.2
      simp only [Finset.mem_Icc]
      exact ⟨s.min'_le j hj, cover_index_le hx hminmem hjmem⟩
    calc s.card ≤ (Finset.Icc (s.min' hs) (s.min' hs + 1)).card :=
          Finset.card_le_card hsub
      _ = 2 := by simp only [Nat.card_Icc]; omega


/-- Bad harmonic mass in one covering interval, from `interval_bound`
(for `coverScale x k < 2` the interval contains no bad `N` at all). -/
lemma cover_badMass_le {C₁ c₁ N₀ x : ℝ} (hC₁ : 0 < C₁)
    (hbound : ∀ N₀ x : ℝ, 2 ≤ N₀ → 2 ≤ x →
      logEventProb x (fun N => N₀ < syrMin N)
        ≤ C₁ * (Real.log N₀) ^ (-c₁))
    (hN₀ : 2 ≤ N₀) (hx : 2 ≤ x) (k : ℕ) :
    (∑ N ∈ logInterval (coverScale x k),
        if N₀ < (syrMin N : ℝ) then (N : ℝ)⁻¹ else 0)
      ≤ C₁ * (Real.log N₀) ^ (-c₁)
        * ∑ N ∈ logInterval (coverScale x k), (N : ℝ)⁻¹ := by
  set y := coverScale x k with hydef
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hHnn : 0 ≤ ∑ N ∈ logInterval y, (N : ℝ)⁻¹ :=
    Finset.sum_nonneg (fun N _ => by positivity)
  have hRHSnn : 0 ≤ C₁ * (Real.log N₀) ^ (-c₁)
      * ∑ N ∈ logInterval y, (N : ℝ)⁻¹ := by
    apply mul_nonneg _ hHnn
    exact mul_nonneg hC₁.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  by_cases hy2 : 2 ≤ y
  · have h := hbound N₀ y hN₀ hy2
    unfold logEventProb at h
    rw [logProb_event_eq_div] at h
    by_cases hH : (∑ N ∈ logInterval y, (N : ℝ)⁻¹) = 0
    · have hB : (∑ N ∈ logInterval y,
          if N₀ < (syrMin N : ℝ) then (N : ℝ)⁻¹ else 0) ≤ 0 := by
        calc _ ≤ ∑ N ∈ logInterval y, (N : ℝ)⁻¹ := by
              apply Finset.sum_le_sum
              intro N _
              split_ifs
              · exact le_rfl
              · positivity
          _ = 0 := hH
      exact le_trans hB hRHSnn
    · have hHpos : 0 < ∑ N ∈ logInterval y, (N : ℝ)⁻¹ :=
        lt_of_le_of_ne hHnn (Ne.symm hH)
      calc (∑ N ∈ logInterval y,
            if N₀ < (syrMin N : ℝ) then (N : ℝ)⁻¹ else 0)
          = ((∑ N ∈ logInterval y,
              if N₀ < (syrMin N : ℝ) then (N : ℝ)⁻¹ else 0)
            / ∑ N ∈ logInterval y, (N : ℝ)⁻¹)
            * ∑ N ∈ logInterval y, (N : ℝ)⁻¹ := by
            rw [div_mul_cancel₀ _ hH]
        _ ≤ C₁ * (Real.log N₀) ^ (-c₁)
            * ∑ N ∈ logInterval y, (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h hHnn
  · push_neg at hy2
    have hB : (∑ N ∈ logInterval y,
        if N₀ < (syrMin N : ℝ) then (N : ℝ)⁻¹ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro N hN
      rw [mem_logInterval_iff hy0] at hN
      by_cases hP : N₀ < (syrMin N : ℝ)
      · exfalso
        have hNgt : (2:ℝ) < N := by
          have h1 : (syrMin N : ℝ) ≤ N := by exact_mod_cast syrMin_le_self N
          linarith
        have hNlt : (N : ℝ) < 3 := by
          calc (N : ℝ) ≤ y ^ alpha := hN.2.2
            _ < (2:ℝ) ^ alpha :=
                Real.rpow_lt_rpow hy0 hy2 (by linarith [alpha_gt_one])
            _ ≤ 3 := two_rpow_alpha_le_three
        have h2N : 2 < N := by exact_mod_cast hNgt
        have hN3 : N < 3 := by exact_mod_cast hNlt
        omega
      · rw [if_neg hP]
    rw [hB]
    exact hRHSnn


/-- Theorem 3.1 (Syracuse form): the log-uniform probability that
`Syr_min(N) > N₀`, for `N` odd in `[1, x]`, is `O(log^{-c} N₀)`,
uniformly in `N₀ ≥ 2` and `x ≥ 2`. Bad-event form. -/
theorem thm_3_1_syr : ∃ C c : ℝ, 0 < c ∧ ∀ (N₀ x : ℝ), 2 ≤ N₀ → 2 ≤ x →
    logProbOddUpTo x (fun N => N₀ < syrMin N) ≤ C * (Real.log N₀) ^ (-c) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hbound⟩ := interval_bound
  refine ⟨2 * C₁, c₁, hc₁, fun N₀ x hN₀ hx => ?_⟩
  have hx0 : (0:ℝ) ≤ x := by linarith
  set P : ℕ → Prop := fun N => N₀ < (syrMin N : ℝ) with hPdef
  set H : ℝ := ∑ N ∈ oddUpTo x, (N : ℝ)⁻¹ with hHdef
  set B : ℝ := ∑ N ∈ oddUpTo x, if P N then (N : ℝ)⁻¹ else 0 with hBdef
  have hprob : logProbOddUpTo x (fun N => N₀ < syrMin N) = B / H := by
    unfold logProbOddUpTo
    rw [logProb_event_eq_div]
  have hHpos : 0 < H := by
    have h1mem : 1 ∈ oddUpTo x := by
      simp only [oddUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Nat.le_floor (show (1:ℝ) ≤ x by linarith)⟩, odd_one⟩
    calc (0:ℝ) < ((1 : ℕ) : ℝ)⁻¹ := by norm_num
      _ ≤ H := Finset.single_le_sum
          (fun N _ => by positivity : ∀ N ∈ oddUpTo x, 0 ≤ (N : ℝ)⁻¹) h1mem
  obtain ⟨K, hK⟩ := exists_coverScale_le_two hx
  -- Sum of bad masses over covering intervals.
  have hsumB : (∑ k ∈ Finset.range (K + 1),
        ∑ N ∈ logInterval (coverScale x k),
          if P N then (N : ℝ)⁻¹ else 0)
      ≤ C₁ * (Real.log N₀) ^ (-c₁)
        * ∑ k ∈ Finset.range (K + 1),
            ∑ N ∈ logInterval (coverScale x k), (N : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    exact cover_badMass_le hC₁ hbound hN₀ hx k
  -- Swap sums; count weights.
  rw [sum_cover_eq hx K (fun N => if P N then (N : ℝ)⁻¹ else 0)] at hsumB
  rw [sum_cover_eq hx K (fun N => (N : ℝ)⁻¹)] at hsumB
  have hHle : (∑ N ∈ oddUpTo x, (coverCount x K N : ℝ) * (N : ℝ)⁻¹)
      ≤ 2 * H := by
    rw [hHdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro N _
    have hc2 : (coverCount x K N : ℝ) ≤ 2 := by
      exact_mod_cast coverCount_le_two hx K N
    calc (coverCount x K N : ℝ) * (N : ℝ)⁻¹
        ≤ 2 * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = 2 * (N : ℝ)⁻¹ := rfl
  have hBle : B ≤ ∑ N ∈ oddUpTo x,
      (coverCount x K N : ℝ) * (if P N then (N : ℝ)⁻¹ else 0) := by
    apply Finset.sum_le_sum
    intro N hN
    by_cases hP : P N
    · rw [if_pos hP]
      have hNodd : Odd N := by
        have := Finset.mem_filter.mp hN
        exact this.2
      have hNx : (N : ℝ) ≤ x := by
        have hle : N ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp
          (Finset.mem_filter.mp hN).1).2
        calc (N : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hle
          _ ≤ x := Nat.floor_le hx0
      have hN3 : 3 ≤ N := by
        have h1 : (syrMin N : ℝ) ≤ N := by exact_mod_cast syrMin_le_self N
        have hgt : (2:ℝ) < N := by
          have : N₀ < (syrMin N : ℝ) := hP
          linarith
        have : 2 < N := by exact_mod_cast hgt
        omega
      obtain ⟨k, hkK, hklo, hkhi⟩ := exists_cover_mem hx hK hNx hN3
      have hkN : N ∈ logInterval (coverScale x k) := by
        refine (mem_logInterval_iff (Real.rpow_nonneg hx0 _)).mpr
          ⟨hNodd, hklo, ?_⟩
        have h := hkhi
        rw [← coverScale_pow_alpha hx0] at h
        exact h
      have hcnt : 1 ≤ coverCount x K N := by
        unfold coverCount
        apply Finset.card_pos.mpr
        exact ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hkN⟩⟩
      have hcnt' : (1:ℝ) ≤ coverCount x K N := by exact_mod_cast hcnt
      calc (N : ℝ)⁻¹ = 1 * (N : ℝ)⁻¹ := (one_mul _).symm
        _ ≤ (coverCount x K N : ℝ) * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcnt' (by positivity)
    · rw [if_neg hP, mul_zero]
  -- Assemble.
  have hfactor : 0 ≤ C₁ * (Real.log N₀) ^ (-c₁) :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hBbound : B ≤ (2 * C₁ * (Real.log N₀) ^ (-c₁)) * H := by
    calc B ≤ C₁ * (Real.log N₀) ^ (-c₁)
          * ∑ N ∈ oddUpTo x, (coverCount x K N : ℝ) * (N : ℝ)⁻¹ :=
          le_trans hBle hsumB
      _ ≤ C₁ * (Real.log N₀) ^ (-c₁) * (2 * H) :=
          mul_le_mul_of_nonneg_left hHle hfactor
      _ = (2 * C₁ * (Real.log N₀) ^ (-c₁)) * H := by ring
  rw [hprob, div_le_iff₀ hHpos]
  calc B ≤ (2 * C₁ * (Real.log N₀) ^ (-c₁)) * H := hBbound
    _ = 2 * C₁ * (Real.log N₀) ^ (-c₁) * H := by ring


/-! ### Theorem 3.1, Chunk 5: Col transfer (scratch_31d.lean, transplanted 2026-12-08) -/

/-- The odd part of `N`: `N` with all factors of `2` removed. -/
def oddPart (N : ℕ) : ℕ := N / 2 ^ (Nat.factorization N 2)

/-- `N = 2 ^ ν₂(N) * oddPart N`. -/
lemma two_pow_mul_oddPart (N : ℕ) :
    2 ^ (Nat.factorization N 2) * oddPart N = N :=
  Nat.ordProj_mul_ordCompl_eq_self N 2

/-- The odd part of a positive integer is odd. -/
lemma odd_oddPart {N : ℕ} (hN : N ≠ 0) : Odd (oddPart N) := by
  have h : ¬ (2 : ℕ) ∣ oddPart N :=
    Nat.not_dvd_ordCompl Nat.prime_two hN
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one (oddPart N) with h1 | h1
  · exact absurd (Nat.dvd_of_mod_eq_zero h1) h
  · exact h1

/-- Halving: `Col^[a] (2^a * M) = M`. -/
lemma Col_iterate_two_pow_mul (a M : ℕ) : Col^[a] (2 ^ a * M) = M := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    have hev : ¬ Odd (2 ^ (a + 1) * M) := by
      rw [pow_succ]
      exact Nat.not_odd_iff_even.mpr ⟨2 ^ a * M, by ring⟩
    have hCol : Col (2 ^ (a + 1) * M) = 2 ^ a * M := by
      unfold Col
      rw [if_neg hev, show 2 ^ (a + 1) * M = (2 ^ a * M) * 2 by ring,
        Nat.mul_div_cancel _ (by norm_num)]
    rw [hCol, ih]

/-- One Syracuse step is finitely many Collatz steps (odd `M`). -/
lemma exists_Col_iterate_eq_Syr {M : ℕ} (hM : Odd M) :
    ∃ m, Col^[m] M = Syr M := by
  refine ⟨syrVal M + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hCol : Col M = 2 ^ syrVal M * Syr M := by
    unfold Col
    rw [if_pos hM]
    exact (syr_mul M).symm
  rw [hCol, Col_iterate_two_pow_mul]

/-- Every Syracuse orbit point is a Collatz orbit point (odd `M`). -/
lemma exists_Col_iterate_eq_Syr_iterate {M : ℕ} (hM : Odd M) (n : ℕ) :
    ∃ m, Col^[m] M = Syr^[n] M := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := exists_Col_iterate_eq_Syr (syr_iterate_odd hM n)
    refine ⟨k + m, ?_⟩
    rw [Function.iterate_add_apply, hm, Function.iterate_succ_apply']
    exact hk

/-- Col bridge (design §2.4): `colMin N ≤ syrMin (oddPart N)`. -/
lemma colMin_le_syrMin_oddPart {N : ℕ} (hN : 1 ≤ N) :
    colMin N ≤ syrMin (oddPart N) := by
  set M := oddPart N with hMdef
  have hModd : Odd M := odd_oddPart (by omega)
  obtain ⟨n, hn⟩ := Nat.sInf_mem (s := Set.range fun n => Syr^[n] M)
    ⟨M, 0, by simp⟩
  obtain ⟨m, hm⟩ := exists_Col_iterate_eq_Syr_iterate hModd n
  set a := Nat.factorization N 2 with ha
  have hN' : N = 2 ^ a * M := (two_pow_mul_oddPart N).symm
  calc colMin N ≤ Col^[m + a] N :=
        colMin_le_iterate N _
    _ = Col^[m] M := by
        rw [Function.iterate_add_apply, hN', Col_iterate_two_pow_mul]
    _ = Syr^[n] M := hm
    _ = syrMin M := hn

/-- `1 ≤ oddPart N ≤ N` for positive `N`. -/
lemma oddPart_pos_le {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ oddPart N ∧ oddPart N ≤ N := by
  have hodd : Odd (oddPart N) := odd_oddPart (by omega)
  obtain ⟨k, hk⟩ := hodd
  have h := two_pow_mul_oddPart N
  constructor
  · omega
  · nlinarith [Nat.one_le_two_pow (n := Nat.factorization N 2)]

/-- Fiber bound: over the fiber `oddPart N = M` (`M ≥ 1`, `N ≤ X`),
`∑ 1/N ≤ 2/M` (geometric series in `ν₂(N)`). -/
lemma fiber_sum_le {X M : ℕ} (hM : 1 ≤ M) :
    ∑ N ∈ (Finset.Icc 1 X).filter (fun N => oddPart N = M), (N : ℝ)⁻¹
      ≤ 2 * (M : ℝ)⁻¹ := by
  have hgeom : ∑ a ∈ Finset.range (X + 1), (M : ℝ)⁻¹ * (1 / 2 : ℝ) ^ a
      ≤ 2 * (M : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h1 : ((1 / 2 : ℝ) ^ (X + 1) - 1) / (1 / 2 - 1) ≤ 2 := by
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ (X + 1) := by positivity
      rw [div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
      linarith
    have hM' : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    calc (M : ℝ)⁻¹ * (((1 / 2 : ℝ) ^ (X + 1) - 1) / (1 / 2 - 1))
        ≤ (M : ℝ)⁻¹ * 2 := by
          exact mul_le_mul_of_nonneg_left h1 hM'
      _ = 2 * (M : ℝ)⁻¹ := by ring
  refine le_trans ?_ hgeom
  apply Finset.sum_le_sum_of_injOn (fun N => Nat.factorization N 2)
  · intro N₁ hN₁ N₂ hN₂ hfact
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hN₁ hN₂
    have e1 : N₁ = 2 ^ (Nat.factorization N₁ 2) * M := by
      rw [← hN₁.2]; exact (two_pow_mul_oddPart N₁).symm
    have e2 : N₂ = 2 ^ (Nat.factorization N₂ 2) * M := by
      rw [← hN₂.2]; exact (two_pow_mul_oddPart N₂).symm
    simp only [] at hfact
    rw [e1, e2, hfact]
  · intro a ha
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨N, ⟨⟨hN1, hNX⟩, -⟩, rfl⟩ := ha
    simp only [Finset.mem_range]
    have h2a : 2 ^ (Nat.factorization N 2) ≤ N := by
      conv_rhs => rw [← two_pow_mul_oddPart N]
      exact Nat.le_mul_of_pos_right _ (oddPart_pos_le hN1).1
    have := Nat.lt_two_pow_self (n := Nat.factorization N 2)
    omega
  · intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN
    have e : N = 2 ^ (Nat.factorization N 2) * M := by
      rw [← hN.2]; exact (two_pow_mul_oddPart N).symm
    have heq : (N : ℝ)⁻¹
        = (M : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (Nat.factorization N 2) := by
      nth_rewrite 1 [e]
      push_cast
      rw [mul_inv, ← inv_pow]
      norm_num
      ring
    rw [heq]
  · intro a _ _
    positivity

/-- Harmonic odd-part transfer (design §2.4): for any predicate `P`,
`∑_{N ≤ X, P(oddPart N)} 1/N ≤ 2 ∑_{odd M ≤ X, P M} 1/M`. -/
lemma harmonic_oddPart_transfer {X : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ∑ N ∈ (Finset.Icc 1 X).filter (fun N => P (oddPart N)), (N : ℝ)⁻¹
      ≤ 2 * ∑ M ∈ (Finset.Icc 1 X).filter (fun M => Odd M ∧ P M),
          (M : ℝ)⁻¹ := by
  have hmaps : ∀ N ∈ (Finset.Icc 1 X).filter (fun N => P (oddPart N)),
      oddPart N ∈ (Finset.Icc 1 X).filter (fun M => Odd M ∧ P M) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
    exact ⟨⟨(oddPart_pos_le hN.1.1).1,
      le_trans (oddPart_pos_le hN.1.1).2 hN.1.2⟩,
      odd_oddPart (by omega), hN.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun N => (N : ℝ)⁻¹),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro M hM
  simp only [Finset.mem_filter, Finset.mem_Icc] at hM
  refine le_trans ?_ (fiber_sum_le (X := X) hM.1.1)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
    exact ⟨hN.1.1, hN.2⟩
  · intro N _ _
    positivity


/-- Theorem 3.1 (Collatz form): the log-uniform probability that
`Col_min(N) > N₀`, for `N` in `[1, x]`, is `O(log^{-c} N₀)`,
uniformly in `N₀ ≥ 2` and `x ≥ 2`. Bad-event form. -/
theorem thm_3_1_col : ∃ C c : ℝ, 0 < c ∧ ∀ (N₀ x : ℝ), 2 ≤ N₀ → 2 ≤ x →
    logProbPosUpTo x (fun N => N₀ < colMin N) ≤ C * (Real.log N₀) ^ (-c) := by
  obtain ⟨C, c, hc, hbound⟩ := thm_3_1_syr
  refine ⟨2 * C, c, hc, fun N₀ x hN₀ hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  have hX : 2 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  set P : ℕ → Prop := fun M => N₀ < (syrMin M : ℝ) with hPdef
  set Hpos : ℝ := ∑ M ∈ posUpTo x, (M : ℝ)⁻¹ with hHposdef
  set Hodd : ℝ := ∑ M ∈ oddUpTo x, (M : ℝ)⁻¹ with hHodddef
  set Bpos : ℝ := ∑ N ∈ posUpTo x,
    if N₀ < (colMin N : ℝ) then (N : ℝ)⁻¹ else 0 with hBposdef
  set Bodd : ℝ := ∑ M ∈ oddUpTo x,
    if P M then (M : ℝ)⁻¹ else 0 with hBodddef
  have h1pos : 1 ∈ posUpTo x := by
    simp only [posUpTo, Finset.mem_Icc]
    omega
  have h1odd : 1 ∈ oddUpTo x := by
    simp only [oddUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, odd_one⟩
  have hHpos : 0 < Hpos := by
    have h := Finset.single_le_sum (f := fun M : ℕ => (M : ℝ)⁻¹)
      (fun M _ => by positivity) h1pos
    simp at h
    linarith
  have hHodd : 0 < Hodd := by
    have h := Finset.single_le_sum (f := fun M : ℕ => (M : ℝ)⁻¹)
      (fun M _ => by positivity) h1odd
    simp at h
    linarith
  have hHle : Hodd ≤ Hpos := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro M hM
      simp only [oddUpTo, posUpTo, Finset.mem_filter] at hM ⊢
      exact hM.1
    · intro M _ _
      positivity
  have hBodd_nonneg : 0 ≤ Bodd := by
    apply Finset.sum_nonneg
    intro M _
    split_ifs <;> positivity
  -- Numerator bound: `Bpos ≤ 2 * Bodd` via the odd-part transfer.
  have hB : Bpos ≤ 2 * Bodd := by
    have step1 : Bpos ≤ ∑ N ∈ (Finset.Icc 1 X).filter
        (fun N => P (oddPart N)), (N : ℝ)⁻¹ := by
      rw [hBposdef, posUpTo, ← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro N hN
        simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
        refine ⟨hN.1, ?_⟩
        have hle : (colMin N : ℝ) ≤ (syrMin (oddPart N) : ℝ) := by
          exact_mod_cast colMin_le_syrMin_oddPart hN.1.1
        exact lt_of_lt_of_le hN.2 hle
      · intro N _ _
        positivity
    have step2 := harmonic_oddPart_transfer (X := X) P
    have step3 : (∑ M ∈ (Finset.Icc 1 X).filter
        (fun M => Odd M ∧ P M), (M : ℝ)⁻¹) = Bodd := by
      rw [hBodddef, oddUpTo, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro M _
      by_cases hOdd : Odd M <;> by_cases hP : P M <;> simp [hOdd, hP]
    linarith [step1, step2, step3.le]
  have hprob_pos : logProbPosUpTo x (fun N => N₀ < colMin N)
      = Bpos / Hpos := logProb_event_eq_div _ _
  have hprob_odd : logProbOddUpTo x (fun N => N₀ < syrMin N)
      = Bodd / Hodd := logProb_event_eq_div _ _
  calc logProbPosUpTo x (fun N => N₀ < colMin N)
      = Bpos / Hpos := hprob_pos
    _ ≤ (2 * Bodd) / Hpos :=
        by gcongr
    _ ≤ (2 * Bodd) / Hodd :=
        div_le_div_of_nonneg_left (by linarith) hHodd hHle
    _ = 2 * logProbOddUpTo x (fun N => N₀ < syrMin N) := by
        rw [hprob_odd]; ring
    _ ≤ 2 * (C * (Real.log N₀) ^ (-c)) := by
        have h := hbound N₀ x hN₀ hx
        linarith
    _ = (2 * C) * (Real.log N₀) ^ (-c) := by ring



/-! ### Theorems 1.6 and 1.3: assembly (scratch_31e.lean, transplanted 2026-12-08) -/

/-- Harmonic mass of `posUpTo x` tends to infinity. -/
lemma tendsto_harmonic_posUpTo :
    Filter.Tendsto (fun x : ℝ => ∑ N ∈ posUpTo x, (N : ℝ)⁻¹)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono' Filter.atTop _
    (Real.tendsto_log_atTop.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2)
        Filter.tendsto_id))
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hB : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1:ℝ) ≤ x))
  have h := harmonic_Icc_ge (A := 1) le_rfl hB
  rw [Nat.cast_one, div_one] at h
  have hfloor : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have h1 : x - 1 < (⌊x⌋₊ : ℝ) := by
      have h2 := Nat.lt_floor_add_one x
      linarith
    linarith
  simp only [Function.comp_apply, id_eq]
  refine le_trans (Real.log_le_log (by linarith : (0:ℝ) < x / 2) hfloor) (le_trans h ?_)
  apply Finset.sum_le_sum
  intro k _
  rw [one_div]

/-- Harmonic mass of `oddUpTo x` tends to infinity. -/
lemma tendsto_harmonic_oddUpTo :
    Filter.Tendsto (fun x : ℝ => ∑ N ∈ oddUpTo x, (N : ℝ)⁻¹)
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_mono' Filter.atTop _
    ((Real.tendsto_log_atTop.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 8)
        Filter.tendsto_id)).atTop_mul_const (by norm_num : (0:ℝ) < 1 / 2))
  filter_upwards [Filter.eventually_ge_atTop (8 : ℝ)] with x hx
  set B := ⌊x⌋₊ with hBdef
  set M := B / 2 with hMdef
  have hB4 : 4 ≤ B := Nat.le_floor (by exact_mod_cast (by linarith : (4:ℝ) ≤ x))
  have hM1 : 1 ≤ M := by omega
  have hsum : ∑ k ∈ Finset.Icc 1 M, (1 / 2 : ℝ) * (k : ℝ)⁻¹
      ≤ ∑ N ∈ oddUpTo x, (N : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_injOn (fun k : ℕ => 2 * k - 1)
    · intro a ha b hb hab
      obtain ⟨ha1, -⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb1, -⟩ := Finset.mem_Icc.mp hb
      dsimp only at hab
      omega
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      unfold oddUpTo
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ⟨k - 1, by omega⟩⟩
      have : 2 * k - 1 ≤ B := by omega
      exact this
    · intro k hk
      obtain ⟨hk1', -⟩ := Finset.mem_Icc.mp hk
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk1'
      have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
        push_cast
        ring
      rw [hcast, show (1 / 2 : ℝ) * (k : ℝ)⁻¹ = (2 * (k : ℝ))⁻¹ by
        rw [mul_inv]; norm_num]
      exact inv_anti₀ (by linarith : (0:ℝ) < 2 * k - 1) (by linarith)
    · intro a _ _
      positivity
  have hlogM : Real.log (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / k := by
    have h := harmonic_Icc_ge (A := 1) le_rfl hM1
    rwa [Nat.cast_one, div_one] at h
  have hMx : x / 8 ≤ (M : ℝ) := by
    have hfloor : x / 2 ≤ (B : ℝ) := by
      have h2 := Nat.lt_floor_add_one x
      have h1 : x - 1 < (B : ℝ) := by linarith
      linarith
    have hMB : (B : ℝ) / 4 ≤ (M : ℝ) := by
      have h3 : B ≤ 4 * M := by omega
      have h4 : (B : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h3
      linarith
    linarith
  simp only [Function.comp_apply, id_eq]
  calc Real.log (x / 8) * (1 / 2 : ℝ)
      ≤ (1 / 2 : ℝ) * Real.log (M : ℝ) := by
        rw [mul_comm]
        exact
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith) hMx) (by norm_num)
    _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 / 2 : ℝ) * (k : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left hlogM (by norm_num) |>.trans_eq ?_
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [one_div]
    _ ≤ ∑ N ∈ oddUpTo x, (N : ℝ)⁻¹ := hsum

/-- `C * (log t) ^ (-c) → 0` for `c > 0`. -/
lemma tendsto_const_mul_log_rpow_neg {C c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ => C * (Real.log t) ^ (-c))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => ((Real.log t) ^ c)⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hc).comp Real.tendsto_log_atTop)
  have h2 : Filter.Tendsto (fun t : ℝ => (Real.log t) ^ (-c))
      Filter.atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.rpow_neg (Real.log_nonneg ht)]
  simpa using h2.const_mul C

/-- Generic ε-split assembly: a uniform bad-event bound
`P(g > N₀) ≤ C (log N₀)^{-c}` plus harmonic mass `→ ∞` gives
`g N < f N` for log-almost all `N`, for any `f → ∞`. -/
lemma almostAll_generic {R : ℝ → Finset ℕ} {g : ℕ → ℕ} {C c : ℝ}
    (hc : 0 < c)
    (hRsub : ∀ x : ℝ, R x ⊆ Finset.Icc 1 ⌊x⌋₊)
    (hR0 : ∀ x : ℝ, 0 ∉ R x)
    (hH : Filter.Tendsto (fun x : ℝ => ∑ N ∈ R x, (N : ℝ)⁻¹)
      Filter.atTop Filter.atTop)
    (hbound : ∀ (N₀ x : ℝ), 2 ≤ N₀ → 2 ≤ x →
      (∑ N ∈ R x, if N₀ < (g N : ℝ) then logProb (R x) N else 0)
        ≤ C * (Real.log N₀) ^ (-c))
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun x : ℝ => ∑ N ∈ R x,
        if (g N : ℝ) < f N then logProb (R x) N else 0)
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_mul_log_rpow_neg (C := C) hc) (ε / 2) (half_pos hε)
  set N₀ := max T 2 with hN₀def
  have hN₀ : 2 ≤ N₀ := le_max_right _ _
  have hdecay : C * (Real.log N₀) ^ (-c) < ε / 2 := by
    have hdist := hT N₀ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_abs_lt hdist
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hf.eventually_gt_atTop N₀)
  set A : ℝ := ∑ N ∈ Finset.Icc 1 X, (N : ℝ)⁻¹ with hAdef
  have hAnn : 0 ≤ A := Finset.sum_nonneg (fun N _ => by positivity)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp
    (hH.eventually_gt_atTop (2 * A / ε + 1))
  refine ⟨max Y 2, fun x hx => ?_⟩
  have hxY : Y ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hHx : 2 * A / ε + 1 < ∑ N ∈ R x, (N : ℝ)⁻¹ := hY x hxY
  have hHpos : 0 < ∑ N ∈ R x, (N : ℝ)⁻¹ := by
    have : (0:ℝ) ≤ 2 * A / ε := by positivity
    linarith
  have hRne : (R x).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hHpos
  have hprob_le : (∑ N ∈ R x,
      if (g N : ℝ) < f N then logProb (R x) N else 0) ≤ 1 :=
    logProb_event_le_one hRne (hR0 x) _
  have hbad_le : (∑ N ∈ R x,
        if ¬ (g N : ℝ) < f N then logProb (R x) N else 0)
      ≤ (∑ N ∈ R x, if N < X then logProb (R x) N else 0)
        + C * (Real.log N₀) ^ (-c) := by
    calc (∑ N ∈ R x, if ¬ (g N : ℝ) < f N then logProb (R x) N else 0)
        ≤ (∑ N ∈ R x, if N < X then logProb (R x) N else 0)
          + ∑ N ∈ R x, if N₀ < (g N : ℝ) then logProb (R x) N else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro N _
          by_cases hbad : ¬ (g N : ℝ) < f N
          · rw [if_pos hbad]
            by_cases hsmall : N < X
            · rw [if_pos hsmall]
              have hnn := logProb_nonneg (R x) N
              split_ifs <;> linarith
            · rw [if_neg hsmall, zero_add]
              have hNX : X ≤ N := Nat.le_of_not_lt hsmall
              have hbig : N₀ < (g N : ℝ) :=
                lt_of_lt_of_le (hX N hNX) (le_of_not_gt hbad)
              rw [if_pos hbig]
          · rw [if_neg hbad]
            have h1 : 0 ≤ (if N < X then logProb (R x) N else 0) := by
              split_ifs
              · exact logProb_nonneg _ _
              · exact le_rfl
            have h2 : 0 ≤ (if N₀ < (g N : ℝ) then logProb (R x) N else 0) := by
              split_ifs
              · exact logProb_nonneg _ _
              · exact le_rfl
            linarith
      _ ≤ (∑ N ∈ R x, if N < X then logProb (R x) N else 0)
            + C * (Real.log N₀) ^ (-c) := by
          have hb := hbound N₀ x hN₀ hx2
          linarith
  have hsmall_lt : (∑ N ∈ R x, if N < X then logProb (R x) N else 0)
      < ε / 2 := by
    have heq : (∑ N ∈ R x, if N < X then logProb (R x) N else 0)
        = (∑ N ∈ R x, if N < X then (N : ℝ)⁻¹ else 0)
          / (∑ N ∈ R x, (N : ℝ)⁻¹) :=
      by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro N hN
        by_cases h : N < X
        · rw [if_pos h, if_pos h]
          unfold logProb
          rw [if_pos hN]
        · rw [if_neg h, if_neg h, zero_div]
    rw [heq]
    have hnum : (∑ N ∈ R x, if N < X then (N : ℝ)⁻¹ else 0) ≤ A := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro N hN
        simp only [Finset.mem_filter] at hN
        have hN1 : 1 ≤ N := (Finset.mem_Icc.mp (hRsub x hN.1)).1
        exact Finset.mem_Icc.mpr ⟨hN1, Nat.le_of_lt hN.2⟩
      · intro N _ _
        positivity
    have hAH : A / (∑ N ∈ R x, (N : ℝ)⁻¹) < ε / 2 := by
      rw [div_lt_iff₀ hHpos]
      have hε' : (0:ℝ) < ε / 2 := half_pos hε
      have h1 : ε / 2 * (2 * A / ε + 1) = A + ε / 2 := by field_simp
      have h2 : ε / 2 * (2 * A / ε + 1)
          < ε / 2 * (∑ N ∈ R x, (N : ℝ)⁻¹) :=
        mul_lt_mul_of_pos_left hHx hε'
      linarith
    refine lt_of_le_of_lt ?_ hAH
    exact div_le_div_of_nonneg_right hnum hHpos.le
  have hsum_eq : (∑ N ∈ R x,
        if (g N : ℝ) < f N then logProb (R x) N else 0)
      + (∑ N ∈ R x,
        if ¬ (g N : ℝ) < f N then logProb (R x) N else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hcongr : (∑ N ∈ R x,
          ((if (g N : ℝ) < f N then logProb (R x) N else 0)
            + (if ¬ (g N : ℝ) < f N then logProb (R x) N else 0)))
        = ∑ N ∈ R x, logProb (R x) N := by
      apply Finset.sum_congr rfl
      intro N _
      by_cases h : (g N : ℝ) < f N <;> simp [h]
    rw [hcongr]
    exact logProb_sum_eq_one hRne (hR0 x)
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hprob_le])]
  linarith [hbad_le, hsmall_lt, hdecay, hsum_eq]

/-- Theorem 1.6: for `f → ∞`, `Syr_min(N) < f(N)` for almost all
odd `N` (logarithmic density). -/
theorem thm_1_6 (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    AlmostAllOdd (fun N => (syrMin N : ℝ) < f N) := by
  obtain ⟨C, c, hc, hbound⟩ := thm_3_1_syr
  unfold AlmostAllOdd logProbOddUpTo
  refine almostAll_generic (C := C) (c := c) hc (R := oddUpTo) (g := syrMin) ?_ ?_
    tendsto_harmonic_oddUpTo ?_ f hf
  · intro x
    exact Finset.filter_subset _ _
  · intro x
    simp [oddUpTo]
  · intro N₀ x hN₀ hx
    exact hbound N₀ x hN₀ hx

/-- Theorem 1.3 (headline): for `f → ∞`, `Col_min(N) < f(N)` for
almost all `N` (logarithmic density) — almost all orbits of the
Collatz map attain almost bounded values. -/
theorem thm_1_3 (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    AlmostAllPos (fun N => (colMin N : ℝ) < f N) := by
  obtain ⟨C, c, hc, hbound⟩ := thm_3_1_col
  unfold AlmostAllPos logProbPosUpTo
  refine almostAll_generic (C := C) (c := c) hc (R := posUpTo) (g := colMin) ?_ ?_
    tendsto_harmonic_posUpTo ?_ f hf
  · intro x
    exact Finset.Subset.refl _
  · intro x
    simp [posUpTo]
  · intro N₀ x hN₀ hx
    exact hbound N₀ x hN₀ hx


end Collatz.TaoMain

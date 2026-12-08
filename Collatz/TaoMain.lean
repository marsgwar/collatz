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

/-- Theorem 3.1 (Syracuse form): the log-uniform probability that
`Syr_min(N) > N₀`, for `N` odd in `[1, x]`, is `O(log^{-c} N₀)`,
uniformly in `N₀ ≥ 2` and `x ≥ 2`. Bad-event form. -/
theorem thm_3_1_syr : ∃ C c : ℝ, 0 < c ∧ ∀ (N₀ x : ℝ), 2 ≤ N₀ → 2 ≤ x →
    logProbOddUpTo x (fun N => N₀ < syrMin N) ≤ C * (Real.log N₀) ^ (-c) := by
  sorry

/-- Theorem 3.1 (Collatz form): the log-uniform probability that
`Col_min(N) > N₀`, for `N` in `[1, x]`, is `O(log^{-c} N₀)`,
uniformly in `N₀ ≥ 2` and `x ≥ 2`. Bad-event form. -/
theorem thm_3_1_col : ∃ C c : ℝ, 0 < c ∧ ∀ (N₀ x : ℝ), 2 ≤ N₀ → 2 ≤ x →
    logProbPosUpTo x (fun N => N₀ < colMin N) ≤ C * (Real.log N₀) ^ (-c) := by
  sorry

/-- Theorem 1.6: for `f → ∞`, `Syr_min(N) < f(N)` for almost all
odd `N` (logarithmic density). -/
theorem thm_1_6 (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    AlmostAllOdd (fun N => (syrMin N : ℝ) < f N) := by
  sorry

/-- Theorem 1.3 (headline): for `f → ∞`, `Col_min(N) < f(N)` for
almost all `N` (logarithmic density) — almost all orbits of the
Collatz map attain almost bounded values. -/
theorem thm_1_3 (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    AlmostAllPos (fun N => (colMin N : ℝ) < f N) := by
  sorry

end Collatz.TaoMain

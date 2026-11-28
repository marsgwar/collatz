import Collatz.TerrasDistribution

/-!
# Tao 2019, slice 1: distribution of the Syracuse valuation

All theorems stated, proofs pending (`sorry`). Check with
`lake env lean Collatz/TaoSyracuse.lean` — 0 errors, only `sorry` warnings.

## What this is

The first slice of Tao's "Almost all orbits of the Collatz map attain almost
bounded values" (arXiv:1909.03562): the Syracuse valuation vector of a typical
odd `N` behaves like independent geometric random variables. This is the
natural sequel to Terras — same flavor (counting + binomial tails), one level
up — and the input everything downstream needs.

## Paper references (arXiv v7)

- (1.1), (1.3), (1.5), (1.7): the Syracuse map `Syr`, the affine maps
  `Aff_a`, the offset map `F_n`, and the iterate formula
  `Syr^n(N) = 3^n * 2^(-|a|) * N + F_n(a)`.
- (1.8): the `n`-Syracuse valuation `a^(n)(N)`.
- Lemma 2.1: `a^(n)(N)` is the unique tuple with `Aff_a(N)` odd.
- Proposition 1.9 (§4): `a^(n)(N)` is exponentially close in total variation
  to `Geom(2)^n`, when `N` is near-uniform mod `2^n'` with `n' ≥ (2+c₀)n`.
- Lemma 4.1: tail bound on `|a^(n)(N)|`.

## Design choices

- Tuples are `List ℕ` (length `n`, entries `≥ 1`); the offset map `F_n` is
  the explicit sum (1.5), via `List.drop` and `List.sum`.
- Everything is stated in counting form over odd residues `N < 2^n'`,
  in the repo's style, instead of via `PMF` / measure theory. Under exact
  uniformity the per-tuple count is *exact* (`count_syrValList`); the
  total-variation conclusion is then the exact counts plus the two tails.
- Decay rates are stated with existentially quantified absolute constants
  (`∃ C c, 0 < c ∧ ...`), the Lean rendering of Tao's `≪`. The hypothesis
  is `3 * n ≤ n'` (ratio `≥ 3`, so the constants are absolute); the paper's
  `(2+c₀)n` with `c₀ → 0` would not give absolute constants.
- The `if` guards in the `∑'` statements must include positivity
  (`∀ x ∈ a, 1 ≤ x`): without it, lists with zero entries contribute
  `2^n - 1` to the sum and the statements are false.

## Proof plan

- `syr_odd`, `syrVal_pos`: `3N+1 = 2^a * Syr N` with `a = ν₂(3N+1)` maximal.
- `syr_iterate_formula`: induction on `n`, one step at a time.
- `syrValList_eq_iff`: induction on `n`, peeling off the last entry
  (paper's proof of Lemma 2.1).
- `count_syrValList`: `a^(n)(N) = a` iff `N` lies in a single odd residue
  class mod `2^(|a|+1)` (via `syrValList_eq_iff` and (1.3)); count its lifts
  to mod `2^n'`.
- `syrValList_tail`: per the paper, each `k` contributes at most
  `C(n'-1, k)` values of `N` (one per tuple with `a_[1,k] < n'`), then the
  binomial tail bound (already in `Collatz.Terras`) with `n' ≥ 3n`.
- `geom_tail`: same binomial tail bound, counting compositions.
- `prop_1_9`: split the `∑'` into `|a| < n'` (exactly zero by
  `count_syrValList`), the empirical tail (`syrValList_tail`), and the
  geometric tail (`geom_tail`).

## Not in this slice

- §5 (first passage, Proposition 1.11), §6 (fine-scale mixing,
  Proposition 1.14, needs finite Fourier + Plancherel), §7 (Fourier decay,
  Proposition 1.17 — the hard core). See `Tao-dependency-map.md` in the
  goal workspace for the full map.
-/

namespace Collatz.TaoSyracuse

open scoped BigOperators

/-- The Syracuse map: the largest odd divisor of `3N+1`, i.e. `(3N+1)` with
all factors of `2` removed. Defined for all `N`; the theorems use it on
odd `N`. -/
def Syr (N : ℕ) : ℕ :=
  (3 * N + 1) / 2 ^ (Nat.factorization (3 * N + 1) 2)

/-- The single-step 2-adic valuation `ν₂(3N+1)`. -/
def syrVal (N : ℕ) : ℕ :=
  Nat.factorization (3 * N + 1) 2

/-- The `n`-Syracuse valuation (1.8): the tuple
`(ν₂(3N+1), ν₂(3·Syr N+1), …, ν₂(3·Syr^(n-1) N+1))`. -/
def syrValList (N : ℕ) : ℕ → List ℕ
  | 0 => []
  | (n + 1) => syrVal N :: syrValList (Syr N) n

/-- The `n`-Syracuse offset map (1.5):
`F_n(a) = ∑_{m=1}^n 3^(n-m) * 2^(-a_[m,n])`. -/
def syrOffset (a : List ℕ) : ℚ :=
  ∑ i ∈ Finset.range a.length, (3 : ℚ) ^ (a.length - 1 - i) / (2 : ℚ) ^ (a.drop i).sum

/-- Number of odd residues `N < 2^n'` whose `n`-Syracuse valuation is `a`. -/
def countValList (n n' : ℕ) (a : List ℕ) : ℕ :=
  (Finset.filter (fun N => Odd N ∧ syrValList N n = a) (Finset.range (2 ^ n'))).card

theorem syr_odd {N : ℕ} (hN : Odd N) : Odd (Syr N) := by
  sorry

theorem syrVal_pos {N : ℕ} (hN : Odd N) : 1 ≤ syrVal N := by
  sorry

theorem syrValList_length (N : ℕ) (n : ℕ) : (syrValList N n).length = n := by
  sorry

theorem syrValList_pos {N : ℕ} (hN : Odd N) (n : ℕ) :
    ∀ x ∈ syrValList N n, 1 ≤ x := by
  sorry

/-- The iterate formula (1.7): `Syr^n(N) = 3^n * 2^(-|a|) * N + F_n(a)`
where `a` is the `n`-Syracuse valuation of `N`. -/
theorem syr_iterate_formula {N : ℕ} (hN : Odd N) (n : ℕ) :
    (Syr^[n] N : ℚ) = (3 : ℚ) ^ n * (N : ℚ) / (2 : ℚ) ^ (syrValList N n).sum
      + syrOffset (syrValList N n) := by
  sorry

/-- Lemma 2.1: `a^(n)(N)` is the unique tuple `a` of length `n` for which
`Aff_a(N)` is an odd integer. -/
theorem syrValList_eq_iff {N : ℕ} (hN : Odd N) (n : ℕ) (a : List ℕ) :
    syrValList N n = a ↔ a.length = n ∧
      ∃ m : ℕ, Odd m ∧
        (3 : ℚ) ^ n * (N : ℚ) / (2 : ℚ) ^ a.sum + syrOffset a = (m : ℚ) := by
  sorry

/-- Exact count (§4): each positive tuple `a` of length `n` with `|a| < n'`
occurs as the valuation of exactly `2^(n'-1-|a|)` odd residues mod `2^n'`. -/
theorem count_syrValList {n n' : ℕ} (hn' : 1 ≤ n') (a : List ℕ) (ha : a.length = n)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hsum : a.sum < n') :
    countValList n n' a = 2 ^ (n' - 1 - a.sum) := by
  sorry

/-- Lemma 4.1 (tail bound): only an exponentially small fraction of odd
residues have `|a^(n)(N)| ≥ n'`. -/
theorem syrValList_tail : ∃ C c : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ((Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
      (Finset.range (2 ^ n'))).card : ℝ)
      ≤ C * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-c * n) := by
  sorry

/-- Geometric tail: the `Geom(2)^n` mass on tuples with `|a| ≥ n'` is
exponentially small in `n`. -/
theorem geom_tail : ∃ C c : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ∑' a : List ℕ,
      (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then (1 / 2 : ℝ) ^ a.sum else 0)
      ≤ C * (2 : ℝ) ^ (-c * n) := by
  sorry

/-- Proposition 1.9 (§4): the `n`-Syracuse valuation is exponentially close
in total variation to `Geom(2)^n`, in the counting form over odd residues
mod `2^n'`. -/
theorem prop_1_9 : ∃ C c : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then
      |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum| else 0)
      ≤ C * (2 : ℝ) ^ (-c * n) := by
  sorry

#print axioms prop_1_9

end Collatz.TaoSyracuse

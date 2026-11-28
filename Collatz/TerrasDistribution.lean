import Collatz.Terras

/-!
# Stopping-time distribution — WORK IN PROGRESS

Status: statements sketched, proofs in progress (`sorry`).
Check with `lake env lean Collatz/TerrasDistribution.lean` — it elaborates
with only `sorry` warnings, no errors.

## What this is

After Terras's density theorem (almost all `n` have finite stopping time),
the natural next step is the *distribution*: for each fixed `k`, what is the
exact density of the numbers whose `k`-th iterate drops?

The answer is a per-`k` refinement of the density theorem. The key point is
that past the threshold `8^k`, whether `T^[k] n < n` depends only on the
residue of `n` mod `2^k`:

  `T^[k] n < n  ↔  3 ^ (oddSteps k (n % 2^k)) < 2 ^ k`   (for `n ≥ 8^k`)

so the set `{n | T^[k] n < n}` is a union of residue classes mod `2^k` up to
finitely many exceptions, and its density is the contracting-residue count
over `2^k`. The limit of those densities is `1` — that part is already proved
(`contracting_parity_density_tendsto_one`).

## Relation to stopping time

`{n | T^[k] n < n} ⊆ {n | stoppingTime n ≤ k}`, so the exact density below
is also a *lower* bound for the density of `{n | stoppingTime n ≤ k}`. The
exact density of `{n | stoppingTime n ≤ k}` itself is the natural follow-up:
that set is a union over `j ≤ k` of the drop sets, which are not nested, so
it needs one more counting argument.

## Proof plan

- `contractingCount_eq_sum`: partition residues by `oddSteps` value and use
  `card_residues_with_oddSteps` (`Nat.choose k c` residues with `c` odd steps).
- `iterate_lt_four_pow`: factor out the `have` currently inside
  `affine_drop_of_quotient`.
- `drop_iff_of_large`: write `n = 2^k * q + r`; `n ≥ 8^k` gives `q ≥ 4^k`.
  Use `affine_nat : T^[k] (2^k * q + r) = 3^c * q + T^[k] r`.
  (⟸) is `affine_drop_of_quotient`. (⟹): if `3^c ≥ 2^k` then `3^c - 2^k ≥ 1`
  (odd minus even), so `T^[k] n - n = (3^c - 2^k) * q + (T^[k] r - r)
  ≥ q - 4^k ≥ 0`.
- `density_contracting_residues`: periodic-set counting — in each block of
  `2^k` consecutive integers, exactly `contractingCount k` lie in the set.
- `HasNaturalDensity.congr_eventually`: the two sets agree above `8^k`, so
  their counting functions differ by at most `8^k`, which vanishes in the
  liminf/limsup.
- `drop_density`: combine the two. `drop_density_tendsto_one` is then just
  `contracting_parity_density_tendsto_one` (already proved).
-/

namespace Collatz.Terras

open scoped BigOperators

/-- Number of contracting residues mod `2^k`: residues `r` with
`3 ^ (oddSteps k r) < 2 ^ k`. -/
def contractingCount (k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card

/-- Closed form: the contracting count is a partial sum of binomial
coefficients, over the `c` with `3 ^ c < 2 ^ k`. -/
theorem contractingCount_eq_sum (k : ℕ) :
    contractingCount k =
      ∑ c ∈ Finset.range (k + 1), if 3 ^ c < 2 ^ k then Nat.choose k c else 0 := by
  sorry

/-- The uniform remainder bound, factored out as a standalone lemma
(currently only a `have` inside `affine_drop_of_quotient`). -/
theorem iterate_lt_four_pow (k r : ℕ) (h_r : r < 2 ^ k) : T^[k] r < 4 ^ k := by
  sorry

/-- **Key lemma.** Past the threshold `8^k`, the `k`-th iterate drops below
its input iff the residue mod `2^k` is contracting. -/
theorem drop_iff_of_large (k n : ℕ) (hk : 1 ≤ k) (h_large : 8 ^ k ≤ n) :
    T^[k] n < n ↔ 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k := by
  sorry

/-- The union of contracting residue classes mod `2^k` has density
`contractingCount k / 2^k`. -/
theorem density_contracting_residues (k : ℕ) :
    HasNaturalDensity {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k}
      ((contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  sorry

/-- Two sets that agree past a threshold have the same natural density. -/
theorem HasNaturalDensity.congr_eventually {S S' : Set ℕ} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ S')] {d : ℝ} (N : ℕ) (h : ∀ n ≥ N, n ∈ S ↔ n ∈ S')
    (hS : HasNaturalDensity S d) : HasNaturalDensity S' d := by
  sorry

/-- **Distribution theorem.** The set of `n` whose `k`-th iterate drops has
exact natural density `contractingCount k / 2^k`. -/
theorem drop_density (k : ℕ) (hk : 1 ≤ k) :
    HasNaturalDensity {n : ℕ | T^[k] n < n}
      ((contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  sorry

/-- The per-`k` densities tend to `1`: this is `contracting_parity_density_tendsto_one`,
already proved. -/
theorem drop_density_tendsto_one :
    Filter.Tendsto (fun k : ℕ => (contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ))
      Filter.atTop (nhds 1) :=
  contracting_parity_density_tendsto_one

/-- Dropping at step `k` implies stopping time at most `k`. -/
theorem drop_implies_stoppingTime_le (k n : ℕ) (h : T^[k] n < n) :
    stoppingTime n ≤ k := by
  sorry

/-- Hence the drop density is a lower bound for the lower density of
`{n | stoppingTime n ≤ k}`. -/
theorem stoppingTime_le_lowerDensity (k : ℕ) (hk : 1 ≤ k) :
    (contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
      lowerDensity {n : ℕ | stoppingTime n ≤ k} := by
  sorry

end Collatz.Terras

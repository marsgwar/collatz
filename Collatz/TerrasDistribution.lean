import Collatz.Terras

/-!
# Stopping-time distribution

All theorems proved, no `sorry`. Check with
`lake env lean Collatz/TerrasDistribution.lean` — 0 errors, 0 warnings.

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
  have hfib : ∀ c ∈ Finset.range (k + 1),
      ((Finset.range (2 ^ k)).filter (fun r => oddSteps k r = c ∧ 3 ^ (oddSteps k r) < 2 ^ k)).card
        = if 3 ^ c < 2 ^ k then Nat.choose k c else 0 := by
    intro c _
    split_ifs with h
    · have heq : (Finset.range (2 ^ k)).filter
            (fun r => oddSteps k r = c ∧ 3 ^ (oddSteps k r) < 2 ^ k)
          = (Finset.range (2 ^ k)).filter (fun r => oddSteps k r = c) := by
        apply Finset.filter_congr
        intro r _
        constructor
        · intro h'
          exact h'.1
        · intro h'
          exact ⟨h', by rw [h']; exact h⟩
      rw [heq, card_residues_with_oddSteps]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨-, h1, h2⟩ := hr
      rw [h1] at h2
      exact h h2
  calc contractingCount k
      = ((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).card := rfl
    _ = ∑ c ∈ Finset.range (k + 1),
          (((Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k)).filter
            (fun r => oddSteps k r = c)).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
        have hle := oddSteps_le k x
        omega
    _ = ∑ c ∈ Finset.range (k + 1),
          ((Finset.range (2 ^ k)).filter
            (fun r => oddSteps k r = c ∧ 3 ^ (oddSteps k r) < 2 ^ k)).card := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro r _
        exact and_comm
    _ = ∑ c ∈ Finset.range (k + 1), if 3 ^ c < 2 ^ k then Nat.choose k c else 0 := by
        apply Finset.sum_congr rfl
        intro c hc
        exact hfib c hc

/-- The uniform remainder bound, factored out as a standalone lemma
(currently only a `have` inside `affine_drop_of_quotient`). -/
theorem iterate_lt_four_pow (k r : ℕ) (h_r : r < 2 ^ k) : T^[k] r < 4 ^ k := by
  calc T^[k] r ≤ 2 ^ k * r := iterate_le k r
    _ < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_left h_r (by positivity)
    _ = 4 ^ k := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        ring

/-- **Key lemma.** Past the threshold `8^k`, the `k`-th iterate drops below
its input iff the residue mod `2^k` is contracting. -/
theorem drop_iff_of_large (k n : ℕ) (hk : 1 ≤ k) (h_large : 8 ^ k ≤ n) :
    T^[k] n < n ↔ 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k := by
  have h2k : 0 < 2 ^ k := by positivity
  have h8 : (8 : ℕ) ^ k = 2 ^ k * 4 ^ k := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, mul_pow]
  have hq : 4 ^ k ≤ n / 2 ^ k := by
    have h1 : 2 ^ k * 4 ^ k ≤ n := by rw [← h8]; exact h_large
    exact (Nat.le_div_iff_mul_le h2k).mpr (by rw [mul_comm]; exact h1)
  have hn : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
  have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ h2k
  have h24 : 2 ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  constructor
  · intro hdrop
    by_contra hcon
    -- `hcon : ¬ 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k`, i.e. `2 ^ k ≤ 3 ^ c`;
    -- since `3 ^ c` is odd and `2 ^ k` is even, the inequality is strict.
    have hcon' : 2 ^ k ≤ 3 ^ (oddSteps k (n % 2 ^ k)) := le_of_not_gt hcon
    have hne : 3 ^ (oddSteps k (n % 2 ^ k)) ≠ 2 ^ k := by
      intro heq
      have h1 : (3 ^ (oddSteps k (n % 2 ^ k))) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have h2 : (2 ^ k) % 2 = 0 := by
        rw [Nat.pow_mod, show (2 : ℕ) % 2 = 0 by norm_num, zero_pow (by omega : k ≠ 0)]
        simp
      rw [heq] at h1
      rw [h2] at h1
      exact zero_ne_one h1
    have hlt : 2 ^ k + 1 ≤ 3 ^ (oddSteps k (n % 2 ^ k)) := by omega
    have haff := affine_nat k (n / 2 ^ k) (n % 2 ^ k)
    have hmul : 2 ^ k * (n / 2 ^ k) + (n / 2 ^ k)
        ≤ 3 ^ (oddSteps k (n % 2 ^ k)) * (n / 2 ^ k) := by
      have hle := Nat.mul_le_mul hlt (le_refl (n / 2 ^ k))
      rw [add_mul, one_mul] at hle
      exact hle
    have heq : T^[k] n = T^[k] (2 ^ k * (n / 2 ^ k) + n % 2 ^ k) := by rw [← hn]
    omega
  · intro hcontr
    rw [hn]
    exact affine_drop_of_quotient k (n / 2 ^ k) (n % 2 ^ k) hcontr hr hq

/-- Counting bounds for the periodic set over `Finset.range N`: in each block
of `2 ^ k` consecutive integers there are exactly `contractingCount k` points
of the set. -/
lemma count_range_bounds (k N : ℕ) :
    contractingCount k * (N / 2 ^ k)
      ≤ ((Finset.range N).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card ∧
    ((Finset.range N).filter (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
      ≤ contractingCount k * (N / 2 ^ k) + contractingCount k := by
  classical
  set A : Finset ℕ := (Finset.range (2 ^ k)).filter (fun r => 3 ^ (oddSteps k r) < 2 ^ k) with hA
  have hAc : A.card = contractingCount k := by unfold contractingCount; rw [hA]
  have h2k : 0 < 2 ^ k := by positivity
  constructor
  · -- lower bound: inject `range (N / 2^k) ×ˢ A` via `(q, r) ↦ 2^k * q + r`
    have hcard : (Finset.range (N / 2 ^ k) ×ˢ A).card = contractingCount k * (N / 2 ^ k) := by
      rw [Finset.card_product, Finset.card_range, hAc]
      ring
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => 2 ^ k * p.1 + p.2)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨hq, hrA⟩ := hp
      simp only [hA, Finset.mem_filter, Finset.mem_range] at hrA
      obtain ⟨hr1, hr2⟩ := hrA
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hq1 : p.1 + 1 ≤ N / 2 ^ k := hq
        have h1 : 2 ^ k * (p.1 + 1) ≤ 2 ^ k * (N / 2 ^ k) := Nat.mul_le_mul_left _ hq1
        have h2 : 2 ^ k * (N / 2 ^ k) ≤ N := by
          have hdm := Nat.div_add_mod N (2 ^ k)
          omega
        have h3 : 2 ^ k * p.1 + p.2 < 2 ^ k * (p.1 + 1) := by
          rw [mul_add, mul_one]
          omega
        omega
      · change 3 ^ (oddSteps k ((2 ^ k * p.1 + p.2) % 2 ^ k)) < 2 ^ k
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
        exact hr2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      obtain ⟨-, hr1⟩ := hp₁
      obtain ⟨-, hr2⟩ := hp₂
      simp only [hA, Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have hq : p₁.1 = p₂.1 := by
        have heq' : 2 ^ k * p₁.1 + p₁.2 = 2 ^ k * p₂.1 + p₂.2 := heq
        have e1 := Nat.mul_add_div (show 0 < 2 ^ k by positivity) p₁.1 p₁.2
        have e2 := Nat.mul_add_div (show 0 < 2 ^ k by positivity) p₂.1 p₂.2
        have hdiv : (2 ^ k * p₁.1 + p₁.2) / 2 ^ k
            = (2 ^ k * p₂.1 + p₂.2) / 2 ^ k := by rw [heq']
        rw [e1, e2] at hdiv
        have d1 : p₁.2 / 2 ^ k = 0 := Nat.div_eq_of_lt hr1.1
        have d2 : p₂.2 / 2 ^ k = 0 := Nat.div_eq_of_lt hr2.1
        rw [d1, d2] at hdiv
        omega
      have hr : p₁.2 = p₂.2 := by
        have heq' : 2 ^ k * p₁.1 + p₁.2 = 2 ^ k * p₂.1 + p₂.2 := heq
        have e1 := Nat.mul_add_mod (2 ^ k) p₁.1 p₁.2
        have e2 := Nat.mul_add_mod (2 ^ k) p₂.1 p₂.2
        have hmod : (2 ^ k * p₁.1 + p₁.2) % 2 ^ k
            = (2 ^ k * p₂.1 + p₂.2) % 2 ^ k := by rw [heq']
        rw [e1, e2] at hmod
        rw [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hmod
        exact hmod
      exact Prod.ext hq hr
  · -- upper bound: inject `n ↦ (n / 2^k, n % 2^k)` into `range (N / 2^k + 1) ×ˢ A`
    have hcard : (Finset.range (N / 2 ^ k + 1) ×ˢ A).card
        = contractingCount k * (N / 2 ^ k) + contractingCount k := by
      rw [Finset.card_product, Finset.card_range, hAc]
      ring
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun n : ℕ => (n / 2 ^ k, n % 2 ^ k))
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnN, hnS⟩ := hn
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hle : n / 2 ^ k ≤ N / 2 ^ k := Nat.div_le_div_right (by omega : n ≤ N)
        omega
      · simp only [hA, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ h2k, hnS⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁ / 2 ^ k = n₂ / 2 ^ k := congrArg Prod.fst heq
      have h2 : n₁ % 2 ^ k = n₂ % 2 ^ k := congrArg Prod.snd heq
      calc n₁ = 2 ^ k * (n₁ / 2 ^ k) + n₁ % 2 ^ k := (Nat.div_add_mod n₁ (2 ^ k)).symm
        _ = 2 ^ k * (n₂ / 2 ^ k) + n₂ % 2 ^ k := by rw [h1, h2]
        _ = n₂ := Nat.div_add_mod n₂ (2 ^ k)

/-- The same counting bounds over `Finset.Icc 1 M` (the range version counts
`0` as well, which shifts the count by at most `1`). -/
lemma count_Icc_bounds (k M : ℕ) :
    contractingCount k * ((M + 1) / 2 ^ k) - 1
      ≤ ((Finset.Icc 1 M).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card ∧
    ((Finset.Icc 1 M).filter (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
      ≤ contractingCount k * ((M + 1) / 2 ^ k) + contractingCount k := by
  have hsub1 : (Finset.Icc 1 M).filter (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})
      ⊆ (Finset.range (M + 1)).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k}) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    obtain ⟨⟨-, hxM⟩, hxS⟩ := hx
    exact ⟨by omega, hxS⟩
  have hsub2 : (Finset.range (M + 1)).filter
      (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})
      ⊆ (Finset.Icc 1 M).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k}) ∪ {0} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxM, hxS⟩ := hx
    by_cases hx0 : x = 0
    · simp only [Finset.mem_union, Finset.mem_singleton]
      exact Or.inr hx0
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      exact Or.inl ⟨⟨by omega, by omega⟩, hxS⟩
  have hrange := count_range_bounds k (M + 1)
  constructor
  · have h1 : ((Finset.range (M + 1)).filter
          (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
        ≤ ((Finset.Icc 1 M).filter
          (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card + 1 := by
      calc _ ≤ (((Finset.Icc 1 M).filter
            (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k}) ∪ {0}).card) :=
            Finset.card_le_card hsub2
        _ ≤ ((Finset.Icc 1 M).filter
              (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
            + ({0} : Finset ℕ).card :=
            Finset.card_union_le _ _
        _ = ((Finset.Icc 1 M).filter
              (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card + 1 := by
            rw [Finset.card_singleton]
    omega
  · calc ((Finset.Icc 1 M).filter (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
        ≤ ((Finset.range (M + 1)).filter
          (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card :=
          Finset.card_le_card hsub1
      _ ≤ contractingCount k * ((M + 1) / 2 ^ k) + contractingCount k := hrange.2

/-- The union of contracting residue classes mod `2^k` has density
`contractingCount k / 2^k`. -/
theorem density_contracting_residues (k : ℕ) :
    HasNaturalDensity {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k}
      ((contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  classical
  -- Real division bounds for `(M + 1) / 2 ^ k`.
  have hdivlo : ∀ M : ℕ, ((M : ℝ) + 1) / (2 : ℝ) ^ k - 1
      ≤ (((M + 1) / 2 ^ k : ℕ) : ℝ) := by
    intro M
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmod : (M + 1) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hcast : (((M + 1) / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + (((M + 1) % 2 ^ k : ℕ) : ℝ)
        = (M : ℝ) + 1 := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_add_mod (M + 1) (2 ^ k))
      push_cast at h
      linarith [h]
    have hmodR : (((M + 1) % 2 ^ k : ℕ) : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hmod
    rw [sub_le_iff_le_add, div_le_iff₀ h2k]
    have e : ((((M + 1) / 2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ) ^ k
        = (((M + 1) / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k := by ring
    rw [e]
    linarith [hcast, hmodR]
  have hdivhi : ∀ M : ℕ, (((M + 1) / 2 ^ k : ℕ) : ℝ)
      ≤ ((M : ℝ) + 1) / (2 : ℝ) ^ k := by
    intro M
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hcast : (((M + 1) / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + (((M + 1) % 2 ^ k : ℕ) : ℝ)
        = (M : ℝ) + 1 := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_add_mod (M + 1) (2 ^ k))
      push_cast at h
      linarith [h]
    have hmodR : (0 : ℝ) ≤ (((M + 1) % 2 ^ k : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ h2k]
    linarith [hcast, hmodR]
  -- Real forms of the counting bounds.
  have hlowR : ∀ M : ℕ, (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ) - 1
      ≤ ((Finset.Icc 1 M).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card := by
    intro M
    have hnat := (count_Icc_bounds k M).1
    by_cases h1 : 1 ≤ contractingCount k * ((M + 1) / 2 ^ k)
    · have hcast : ((contractingCount k * ((M + 1) / 2 ^ k) - 1 : ℕ) : ℝ)
          = (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hnat
    · have h0 : contractingCount k * ((M + 1) / 2 ^ k) = 0 := by omega
      have h0R : (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ) = 0 := by
        have h : ((contractingCount k * ((M + 1) / 2 ^ k) : ℕ) : ℝ) = 0 := by rw [h0]; simp
        push_cast at h
        exact h
      rw [h0R]
      simp only [zero_sub]
      have hcard0 : (0 : ℝ) ≤ ((Finset.Icc 1 M).filter
          (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card := by
        positivity
      linarith
  have hupR : ∀ M : ℕ, ((Finset.Icc 1 M).filter
      (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
      ≤ (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ) + contractingCount k := by
    intro M
    have hnat := (count_Icc_bounds k M).2
    have hcast : ((contractingCount k * ((M + 1) / 2 ^ k) + contractingCount k : ℕ) : ℝ)
        = (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ) + contractingCount k := by
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hnat
  -- Squeeze inequalities for `M ≥ 1`.
  have hlow : ∀ M : ℕ, 1 ≤ M →
      (contractingCount k : ℝ) / (2 : ℝ) ^ k - ((contractingCount k : ℝ) + 1) / (M : ℝ)
        ≤ (((Finset.Icc 1 M).filter
          (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card : ℝ)
          / (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hApos : (0 : ℝ) ≤ (contractingCount k : ℝ) := by positivity
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have h2kne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
    rw [le_div_iff₀ hMpos]
    have e : ((contractingCount k : ℝ) / (2 : ℝ) ^ k
          - ((contractingCount k : ℝ) + 1) / (M : ℝ)) * (M : ℝ)
        = (contractingCount k : ℝ) * ((M : ℝ) + 1) / (2 : ℝ) ^ k
          - (contractingCount k : ℝ) - 1
          - (contractingCount k : ℝ) / (2 : ℝ) ^ k := by
      field_simp
      ring
    rw [e]
    have h1 : (contractingCount k : ℝ) * ((((M : ℝ) + 1) / (2 : ℝ) ^ k) - 1)
        ≤ (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hApos
      exact hdivlo M
    have h2 : (contractingCount k : ℝ) * ((((M : ℝ) + 1) / (2 : ℝ) ^ k) - 1) - 1
        ≤ ((Finset.Icc 1 M).filter
          (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card := by
      linarith [h1, hlowR M]
    have h3 : (contractingCount k : ℝ) * ((M : ℝ) + 1) / (2 : ℝ) ^ k
        - (contractingCount k : ℝ) - 1
        - (contractingCount k : ℝ) / (2 : ℝ) ^ k
        = (contractingCount k : ℝ) * ((((M : ℝ) + 1) / (2 : ℝ) ^ k) - 1) - 1
          - (contractingCount k : ℝ) / (2 : ℝ) ^ k := by
      ring
    rw [h3]
    have h4 : (0 : ℝ) ≤ (contractingCount k : ℝ) / (2 : ℝ) ^ k := by positivity
    linarith [h2, h4]
  have hup : ∀ M : ℕ, 1 ≤ M →
      (((Finset.Icc 1 M).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card : ℝ)
        / (M : ℝ)
        ≤ (contractingCount k : ℝ) / (2 : ℝ) ^ k
          + 2 * (contractingCount k : ℝ) / (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hApos : (0 : ℝ) ≤ (contractingCount k : ℝ) := by positivity
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have h2kne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
    rw [div_le_iff₀ hMpos]
    have e : ((contractingCount k : ℝ) / (2 : ℝ) ^ k
          + 2 * (contractingCount k : ℝ) / (M : ℝ)) * (M : ℝ)
        = (contractingCount k : ℝ) * (M : ℝ) / (2 : ℝ) ^ k
          + 2 * (contractingCount k : ℝ) := by
      field_simp
    rw [e]
    have h1 : (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ)
        ≤ (contractingCount k : ℝ) * ((((M : ℝ) + 1) / (2 : ℝ) ^ k)) := by
      apply mul_le_mul_of_nonneg_left _ hApos
      exact hdivhi M
    have h2 : ((Finset.Icc 1 M).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card
        ≤ (contractingCount k : ℝ) * (((M + 1) / 2 ^ k : ℕ) : ℝ)
          + contractingCount k := hupR M
    have h3 : (contractingCount k : ℝ) * ((((M : ℝ) + 1) / (2 : ℝ) ^ k))
        = (contractingCount k : ℝ) * (M : ℝ) / (2 : ℝ) ^ k
          + (contractingCount k : ℝ) / (2 : ℝ) ^ k := by
      field_simp
    have h4 : (contractingCount k : ℝ) / (2 : ℝ) ^ k ≤ (contractingCount k : ℝ) := by
      rw [div_le_iff₀ h2k]
      have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc (contractingCount k : ℝ) = (contractingCount k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (contractingCount k : ℝ) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left h1k hApos
    linarith [h1, h2, h3, h4]
  -- Limits of the bounding functions.
  have hL : Filter.Tendsto (fun M : ℕ => (contractingCount k : ℝ) / (2 : ℝ) ^ k
      - ((contractingCount k : ℝ) + 1) / (M : ℝ))
      Filter.atTop (nhds ((contractingCount k : ℝ) / (2 : ℝ) ^ k)) := by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat ((contractingCount k : ℝ) + 1)
    have h1 := (tendsto_const_nhds (x := (contractingCount k : ℝ) / (2 : ℝ) ^ k)).sub h0
    simpa using h1
  have hU : Filter.Tendsto (fun M : ℕ => (contractingCount k : ℝ) / (2 : ℝ) ^ k
      + 2 * (contractingCount k : ℝ) / (M : ℝ))
      Filter.atTop (nhds ((contractingCount k : ℝ) / (2 : ℝ) ^ k)) := by
    have h0 := tendsto_const_div_atTop_nhds_zero_nat (2 * (contractingCount k : ℝ))
    have h1 := (tendsto_const_nhds (x := (contractingCount k : ℝ) / (2 : ℝ) ^ k)).add h0
    simpa using h1
  have htend : Filter.Tendsto (fun M : ℕ =>
      (((Finset.Icc 1 M).filter
        (· ∈ {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k})).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds ((contractingCount k : ℝ) / (2 : ℝ) ^ k)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hlow M hM
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hup M hM
  have hcast2 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  rw [hcast2]
  exact ⟨Filter.Tendsto.liminf_eq htend, Filter.Tendsto.limsup_eq htend⟩

/-- The counting ratio for any set is bounded in `[0, 1]`, in all the senses
the liminf/limsup API needs. -/
lemma ratio_bounds (S : Set ℕ) [DecidablePred (· ∈ S)] :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ)) ∧
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun M : ℕ => (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ)) := by
  have hle1 : ∀ᶠ M in Filter.atTop,
      (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [div_le_one (by exact_mod_cast hM : (0 : ℝ) < M)]
    have hle : ((Finset.Icc 1 M).filter (· ∈ S)).card ≤ M := by
      calc _ ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
        _ = M := by rw [Nat.card_Icc]; simp
    exact_mod_cast hle
  have hge0 : ∀ᶠ M in Filter.atTop,
      (0 : ℝ) ≤ (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ) := by
    filter_upwards with M
    positivity
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.isBoundedUnder_of_eventually_le hle1
  · exact Filter.isBoundedUnder_of_eventually_ge hge0
  · exact Filter.IsCoboundedUnder.of_frequently_le (Filter.Eventually.frequently hle1)

/-- Two sets that agree past a threshold have the same natural density. -/
theorem HasNaturalDensity.congr_eventually {S S' : Set ℕ} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ S')] {d : ℝ} (N : ℕ) (h : ∀ n ≥ N, n ∈ S ↔ n ∈ S')
    (hS : HasNaturalDensity S d) : HasNaturalDensity S' d := by
  classical
  have hcard : ∀ M : ℕ,
      ((Finset.Icc 1 M).filter (· ∈ S)).card
        ≤ ((Finset.Icc 1 M).filter (· ∈ S')).card + N ∧
      ((Finset.Icc 1 M).filter (· ∈ S')).card
        ≤ ((Finset.Icc 1 M).filter (· ∈ S)).card + N := by
    intro M
    constructor
    · have hsub : (Finset.Icc 1 M).filter (· ∈ S)
          ⊆ (Finset.Icc 1 M).filter (· ∈ S') ∪ Finset.range N := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨⟨hx1, hxM⟩, hxS⟩ := hx
        by_cases hxN : x < N
        · simp only [Finset.mem_union, Finset.mem_range]
          exact Or.inr hxN
        · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inl ⟨⟨hx1, hxM⟩, (h x (by omega)).mp hxS⟩
      calc ((Finset.Icc 1 M).filter (· ∈ S)).card
          ≤ (((Finset.Icc 1 M).filter (· ∈ S')) ∪ Finset.range N).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 M).filter (· ∈ S')).card + (Finset.range N).card :=
            Finset.card_union_le _ _
        _ = ((Finset.Icc 1 M).filter (· ∈ S')).card + N := by rw [Finset.card_range]
    · have hsub : (Finset.Icc 1 M).filter (· ∈ S')
          ⊆ (Finset.Icc 1 M).filter (· ∈ S) ∪ Finset.range N := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨⟨hx1, hxM⟩, hxS⟩ := hx
        by_cases hxN : x < N
        · simp only [Finset.mem_union, Finset.mem_range]
          exact Or.inr hxN
        · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inl ⟨⟨hx1, hxM⟩, (h x (by omega)).mpr hxS⟩
      calc ((Finset.Icc 1 M).filter (· ∈ S')).card
          ≤ (((Finset.Icc 1 M).filter (· ∈ S)) ∪ Finset.range N).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.Icc 1 M).filter (· ∈ S)).card + (Finset.range N).card :=
            Finset.card_union_le _ _
        _ = ((Finset.Icc 1 M).filter (· ∈ S)).card + N := by rw [Finset.card_range]
  obtain ⟨hbdd_le, hbdd_ge, -⟩ := ratio_bounds S
  have hf : Filter.Tendsto (fun M : ℕ =>
      (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds d) :=
    tendsto_of_liminf_eq_limsup hS.1 hS.2 hbdd_le hbdd_ge
  have hg : Filter.Tendsto (fun M : ℕ =>
      (((Finset.Icc 1 M).filter (· ∈ S')).card : ℝ) / (M : ℝ))
      Filter.atTop (nhds d) := by
    have hN0 : Filter.Tendsto (fun M : ℕ => (N : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)
    have hlow : Filter.Tendsto (fun M : ℕ =>
        (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ) - (N : ℝ) / (M : ℝ))
        Filter.atTop (nhds d) := by
      have h1 := hf.sub hN0
      simpa using h1
    have hup : Filter.Tendsto (fun M : ℕ =>
        (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) / (M : ℝ) + (N : ℝ) / (M : ℝ))
        Filter.atTop (nhds d) := by
      have h1 := hf.add hN0
      simpa using h1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hcast : (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ)
          ≤ (((Finset.Icc 1 M).filter (· ∈ S')).card : ℝ) + (N : ℝ) := by
        exact_mod_cast (hcard M).1
      rw [sub_le_iff_le_add, ← add_div, div_le_iff₀ hMpos, div_mul_cancel₀ _ (ne_of_gt hMpos)]
      exact hcast
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hcast : (((Finset.Icc 1 M).filter (· ∈ S')).card : ℝ)
          ≤ (((Finset.Icc 1 M).filter (· ∈ S)).card : ℝ) + (N : ℝ) := by
        exact_mod_cast (hcard M).2
      rw [← add_div, div_le_iff₀ hMpos, div_mul_cancel₀ _ (ne_of_gt hMpos)]
      exact hcast
  exact ⟨Filter.Tendsto.liminf_eq hg, Filter.Tendsto.limsup_eq hg⟩

/-- **Distribution theorem.** The set of `n` whose `k`-th iterate drops has
exact natural density `contractingCount k / 2^k`. -/
theorem drop_density (k : ℕ) (hk : 1 ≤ k) :
    HasNaturalDensity {n : ℕ | T^[k] n < n}
      ((contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  apply HasNaturalDensity.congr_eventually
    (S := {n : ℕ | 3 ^ (oddSteps k (n % 2 ^ k)) < 2 ^ k}) (N := 8 ^ k)
  · intro n hn
    exact (drop_iff_of_large k n hk hn).symm
  · exact density_contracting_residues k

/-- The per-`k` densities tend to `1`: this is `contracting_parity_density_tendsto_one`,
already proved. -/
theorem drop_density_tendsto_one :
    Filter.Tendsto (fun k : ℕ => (contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ))
      Filter.atTop (nhds 1) :=
  contracting_parity_density_tendsto_one

/-- Dropping at step `k` implies stopping time at most `k`. -/
theorem drop_implies_stoppingTime_le (k n : ℕ) (h : T^[k] n < n) :
    stoppingTime n ≤ k := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simp only [Function.iterate_zero_apply] at h
    exact absurd h (lt_irrefl n)
  · exact Nat.sInf_le ⟨hkpos, h⟩

/-- Hence the drop density is a lower bound for the lower density of
`{n | stoppingTime n ≤ k}`. -/
theorem stoppingTime_le_lowerDensity (k : ℕ) (hk : 1 ≤ k) :
    (contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤
      lowerDensity {n : ℕ | stoppingTime n ≤ k} := by
  classical
  have hsub : ∀ M : ℕ,
      ((Finset.Icc 1 M).filter (· ∈ {n : ℕ | T^[k] n < n})).card
        ≤ ((Finset.Icc 1 M).filter (· ∈ {n : ℕ | stoppingTime n ≤ k})).card := by
    intro M
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨hx1, hxM⟩, hxT⟩ := hx
    exact ⟨⟨hx1, hxM⟩, drop_implies_stoppingTime_le k x hxT⟩
  have hle : ∀ M : ℕ,
      (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | T^[k] n < n})).card : ℝ) / (M : ℝ)
        ≤ (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | stoppingTime n ≤ k})).card : ℝ)
          / (M : ℝ) := by
    intro M
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · subst hM0
      simp
    · have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have h' : (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | T^[k] n < n})).card : ℝ)
          ≤ (((Finset.Icc 1 M).filter (· ∈ {n : ℕ | stoppingTime n ≤ k})).card : ℝ) := by
        exact_mod_cast hsub M
      rw [div_le_iff₀ hMposR, div_mul_cancel₀ _ (ne_of_gt hMposR)]
      exact h'
  have hd := drop_density k hk
  calc (contractingCount k : ℝ) / ((2 ^ k : ℕ) : ℝ)
      = lowerDensity {n : ℕ | T^[k] n < n} := hd.1.symm
    _ ≤ lowerDensity {n : ℕ | stoppingTime n ≤ k} := by
        apply Filter.liminf_le_liminf
        · filter_upwards with M
          exact hle M
        · exact (ratio_bounds {n : ℕ | T^[k] n < n}).2.1
        · exact (ratio_bounds {n : ℕ | stoppingTime n ≤ k}).2.2

#print axioms drop_density
#print axioms drop_iff_of_large

end Collatz.Terras

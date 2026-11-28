import Collatz.TerrasDistribution

/-!
# Tao 2019, slice 1: distribution of the Syracuse valuation

All theorems proved, no `sorry`. Check with
`lake env lean Collatz/TaoSyracuse.lean` — 0 errors, 0 warnings.

One sketch statement did not survive: the naive Lemma 2.1 (`syrValList_eq_iff`,
no positivity hypothesis) is false — counterexample `N = 1`, `n = 2`,
`a = [1, 0]`: `Aff_a(1) = 7` is odd, but `syrValList 1 2 = [2, 2]`. The
paper's induction step needs the last entry to be `≥ 1`, so the statement was
removed and the corrected form with the positivity hypothesis,
`syrValList_eq_iff_pos`, is proved instead.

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
- `syrValList_eq_iff_pos`: induction on `n`, peeling off the last entry
  (paper's proof of Lemma 2.1).
- `count_syrValList`: `a^(n)(N) = a` iff `N` lies in a single odd residue
  class mod `2^(|a|+1)` (via `syrValList_eq_iff_pos` and (1.3)); count its lifts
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

/-- Key identity: `2^(ν₂(3N+1)) * Syr N = 3N+1`. -/
lemma syr_mul (N : ℕ) : 2 ^ syrVal N * Syr N = 3 * N + 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (3 * N + 1) 2

/-- Rational form of `Syr`. -/
lemma syr_rat (N : ℕ) : (Syr N : ℚ) = (3 * N + 1 : ℚ) / (2 : ℚ) ^ syrVal N := by
  have h := syr_mul N
  have hdvd : 2 ^ syrVal N ∣ 3 * N + 1 := ⟨Syr N, h.symm⟩
  calc (Syr N : ℚ) = (((3 * N + 1) / 2 ^ syrVal N : ℕ) : ℚ) := rfl
    _ = ((3 * N + 1 : ℕ) : ℚ) / ((2 ^ syrVal N : ℕ) : ℚ) :=
        Nat.cast_div (K := ℚ) hdvd (by positivity)
    _ = (3 * N + 1 : ℚ) / (2 : ℚ) ^ syrVal N := by push_cast; ring

theorem syr_odd {N : ℕ} (hN : Odd N) : Odd (Syr N) := by
  have hpos : 3 * N + 1 ≠ 0 := by obtain ⟨k, hk⟩ := hN; omega
  have h2 : ¬ (2 : ℕ) ∣ Syr N := by
    have h : Syr N = ordCompl[2] (3 * N + 1) := rfl
    rw [h]
    exact Nat.not_dvd_ordCompl Nat.prime_two hpos
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one (Syr N) with h | h
  · exact absurd (Nat.dvd_of_mod_eq_zero h) h2
  · exact h

theorem syrVal_pos {N : ℕ} (hN : Odd N) : 1 ≤ syrVal N := by
  unfold syrVal
  apply Nat.Prime.factorization_pos_of_dvd (by norm_num : Nat.Prime 2)
  · obtain ⟨k, hk⟩ := hN; omega
  · obtain ⟨k, hk⟩ := hN
    use 3 * k + 2
    omega

theorem syrValList_length (N : ℕ) (n : ℕ) : (syrValList N n).length = n := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih => rw [syrValList, List.length_cons, ih]

/-- Iterates of `Syr` stay odd. -/
lemma syr_iterate_odd {N : ℕ} (hN : Odd N) (n : ℕ) : Odd (Syr^[n] N) := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact syr_odd ih

theorem syrValList_pos {N : ℕ} (hN : Odd N) (n : ℕ) :
    ∀ x ∈ syrValList N n, 1 ≤ x := by
  induction n generalizing N with
  | zero => intro x hx; simp [syrValList] at hx
  | succ n ih =>
    intro x hx
    rw [syrValList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact syrVal_pos hN
    · exact ih (syr_odd hN) x hx

/-- The offset map of a cons: the `i = 0` term splits off. -/
lemma syrOffset_cons (b : ℕ) (l : List ℕ) :
    syrOffset (b :: l) = (3 : ℚ) ^ l.length / (2 : ℚ) ^ (b + l.sum) + syrOffset l := by
  have h0 : (3 : ℚ) ^ (l.length + 1 - 1 - 0) / (2 : ℚ) ^ ((b :: l).drop 0).sum
      = (3 : ℚ) ^ l.length / (2 : ℚ) ^ (b + l.sum) := by simp
  have hS : (∑ i ∈ Finset.range l.length,
        (3 : ℚ) ^ (l.length + 1 - 1 - (i + 1)) / (2 : ℚ) ^ ((b :: l).drop (i + 1)).sum)
      = syrOffset l := by
    unfold syrOffset
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < l.length := Finset.mem_range.mp hi
    have hdrop : (b :: l).drop (i + 1) = l.drop i := rfl
    have hexp : l.length + 1 - 1 - (i + 1) = l.length - 1 - i := by omega
    rw [hdrop, hexp]
  show (∑ i ∈ Finset.range (b :: l).length,
        (3 : ℚ) ^ ((b :: l).length - 1 - i) / (2 : ℚ) ^ ((b :: l).drop i).sum)
      = (3 : ℚ) ^ l.length / (2 : ℚ) ^ (b + l.sum) + syrOffset l
  rw [List.length_cons, Finset.sum_range_succ', h0, hS, add_comm]

/-- The iterate formula (1.7): `Syr^n(N) = 3^n * 2^(-|a|) * N + F_n(a)`
where `a` is the `n`-Syracuse valuation of `N`. -/
theorem syr_iterate_formula {N : ℕ} (hN : Odd N) (n : ℕ) :
    (Syr^[n] N : ℚ) = (3 : ℚ) ^ n * (N : ℚ) / (2 : ℚ) ^ (syrValList N n).sum
      + syrOffset (syrValList N n) := by
  induction n generalizing N with
  | zero => simp [syrValList, syrOffset]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [ih (syr_odd hN)]
    rw [syr_rat]
    have hlist : syrValList N (n + 1) = syrVal N :: syrValList (Syr N) n := rfl
    rw [hlist, List.sum_cons, syrOffset_cons, syrValList_length]
    field_simp
    ring

/-- The affine value `Aff_a(N)`. -/
def affVal (a : List ℕ) (N : ℕ) : ℚ :=
  (3 : ℚ) ^ a.length * (N : ℚ) / (2 : ℚ) ^ a.sum + syrOffset a

lemma syrOffset_snoc (a : List ℕ) (b : ℕ) :
    syrOffset (a ++ [b]) = (3 * syrOffset a + 1) / (2 : ℚ) ^ b := by
  have hlast : (3 : ℚ) ^ (a.length + 1 - 1 - a.length) / (2 : ℚ) ^ ((a ++ [b]).drop a.length).sum
      = 1 / (2 : ℚ) ^ b := by
    rw [show (a ++ [b]).drop a.length = [b] by
      rw [List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]]
    simp
  have hsum : (∑ i ∈ Finset.range a.length,
        (3 : ℚ) ^ (a.length + 1 - 1 - i) / (2 : ℚ) ^ ((a ++ [b]).drop i).sum)
      = (3 : ℚ) / (2 : ℚ) ^ b * syrOffset a := by
    unfold syrOffset
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < a.length := Finset.mem_range.mp hi
    have hdrop : (a ++ [b]).drop i = (a.drop i) ++ [b] := by
      rw [List.drop_append_of_le_length (Nat.le_of_lt hi')]
    have hexp : a.length + 1 - 1 - i = (a.length - 1 - i) + 1 := by omega
    rw [hdrop, List.sum_append, List.sum_singleton, hexp, pow_succ]
    field_simp
    ring
  show (∑ i ∈ Finset.range (a ++ [b]).length,
        (3 : ℚ) ^ ((a ++ [b]).length - 1 - i) / (2 : ℚ) ^ ((a ++ [b]).drop i).sum)
      = (3 * syrOffset a + 1) / (2 : ℚ) ^ b
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, hlast, hsum]
  field_simp

lemma affVal_snoc (a : List ℕ) (b : ℕ) (N : ℕ) :
    affVal (a ++ [b]) N = (3 * affVal a N + 1) / (2 : ℚ) ^ b := by
  unfold affVal
  rw [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton,
    syrOffset_snoc]
  field_simp
  ring

lemma sum_drop_le (a : List ℕ) (i : ℕ) : (a.drop i).sum ≤ a.sum := by
  conv_rhs => rw [← List.take_append_drop i a]
  rw [List.sum_append]
  exact Nat.le_add_left _ _

lemma affVal_nat (a : List ℕ) (N : ℕ) :
    ∃ K : ℕ, (K : ℚ) = (2 : ℚ) ^ a.sum * affVal a N := by
  refine ⟨3 ^ a.length * N + ∑ i ∈ Finset.range a.length,
    3 ^ (a.length - 1 - i) * 2 ^ (a.sum - (a.drop i).sum), ?_⟩
  have h2 : (2 : ℚ) ^ a.sum * syrOffset a = ∑ i ∈ Finset.range a.length,
      (3 : ℚ) ^ (a.length - 1 - i) * (2 : ℚ) ^ (a.sum - (a.drop i).sum) := by
    unfold syrOffset
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hd : (a.drop i).sum ≤ a.sum := sum_drop_le a i
    have hpow : (2 : ℚ) ^ a.sum
        = (2 : ℚ) ^ (a.sum - (a.drop i).sum) * (2 : ℚ) ^ (a.drop i).sum := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hpow]
    field_simp
  push_cast
  unfold affVal
  rw [mul_add, h2]
  field_simp

lemma syrValList_snoc (N : ℕ) (n : ℕ) :
    syrValList N (n + 1) = syrValList N n ++ [syrVal (Syr^[n] N)] := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    show syrVal N :: syrValList (Syr N) (n + 1)
        = (syrVal N :: syrValList (Syr N) n) ++ [syrVal (Syr^[n + 1] N)]
    rw [ih, List.cons_append, Function.iterate_succ_apply]

/-- The corrected form of Lemma 2.1 (with the positivity hypothesis the paper
uses): `a^(n)(N)` is the unique positive tuple `a` of length `n` for which
`Aff_a(N)` is an odd integer. The naive form without the positivity hypothesis
is false (e.g. `N = 1`, `n = 2`, `a = [1, 0]`: `Aff_a(1) = 7` is odd, but
`syrValList 1 2 = [2, 2]`), because the induction step needs the last entry
to be `≥ 1`. -/
theorem syrValList_eq_of_affVal {N : ℕ} (hN : Odd N) (n : ℕ) (a : List ℕ)
    (hlen : a.length = n) (hpos : ∀ x ∈ a, 1 ≤ x)
    (hAff : ∃ m : ℕ, Odd m ∧ affVal a N = (m : ℚ)) :
    syrValList N n = a := by
  induction n generalizing a with
  | zero =>
    have ha : a = [] := List.length_eq_zero_iff.mp hlen
    rw [ha]
    rfl
  | succ n ih =>
    obtain ⟨m, hm, hAff⟩ := hAff
    have hne : a ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    obtain ⟨a', b, rfl⟩ : ∃ a' b, a = a' ++ [b] :=
      ⟨a.dropLast, a.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen' : a'.length = n := by
      rw [List.length_append, List.length_singleton] at hlen
      omega
    have hb : 1 ≤ b := hpos b (by simp)
    have hpos' : ∀ x ∈ a', 1 ≤ x := fun x hx => hpos x (by simp [hx])
    -- the equation, cleared of denominators
    have hEq : 3 * affVal a' N + 1 = (2 : ℚ) ^ b * (m : ℚ) := by
      rw [affVal_snoc] at hAff
      have h2b : (2 : ℚ) ^ b ≠ 0 := by positivity
      rw [div_eq_iff h2b, mul_comm (↑m) ((2 : ℚ) ^ b)] at hAff
      exact hAff
    obtain ⟨P, hP⟩ := affVal_nat a' N
    have hEqN : 3 * P + 2 ^ a'.sum = 2 ^ (a'.sum + b) * m := by
      have h : (3 : ℚ) * (P : ℚ) + (2 : ℚ) ^ a'.sum
          = (2 : ℚ) ^ (a'.sum + b) * (m : ℚ) := by
        have h1 := congrArg ((2 : ℚ) ^ a'.sum * ·) hEq
        rw [mul_add, mul_one] at h1
        have h2 : (2 : ℚ) ^ a'.sum * (3 * affVal a' N) = 3 * (P : ℚ) := by
          have hrw : (2 : ℚ) ^ a'.sum * (3 * affVal a' N)
              = 3 * ((2 : ℚ) ^ a'.sum * affVal a' N) := by ring
          rw [hrw, ← hP]
        have h3 : (2 : ℚ) ^ a'.sum * ((2 : ℚ) ^ b * (m : ℚ))
            = (2 : ℚ) ^ (a'.sum + b) * (m : ℚ) := by
          rw [← mul_assoc, ← pow_add]
        rw [h2, h3] at h1
        exact h1
      exact_mod_cast h
    -- 2^s divides 3P, hence divides P
    have hdvd1 : 2 ^ a'.sum ∣ 3 * P := by
      have h1 : 2 ^ a'.sum ∣ 2 ^ (a'.sum + b) * m :=
        Dvd.dvd.mul_right (pow_dvd_pow 2 (Nat.le_add_right _ _)) m
      rw [← hEqN] at h1
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr h1
    have hcop : Nat.Coprime (2 ^ a'.sum) 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)]
      intro h3
      have hd : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3
      norm_num at hd
    have hdvd2 : 2 ^ a'.sum ∣ P := hcop.dvd_of_dvd_mul_left hdvd1
    obtain ⟨q, hq⟩ := hdvd2
    have haff' : affVal a' N = (q : ℚ) := by
      have h : (P : ℚ) = (2 : ℚ) ^ a'.sum * (q : ℚ) := by
        rw [hq]; push_cast; ring
      rw [h] at hP
      have h2s : (2 : ℚ) ^ a'.sum ≠ 0 := by positivity
      exact (mul_left_cancel₀ h2s hP).symm
    have hEq3 : 3 * q + 1 = 2 ^ b * m := by
      rw [hq] at hEqN
      have h4 : 3 * (2 ^ a'.sum * q) + 2 ^ a'.sum = 2 ^ a'.sum * (3 * q + 1) := by ring
      have h5 : 2 ^ (a'.sum + b) * m = 2 ^ a'.sum * (2 ^ b * m) := by
        rw [pow_add]; ring
      rw [h4, h5] at hEqN
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a'.sum) hEqN
    have hqodd : Odd q := by
      rcases Nat.even_or_odd q with h | h
      · obtain ⟨k, hk⟩ := h
        obtain ⟨j, hj⟩ := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega : b ≠ 0)) m
        omega
      · exact h
    have ha' : a' = syrValList N n := (ih a' hlen' hpos' ⟨q, hqodd, haff'⟩).symm
    have hqSyr : q = Syr^[n] N := by
      have h := syr_iterate_formula hN n
      rw [← ha'] at h
      have haff2 : affVal a' N = (Syr^[n] N : ℚ) := by
        show (3 : ℚ) ^ a'.length * (N : ℚ) / (2 : ℚ) ^ a'.sum + syrOffset a' = _
        rw [hlen']
        exact h.symm
      exact Nat.cast_inj.mp (haff'.symm.trans haff2)
    have hbval : syrVal (Syr^[n] N) = b := by
      have h3 : 3 * Syr^[n] N + 1 = 2 ^ b * m := by
        rw [hqSyr] at hEq3
        exact hEq3
      have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
      have hm2 : ¬ (2 : ℕ) ∣ m := by
        rintro ⟨j, hj⟩
        obtain ⟨k, hk⟩ := hm
        omega
      show Nat.factorization (3 * Syr^[n] N + 1) 2 = b
      have h2b : Nat.factorization (2 ^ b) 2 = b := by
        rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2)]
        exact Finsupp.single_eq_same
      have hm0' : Nat.factorization m 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hm2
      rw [h3, Nat.factorization_mul (by positivity : (2 : ℕ) ^ b ≠ 0) hm0,
        Finsupp.add_apply, h2b, hm0', add_zero]
    rw [syrValList_snoc, ha', hbval]

theorem syrValList_eq_iff_pos {N : ℕ} (hN : Odd N) (n : ℕ) (a : List ℕ) :
    syrValList N n = a ↔ a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧
      ∃ m : ℕ, Odd m ∧ affVal a N = (m : ℚ) := by
  constructor
  · intro h
    subst h
    refine ⟨syrValList_length N n, syrValList_pos hN n, Syr^[n] N, syr_iterate_odd hN n, ?_⟩
    show (3 : ℚ) ^ (syrValList N n).length * (N : ℚ) / (2 : ℚ) ^ (syrValList N n).sum
        + syrOffset (syrValList N n) = (Syr^[n] N : ℚ)
    rw [syrValList_length]
    exact (syr_iterate_formula hN n).symm
  · rintro ⟨hlen, hpos, hm⟩
    exact syrValList_eq_of_affVal hN n a hlen hpos hm


/-- The integer numerator offset `K(a) = 2^|a| * F_n(a)`. -/
def offsetNum (a : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range a.length, 3 ^ (a.length - 1 - i) * 2 ^ (a.sum - (a.drop i).sum)

lemma affVal_eq (a : List ℕ) (N : ℕ) :
    (2 : ℚ) ^ a.sum * affVal a N
      = (3 : ℚ) ^ a.length * (N : ℚ) + (offsetNum a : ℚ) := by
  have h2 : (2 : ℚ) ^ a.sum * syrOffset a = (offsetNum a : ℚ) := by
    unfold syrOffset offsetNum
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hd : (a.drop i).sum ≤ a.sum := sum_drop_le a i
    have hpow : (2 : ℚ) ^ a.sum
        = (2 : ℚ) ^ (a.sum - (a.drop i).sum) * (2 : ℚ) ^ (a.drop i).sum := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hpow]
    field_simp
  unfold affVal
  rw [mul_add, h2]
  field_simp

lemma affVal_eq_nat (a : List ℕ) (N m : ℕ) :
    affVal a N = (m : ℚ) ↔ 3 ^ a.length * N + offsetNum a = 2 ^ a.sum * m := by
  have h := affVal_eq a N
  have h2s : (2 : ℚ) ^ a.sum ≠ 0 := by positivity
  constructor
  · intro hAff
    have h' : (2 : ℚ) ^ a.sum * (m : ℚ)
        = (3 : ℚ) ^ a.length * (N : ℚ) + (offsetNum a : ℚ) := by
      rw [← hAff]; exact h
    exact_mod_cast h'.symm
  · intro hNat
    have h' : (2 : ℚ) ^ a.sum * (m : ℚ)
        = (3 : ℚ) ^ a.length * (N : ℚ) + (offsetNum a : ℚ) := by
      exact_mod_cast hNat.symm
    rw [← h] at h'
    exact (mul_left_cancel₀ h2s h').symm

lemma offsetNum_odd (a : List ℕ) (hpos : ∀ x ∈ a, 1 ≤ x) (hn : 1 ≤ a.length) :
    Odd (offsetNum a) := by
  obtain ⟨x, l, rfl⟩ : ∃ x l, a = x :: l := by
    cases a with
    | nil => simp at hn
    | cons x l => exact ⟨x, l, rfl⟩
  have hx : 1 ≤ x := hpos x (by simp)
  show Odd (∑ i ∈ Finset.range (l.length + 1),
    3 ^ (l.length + 1 - 1 - i) * 2 ^ ((x :: l).sum - ((x :: l).drop i).sum))
  rw [Finset.sum_range_succ']
  have hf0 : 3 ^ (l.length + 1 - 1 - 0) * 2 ^ ((x :: l).sum - ((x :: l).drop 0).sum)
      = 3 ^ l.length := by
    simp
  have heven : Even (∑ i ∈ Finset.range l.length,
      3 ^ (l.length + 1 - 1 - (i + 1)) * 2 ^ ((x :: l).sum - ((x :: l).drop (i + 1)).sum)) := by
    apply Finset.even_sum
    intro i _
    have hdrop : (x :: l).drop (i + 1) = l.drop i := rfl
    have hle : (l.drop i).sum ≤ l.sum := sum_drop_le l i
    have hexp : 1 ≤ (x :: l).sum - ((x :: l).drop (i + 1)).sum := by
      rw [hdrop]
      simp only [List.sum_cons]
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hexp
    refine ⟨3 ^ (l.length + 1 - 1 - (i + 1)) * 2 ^ k, ?_⟩
    rw [hk, show (1 + k : ℕ) = k + 1 from by omega, pow_succ]
    ring
  rw [hf0]
  exact heven.add_odd (Odd.pow (by norm_num : Odd (3 : ℕ)))


lemma syrValList_eq_cong {n : ℕ} (a : List ℕ) (ha : a.length = n)
    (hpos : ∀ x ∈ a, 1 ≤ x) (N : ℕ) :
    (Odd N ∧ syrValList N n = a) ↔
      3 ^ n * N + offsetNum a ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] := by
  constructor
  · rintro ⟨hN, hEq⟩
    rw [syrValList_eq_iff_pos hN n a] at hEq
    obtain ⟨hlen, hpos', m, hm, hAff⟩ := hEq
    rw [affVal_eq_nat] at hAff
    rw [ha] at hAff
    obtain ⟨t, ht⟩ := hm
    rw [ht] at hAff
    rw [Nat.ModEq]
    rw [hAff]
    have h2 : 2 ^ a.sum * (2 * t + 1) = 2 ^ (a.sum + 1) * t + 2 ^ a.sum := by
      rw [pow_succ]; ring
    rw [h2, add_comm (2 ^ (a.sum + 1) * t) (2 ^ a.sum), Nat.add_mul_mod_self_left]
  · intro hcong
    have h2s : 2 ^ a.sum < 2 ^ (a.sum + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Nat.ModEq] at hcong
    have hmod : (3 ^ n * N + offsetNum a) % 2 ^ (a.sum + 1) = 2 ^ a.sum := by
      rw [hcong]; exact Nat.mod_eq_of_lt h2s
    obtain ⟨t, ht⟩ : ∃ t, 3 ^ n * N + offsetNum a = 2 ^ (a.sum + 1) * t + 2 ^ a.sum := by
      refine ⟨(3 ^ n * N + offsetNum a) / 2 ^ (a.sum + 1), ?_⟩
      have hdiv := Nat.div_add_mod (3 ^ n * N + offsetNum a) (2 ^ (a.sum + 1))
      rw [hmod] at hdiv
      exact hdiv.symm
    have hNodd : Odd N := by
      by_cases hs : a.sum = 0
      · have ha0 : a = [] := by
          cases a with
          | nil => rfl
          | cons x l =>
            have hx : 1 ≤ x := hpos x (by simp)
            simp at hs
            omega
        subst ha0
        have hn0 : n = 0 := by rw [← ha]; simp
        subst hn0
        simp [offsetNum] at ht
        exact ⟨t, by omega⟩
      · have hlen : 1 ≤ a.length := by
          by_contra h
          have h0 : a.length = 0 := by omega
          have haz : a = [] := List.length_eq_zero_iff.mp h0
          subst haz
          exact absurd rfl hs
        have hK : Odd (offsetNum a) := offsetNum_odd a hpos hlen
        have hev : Even (3 ^ n * N + offsetNum a) := by
          rw [ht]
          apply Even.add
          · exact (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : a.sum + 1 ≠ 0))).mul_right t
          · exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : a.sum ≠ 0))
        have hodd : Odd (3 ^ n * N) := by
          have hne : ¬ Even (offsetNum a) := Nat.not_even_iff_odd.mpr hK
          have hne2 : ¬ Even (3 ^ n * N) := (Nat.even_add.mp hev).not.mpr hne
          exact Nat.not_even_iff_odd.mp hne2
        exact (Nat.odd_mul.mp hodd).2
    have hm : ∃ m : ℕ, Odd m ∧ affVal a N = (m : ℚ) := by
      refine ⟨2 * t + 1, ⟨t, rfl⟩, ?_⟩
      rw [affVal_eq_nat, ha, ht, pow_succ]; ring
    exact ⟨hNodd, syrValList_eq_of_affVal hNodd n a ha hpos hm⟩

lemma exists_residue {n s K : ℕ} (hcop : Nat.Coprime (3 ^ n) (2 ^ (s + 1))) :
    ∃ N₀ : ℕ, N₀ < 2 ^ (s + 1) ∧
      3 ^ n * N₀ + K ≡ 2 ^ s [MOD 2 ^ (s + 1)] := by
  have he : NeZero (2 ^ (s + 1)) := ⟨by positivity⟩
  have hcast : ∃ N₀ : ℕ, N₀ < 2 ^ (s + 1) ∧
      ((3 ^ n * N₀ + K : ℕ) : ZMod (2 ^ (s + 1))) = ((2 ^ s : ℕ) : ZMod (2 ^ (s + 1))) := by
    refine ⟨((((ZMod.unitOfCoprime (3 ^ n) hcop)⁻¹ : (ZMod (2 ^ (s + 1)))ˣ) :
        ZMod (2 ^ (s + 1))) * (((2 ^ s : ℕ) : ZMod (2 ^ (s + 1))) - ((K : ℕ) : ZMod (2 ^ (s + 1))))).val,
      ZMod.val_lt _, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    have hu : (3 : ZMod (2 ^ (s + 1))) ^ n
        = ((ZMod.unitOfCoprime (3 ^ n) hcop : (ZMod (2 ^ (s + 1)))ˣ) : ZMod (2 ^ (s + 1))) := by
      rw [ZMod.coe_unitOfCoprime]
      norm_cast
    rw [hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  obtain ⟨N₀, hN₀, hcast⟩ := hcast
  exact ⟨N₀, hN₀, (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast⟩


lemma residue_unique {n s K : ℕ} (hcop : Nat.Coprime (3 ^ n) (2 ^ (s + 1)))
    {N₁ N₂ : ℕ} (h₁ : 3 ^ n * N₁ + K ≡ 2 ^ s [MOD 2 ^ (s + 1)])
    (h₂ : 3 ^ n * N₂ + K ≡ 2 ^ s [MOD 2 ^ (s + 1)])
    (hN₁ : N₁ < 2 ^ (s + 1)) (hN₂ : N₂ < 2 ^ (s + 1)) : N₁ = N₂ := by
  have he : NeZero (2 ^ (s + 1)) := ⟨by positivity⟩
  have e1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁
  have e2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₂
  have hz : ((3 ^ n * N₁ + K : ℕ) : ZMod (2 ^ (s + 1)))
      = ((3 ^ n * N₂ + K : ℕ) : ZMod (2 ^ (s + 1))) := e1.trans e2.symm
  push_cast at hz
  have hunit : IsUnit ((3 : ZMod (2 ^ (s + 1))) ^ n) := by
    have h := Units.isUnit (ZMod.unitOfCoprime (3 ^ n) hcop)
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_pow] at h
  have hcan : ((N₁ : ℕ) : ZMod (2 ^ (s + 1))) = ((N₂ : ℕ) : ZMod (2 ^ (s + 1))) := by
    have h' := add_right_cancel hz
    exact IsUnit.mul_left_cancel hunit h'
  have hmod : N₁ ≡ N₂ [MOD 2 ^ (s + 1)] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcan
  exact hmod.eq_of_lt_of_lt hN₁ hN₂

/-- Exact count (§4): each positive tuple `a` of length `n` with `|a| < n'`
occurs as the valuation of exactly `2^(n'-1-|a|)` odd residues mod `2^n'`. -/
theorem count_syrValList {n n' : ℕ} (hn' : 1 ≤ n') (a : List ℕ) (ha : a.length = n)
    (hpos : ∀ x ∈ a, 1 ≤ x) (hsum : a.sum < n') :
    countValList n n' a = 2 ^ (n' - 1 - a.sum) := by
  have _ := hn'
  have hcop : Nat.Coprime (3 ^ n) (2 ^ (a.sum + 1)) :=
    (Nat.Coprime.pow_right (a.sum + 1) (by decide : Nat.Coprime 3 2)).pow_left n
  obtain ⟨N₀, hN₀lt, hN₀cong⟩ := exists_residue (K := offsetNum a) hcop
  have hpow : 2 ^ (a.sum + 1) * 2 ^ (n' - a.sum - 1) = 2 ^ n' := by
    rw [← pow_add]
    congr 1
    omega
  have hset : Finset.filter (fun N => Odd N ∧ syrValList N n = a) (Finset.range (2 ^ n'))
      = (Finset.range (2 ^ (n' - a.sum - 1))).image (fun t => N₀ + 2 ^ (a.sum + 1) * t) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hNlt, hNodd, hEq⟩
      have hcongN : 3 ^ n * N + offsetNum a ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] :=
        (syrValList_eq_cong a ha hpos N).mp ⟨hNodd, hEq⟩
      have hcong_mod : 3 ^ n * (N % 2 ^ (a.sum + 1)) + offsetNum a
          ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] := by
        have h1 : 3 ^ n * (N % 2 ^ (a.sum + 1)) ≡ 3 ^ n * N [MOD 2 ^ (a.sum + 1)] :=
          (Nat.mod_modEq N _).mul_left (3 ^ n)
        exact (h1.add_right _).trans hcongN
      have hmod : N % 2 ^ (a.sum + 1) = N₀ :=
        residue_unique hcop hcong_mod hN₀cong (Nat.mod_lt _ (by positivity)) hN₀lt
      refine ⟨N / 2 ^ (a.sum + 1), ?_, ?_⟩
      · have hle : 2 ^ (a.sum + 1) * (N / 2 ^ (a.sum + 1)) ≤ N := by
          rw [mul_comm]; exact Nat.div_mul_le_self N _
        have hlt : 2 ^ (a.sum + 1) * (N / 2 ^ (a.sum + 1))
            < 2 ^ (a.sum + 1) * 2 ^ (n' - a.sum - 1) :=
          lt_of_le_of_lt hle (by rw [hpow]; exact hNlt)
        exact Nat.lt_of_mul_lt_mul_left hlt
      · have hdiv := Nat.div_add_mod N (2 ^ (a.sum + 1))
        rw [hmod] at hdiv
        omega
    · rintro ⟨t, ht, rfl⟩
      have hNlt : N₀ + 2 ^ (a.sum + 1) * t < 2 ^ n' := by
        have h2 : 2 ^ (a.sum + 1) * t + 2 ^ (a.sum + 1)
            ≤ 2 ^ (a.sum + 1) * 2 ^ (n' - a.sum - 1) := by
          have hle := Nat.mul_le_mul_left (2 ^ (a.sum + 1)) (Nat.succ_le_of_lt ht)
          rwa [Nat.mul_succ] at hle
        omega
      have hcongN : 3 ^ n * (N₀ + 2 ^ (a.sum + 1) * t) + offsetNum a
          ≡ 2 ^ a.sum [MOD 2 ^ (a.sum + 1)] := by
        have h1 : 3 ^ n * (N₀ + 2 ^ (a.sum + 1) * t) + offsetNum a
            = (3 ^ n * N₀ + offsetNum a) + 2 ^ (a.sum + 1) * (3 ^ n * t) := by ring
        rw [h1]
        have hz : 2 ^ (a.sum + 1) * (3 ^ n * t) ≡ 0 [MOD 2 ^ (a.sum + 1)] :=
          Nat.modEq_zero_iff_dvd.mpr (Dvd.dvd.mul_right (dvd_refl _) _)
        have h3 := hN₀cong.add hz
        simpa using h3
      refine ⟨hNlt, ?_⟩
      exact (syrValList_eq_cong a ha hpos _).mpr hcongN
  have hinj : Function.Injective (fun t => N₀ + 2 ^ (a.sum + 1) * t) := by
    intro x y h
    have h2 : 2 ^ (a.sum + 1) * x = 2 ^ (a.sum + 1) * y := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a.sum + 1)) h2
  unfold countValList
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range]
  congr 1
  omega


/-- Partial sums `S_i = b_1 + ... + b_i` of a list `b`. -/
def partialSums (b : List ℕ) : List ℕ :=
  (List.range b.length).map (fun i => (b.take (i + 1)).sum)

lemma partialSums_length (b : List ℕ) : (partialSums b).length = b.length := by
  simp [partialSums]

lemma partialSums_mem (b : List ℕ) (y : ℕ) :
    y ∈ partialSums b ↔ ∃ i, i < b.length ∧ y = (b.take (i + 1)).sum := by
  simp only [partialSums, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

lemma partialSums_get (b : List ℕ) (i : ℕ) (hi : i < b.length) :
    (partialSums b)[i]'(by rw [partialSums_length]; exact hi) = (b.take (i + 1)).sum := by
  unfold partialSums
  rw [List.getElem_map]
  have hr : (List.range b.length)[i]'(by rw [List.length_range]; exact hi) = i :=
    List.getElem_range (by rw [List.length_range]; exact hi)
  rw [hr]

/-- Partial sums are strictly increasing for positive lists. -/
lemma partialSums_lt {b : List ℕ} (hpos : ∀ x ∈ b, 1 ≤ x) {i j : ℕ}
    (hi : i < b.length) (hij : i < j) (hj : j < b.length) :
    (b.take (i + 1)).sum < (b.take (j + 1)).sum := by
  have h1 : (b.take (j + 1)).sum
      = (b.take (i + 1)).sum + ((b.drop (i + 1)).take (j - i)).sum := by
    have h := List.sum_take_add_sum_drop (b.take (j + 1)) (i + 1)
    rw [List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j + 1), List.drop_take] at h
    rw [show j + 1 - (i + 1) = j - i by omega] at h
    omega
  rw [h1]
  have hlen : ((b.drop (i + 1)).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop]
    omega
  have hne : ((b.drop (i + 1)).take (j - i)) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hlen]
    omega
  obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hne
  have hxpos : 1 ≤ x := by
    apply hpos
    have hmem : x ∈ (b.drop (i + 1)).take (j - i) := by
      rw [hx]; exact List.mem_cons_self
    exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  have hsum : 1 ≤ ((b.drop (i + 1)).take (j - i)).sum := by
    rw [hx]
    simp only [List.sum_cons]
    omega
  omega

lemma partialSums_pairwise_lt {b : List ℕ} (hpos : ∀ x ∈ b, 1 ≤ x) :
    (partialSums b).Pairwise (· < ·) := by
  have hlen : (partialSums b).length = b.length := partialSums_length b
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [partialSums_get b i (by omega : i < b.length),
    partialSums_get b j (by omega : j < b.length)]
  exact partialSums_lt hpos (by omega) hij (by omega)

lemma partialSums_nodup {b : List ℕ} (hpos : ∀ x ∈ b, 1 ≤ x) :
    (partialSums b).Nodup :=
  (partialSums_pairwise_lt hpos).nodup

lemma partialSums_pairwise_le {b : List ℕ} (hpos : ∀ x ∈ b, 1 ≤ x) :
    (partialSums b).Pairwise (· ≤ ·) :=
  (partialSums_pairwise_lt hpos).imp (fun h => le_of_lt h)

/-- Partial sums determine the list. -/
lemma partialSums_inj {b₁ b₂ : List ℕ} (h : partialSums b₁ = partialSums b₂) : b₁ = b₂ := by
  have hlen : b₁.length = b₂.length := by
    have h' := congrArg List.length h
    rwa [partialSums_length, partialSums_length] at h'
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have key : ∀ (b : List ℕ) (i : ℕ) (hi : i < b.length),
      b[i] = (b.take (i + 1)).sum - (b.take i).sum := by
    intro b i hi
    rw [List.sum_take_succ b i hi]
    omega
  rw [key b₁ i hi₁, key b₂ i hi₂]
  have hget : ∀ j : ℕ, j < b₁.length → (b₁.take (j + 1)).sum = (b₂.take (j + 1)).sum := by
    intro j hj
    have hj₂ : j < b₂.length := by omega
    have e := congrArg (fun l : List ℕ => l[j]?) h
    rw [List.getElem?_eq_getElem (by rwa [partialSums_length] : j < (partialSums b₁).length),
      List.getElem?_eq_getElem (by rwa [partialSums_length] : j < (partialSums b₂).length),
      partialSums_get b₁ j hj, partialSums_get b₂ j hj₂] at e
    exact Option.some.inj e
  rw [hget i hi₁]
  congr 1
  cases i with
  | zero => rfl
  | succ i => exact hget i (by omega : i < b₁.length)

lemma partialSums_toFinset_inj {b₁ b₂ : List ℕ} (hpos₁ : ∀ x ∈ b₁, 1 ≤ x)
    (hpos₂ : ∀ x ∈ b₂, 1 ≤ x)
    (h : (partialSums b₁).toFinset = (partialSums b₂).toFinset) : b₁ = b₂ := by
  apply partialSums_inj
  have e1 := (List.toFinset_sort (· ≤ ·) (partialSums_nodup hpos₁)).mpr
    (partialSums_pairwise_le hpos₁)
  have e2 := (List.toFinset_sort (· ≤ ·) (partialSums_nodup hpos₂)).mpr
    (partialSums_pairwise_le hpos₂)
  rw [← e1, ← e2, h]

/-- Taking the first `k` entries of a valuation list gives the `k`-valuation. -/
lemma syrValList_take (N : ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (syrValList N n).take k = syrValList N k := by
  induction n generalizing N k with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hkn' : k ≤ n := by omega
      change (syrVal N :: syrValList (Syr N) n).take (k + 1)
          = syrVal N :: syrValList (Syr N) k
      rw [List.take_succ_cons, ih (N := Syr N) hkn']

/-- The crossing offset: the numerator offset of the prefix, as a function
of the prefix alone. `crossOffset b = ∑_{i=0}^{|b|} 3^{|b|-i} * 2^{S_i(b)}`
where `S_i(b)` is the `i`-th partial sum. -/
def crossOffset (b : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b.length + 1), 3 ^ (b.length - i) * 2 ^ (b.take i).sum

/-- The offset of a list is the crossing offset of its prefix. -/
lemma offsetNum_eq_crossOffset {c : List ℕ} {k : ℕ} (hc : c.length = k + 1) :
    offsetNum c = crossOffset (c.take k) := by
  unfold offsetNum crossOffset
  rw [hc]
  have hlen : (c.take k).length = k := by
    rw [List.length_take, hc]
    omega
  rw [hlen]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < k + 1 := Finset.mem_range.mp hi
  have htake : (c.take k).take i = c.take i := by
    rw [List.take_take, Nat.min_eq_left (by omega : i ≤ k)]
  have hsum : c.sum - (c.drop i).sum = (c.take i).sum := by
    have h := List.sum_take_add_sum_drop c i
    omega
  rw [htake, hsum, show k + 1 - 1 - i = k - i by omega]

/-- The crossing congruence (paper §4, Lemma 4.1 proof): on the event
`n' ≤ S_{k+1}`, the value `3^{k+1} * N + crossOffset (a^(k)(N))` is divisible
by `2^{n'}`. -/
lemma crossing_cong {N k n' : ℕ} (hN : Odd N)
    (hcross : n' ≤ (syrValList N (k + 1)).sum) :
    2 ^ n' ∣ 3 ^ (k + 1) * N + crossOffset (syrValList N k) := by
  have haff : affVal (syrValList N (k + 1)) N = (Syr^[k + 1] N : ℚ) := by
    change (3 : ℚ) ^ (syrValList N (k + 1)).length * (N : ℚ)
        / (2 : ℚ) ^ (syrValList N (k + 1)).sum
        + syrOffset (syrValList N (k + 1)) = (Syr^[k + 1] N : ℚ)
    rw [syrValList_length]
    exact (syr_iterate_formula hN (k + 1)).symm
  have hEq : 3 ^ (k + 1) * N + crossOffset (syrValList N k)
      = 2 ^ (syrValList N (k + 1)).sum * Syr^[k + 1] N := by
    have h1 := (affVal_eq_nat (syrValList N (k + 1)) N (Syr^[k + 1] N)).mp haff
    rw [syrValList_length] at h1
    have h2 : offsetNum (syrValList N (k + 1)) = crossOffset (syrValList N k) := by
      have h := offsetNum_eq_crossOffset (c := syrValList N (k + 1)) (k := k)
        (by rw [syrValList_length])
      rwa [syrValList_take N (by omega : k ≤ k + 1)] at h
    rw [h2] at h1
    exact h1
  rw [hEq]
  exact Dvd.dvd.mul_right (pow_dvd_pow 2 hcross) _

/-- Two residues satisfying the same crossing congruence mod `2^{n'}` agree. -/
lemma crossing_unique {k n' : ℕ} (K : ℕ) {N₁ N₂ : ℕ}
    (h₁ : 2 ^ n' ∣ 3 ^ (k + 1) * N₁ + K) (h₂ : 2 ^ n' ∣ 3 ^ (k + 1) * N₂ + K)
    (hN₁ : N₁ < 2 ^ n') (hN₂ : N₂ < 2 ^ n') : N₁ = N₂ := by
  have hcop : Nat.Coprime (3 ^ (k + 1)) (2 ^ n') :=
    (Nat.Coprime.pow_right n' (by decide : Nat.Coprime 3 2)).pow_left (k + 1)
  have hmod : 3 ^ (k + 1) * N₁ ≡ 3 ^ (k + 1) * N₂ [MOD 2 ^ n'] := by
    have h1 : 3 ^ (k + 1) * N₁ + K ≡ 0 [MOD 2 ^ n'] := Nat.modEq_zero_iff_dvd.mpr h₁
    have h2 : 3 ^ (k + 1) * N₂ + K ≡ 0 [MOD 2 ^ n'] := Nat.modEq_zero_iff_dvd.mpr h₂
    exact Nat.ModEq.add_right_cancel' K (h1.trans h2.symm)
  have he : NeZero (2 ^ n') := ⟨by positivity⟩
  have hz : ((3 ^ (k + 1) * N₁ : ℕ) : ZMod (2 ^ n'))
      = ((3 ^ (k + 1) * N₂ : ℕ) : ZMod (2 ^ n')) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  push_cast at hz
  have hunit : IsUnit ((3 : ZMod (2 ^ n')) ^ (k + 1)) := by
    have h := Units.isUnit (ZMod.unitOfCoprime (3 ^ (k + 1)) hcop)
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_pow] at h
  have hcan : ((N₁ : ℕ) : ZMod (2 ^ n')) = ((N₂ : ℕ) : ZMod (2 ^ n')) :=
    IsUnit.mul_left_cancel hunit hz
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcan).eq_of_lt_of_lt hN₁ hN₂

/-- The `k`-th first-crossing slice has at most `C(n'-1, k)` elements:
the prefix map `N ↦ (partialSums (a^(k)(N))).toFinset` is injective on the
slice (by the crossing congruence) and lands in the `k`-subsets of
`{1, …, n'-1}`. -/
lemma slice_card_le {n' k : ℕ} :
    (Finset.filter (fun N => Odd N ∧ (syrValList N k).sum < n'
        ∧ n' ≤ (syrValList N (k + 1)).sum) (Finset.range (2 ^ n'))).card
      ≤ Nat.choose (n' - 1) k := by
  calc (Finset.filter (fun N => Odd N ∧ (syrValList N k).sum < n'
          ∧ n' ≤ (syrValList N (k + 1)).sum) (Finset.range (2 ^ n'))).card
      ≤ ((Finset.Icc 1 (n' - 1)).powersetCard k).card := by
        apply Finset.card_le_card_of_injOn
          (fun N => (partialSums (syrValList N k)).toFinset)
        · intro N hN
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hN
          obtain ⟨hNlt, hNodd, hS1, hS2⟩ := hN
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          have hpos : ∀ x ∈ syrValList N k, 1 ≤ x := syrValList_pos hNodd k
          have hlen : (partialSums (syrValList N k)).length = k := by
            rw [partialSums_length, syrValList_length]
          constructor
          · intro y hy
            dsimp only at hy
            rw [List.mem_toFinset] at hy
            rw [Finset.mem_Icc]
            obtain ⟨i, hi, rfl⟩ := (partialSums_mem (syrValList N k) y).mp hy
            have hi' : i < k := by
              rw [← syrValList_length N k]; exact hi
            have h1 : 1 ≤ ((syrValList N k).take (i + 1)).sum := by
              have htake : (syrValList N k).take (i + 1) = syrValList N (i + 1) :=
                syrValList_take N (by omega : i + 1 ≤ k)
              rw [htake]
              change 1 ≤ (syrVal N :: syrValList (Syr N) i).sum
              rw [List.sum_cons]
              have h2 := syrVal_pos hNodd
              omega
            have h2 : ((syrValList N k).take (i + 1)).sum ≤ (syrValList N k).sum := by
              have h := List.sum_take_add_sum_drop (syrValList N k) (i + 1)
              omega
            constructor <;> omega
          · rw [List.toFinset_card_of_nodup (partialSums_nodup hpos), hlen]
        · intro N₁ hN₁ N₂ hN₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hN₁ hN₂
          obtain ⟨hN₁lt, hN₁odd, hS₁₁, hS₁₂⟩ := hN₁
          obtain ⟨hN₂lt, hN₂odd, hS₂₁, hS₂₂⟩ := hN₂
          have hpos₁ : ∀ x ∈ syrValList N₁ k, 1 ≤ x := syrValList_pos hN₁odd k
          have hpos₂ : ∀ x ∈ syrValList N₂ k, 1 ≤ x := syrValList_pos hN₂odd k
          have hlist : syrValList N₁ k = syrValList N₂ k :=
            partialSums_toFinset_inj hpos₁ hpos₂ hEq
          have hc₁ := crossing_cong hN₁odd hS₁₂
          have hc₂ := crossing_cong hN₂odd hS₂₂
          rw [hlist] at hc₁
          exact crossing_unique (crossOffset (syrValList N₂ k)) hc₁ hc₂ hN₁lt hN₂lt
    _ = Nat.choose (n' - 1) k := by
        rw [Finset.card_powersetCard, Nat.card_Icc]
        congr 1

/-- The bad set is covered by the first-crossing slices. -/
lemma bad_card_le {n n' : ℕ} (hn : 1 ≤ n) (hn' : 3 * n ≤ n') :
    (Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
      (Finset.range (2 ^ n'))).card
      ≤ ∑ k ∈ Finset.range n, Nat.choose (n' - 1) k := by
  have hsub : Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
        (Finset.range (2 ^ n'))
      ⊆ (Finset.range n).biUnion (fun k => Finset.filter
        (fun N => Odd N ∧ (syrValList N k).sum < n' ∧ n' ≤ (syrValList N (k + 1)).sum)
        (Finset.range (2 ^ n'))) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_range] at hN
    obtain ⟨hNlt, hNodd, hbad⟩ := hN
    have hex : ∃ j, n' ≤ (syrValList N j).sum := ⟨n, hbad⟩
    have hj₀spec : n' ≤ (syrValList N (Nat.find hex)).sum := Nat.find_spec hex
    have hj₀le : Nat.find hex ≤ n := Nat.find_min' hex hbad
    have hj₀pos : 1 ≤ Nat.find hex := by
      by_contra h
      have h0 : Nat.find hex = 0 := by omega
      rw [h0] at hj₀spec
      simp only [syrValList, List.sum_nil] at hj₀spec
      omega
    rw [Finset.mem_biUnion]
    refine ⟨Nat.find hex - 1, by rw [Finset.mem_range]; omega, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hNlt, hNodd, ?_, ?_⟩
      · have h := Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
        omega
      · have h1 : Nat.find hex - 1 + 1 = Nat.find hex := by omega
        rw [h1]
        exact hj₀spec
  calc (Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
          (Finset.range (2 ^ n'))).card
      ≤ ((Finset.range n).biUnion (fun k => Finset.filter
          (fun N => Odd N ∧ (syrValList N k).sum < n' ∧ n' ≤ (syrValList N (k + 1)).sum)
          (Finset.range (2 ^ n')))).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range n, (Finset.filter
          (fun N => Odd N ∧ (syrValList N k).sum < n' ∧ n' ≤ (syrValList N (k + 1)).sum)
          (Finset.range (2 ^ n'))).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range n, Nat.choose (n' - 1) k :=
        Finset.sum_le_sum (fun k hk => slice_card_le)

/-- Binomial tail: `∑_{k<n} C(n'-1,k) ≤ 2^{n'} * (375/432)^n` when `n' ≥ 3n`.
Weight each term by `(3/2)^{n-1-k} ≥ 1`, sum the binomial series, and use
`(5/3)^{n'} = 2^{n'} (5/6)^{n'} ≤ 2^{n'} (5/6)^{3n}`. -/
lemma binom_tail_real {n n' : ℕ} (hn : 1 ≤ n) (hn' : 3 * n ≤ n') :
    (∑ k ∈ Finset.range n, (Nat.choose (n' - 1) k : ℝ))
      ≤ (2 : ℝ) ^ n' * (375 / 432 : ℝ) ^ n := by
  have hn'1 : 1 ≤ n' := by omega
  calc (∑ k ∈ Finset.range n, (Nat.choose (n' - 1) k : ℝ))
      ≤ ∑ k ∈ Finset.range n, (Nat.choose (n' - 1) k : ℝ) * (3/2 : ℝ) ^ (n - 1 - k) := by
        apply Finset.sum_le_sum
        intro k hk
        have h1 : (1:ℝ) ≤ (3/2 : ℝ) ^ (n - 1 - k) := one_le_pow₀ (by norm_num)
        have h2 : (0:ℝ) ≤ (Nat.choose (n' - 1) k : ℝ) := by positivity
        calc (Nat.choose (n' - 1) k : ℝ) = (Nat.choose (n' - 1) k : ℝ) * 1 := (mul_one _).symm
          _ ≤ (Nat.choose (n' - 1) k : ℝ) * (3/2 : ℝ) ^ (n - 1 - k) :=
              mul_le_mul_of_nonneg_left h1 h2
    _ = (3/2 : ℝ) ^ (n - 1) * ∑ k ∈ Finset.range n,
          (Nat.choose (n' - 1) k : ℝ) * (2/3 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hkk : k ≤ n - 1 := by
          have := Finset.mem_range.mp hk; omega
        have hpow : (3/2 : ℝ) ^ (n - 1 - k) = (3/2 : ℝ) ^ (n - 1) * (2/3 : ℝ) ^ k := by
          have h1 : (3/2 : ℝ) ^ (n - 1)
              = (3/2 : ℝ) ^ (n - 1 - k) * (3/2 : ℝ) ^ k := by
            rw [← pow_add, show n - 1 - k + k = n - 1 by omega]
          have h2 : (3/2 : ℝ) ^ k * (2/3 : ℝ) ^ k = 1 := by
            rw [← mul_pow]; norm_num
          rw [h1, mul_assoc, h2, mul_one]
        rw [hpow]; ring
    _ ≤ (3/2 : ℝ) ^ (n - 1) * (5/3 : ℝ) ^ (n' - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : Finset.range n ⊆ Finset.range n' := by
          intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        calc ∑ k ∈ Finset.range n, (Nat.choose (n' - 1) k : ℝ) * (2/3 : ℝ) ^ k
            ≤ ∑ k ∈ Finset.range n', (Nat.choose (n' - 1) k : ℝ) * (2/3 : ℝ) ^ k := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro k _ _
              positivity
          _ = (5/3 : ℝ) ^ (n' - 1) := by
              have h := add_pow ((2/3 : ℝ)) (1 : ℝ) (n' - 1)
              rw [show (2/3 : ℝ) + 1 = 5/3 by norm_num,
                show n' - 1 + 1 = n' by omega] at h
              rw [h]
              apply Finset.sum_congr rfl
              intro m hm
              rw [one_pow, mul_one]
              ring
    _ ≤ (2 : ℝ) ^ n' * (375 / 432 : ℝ) ^ n := by
        have e1 : (3/2 : ℝ) ^ n = (3/2 : ℝ) ^ (n - 1) * (3/2) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          rw [pow_succ]
        have e2 : (5/3 : ℝ) ^ n' = (5/3 : ℝ) ^ (n' - 1) * (5/3) := by
          conv_lhs => rw [show n' = (n' - 1) + 1 by omega]
          rw [pow_succ]
        have e3 : (5/3 : ℝ) ^ n' = (2 : ℝ) ^ n' * (5/6 : ℝ) ^ n' := by
          rw [← mul_pow]; congr 1; norm_num
        have e4 : (5/6 : ℝ) ^ n' ≤ (5/6 : ℝ) ^ (3 * n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn'
        have e5 : (3/2 : ℝ) ^ n * (5/6 : ℝ) ^ (3 * n) = (375/432 : ℝ) ^ n := by
          rw [pow_mul, ← mul_pow]
          norm_num
        have e6 : (3/2 : ℝ) ^ (n - 1) * (5/3 : ℝ) ^ (n' - 1)
            = (2/5 : ℝ) * ((3/2 : ℝ) ^ n * (5/3 : ℝ) ^ n') := by
          rw [e1, e2]; ring
        rw [e6, e3]
        have h7 : (2/5 : ℝ) * ((3/2 : ℝ) ^ n * ((2 : ℝ) ^ n' * (5/6 : ℝ) ^ n'))
            ≤ (2/5 : ℝ) * ((3/2 : ℝ) ^ n * ((2 : ℝ) ^ n' * (5/6 : ℝ) ^ (3 * n))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left e4 (by positivity)
        have h8 : (2/5 : ℝ) * ((3/2 : ℝ) ^ n * ((2 : ℝ) ^ n' * (5/6 : ℝ) ^ (3 * n)))
            = (2/5 : ℝ) * ((2 : ℝ) ^ n' * (375/432 : ℝ) ^ n) := by
          rw [← e5]; ring
        have h9 : (2/5 : ℝ) * ((2 : ℝ) ^ n' * (375/432 : ℝ) ^ n)
            ≤ (2 : ℝ) ^ n' * (375/432 : ℝ) ^ n := by
          have hpos : (0:ℝ) ≤ (2 : ℝ) ^ n' * (375/432 : ℝ) ^ n := by positivity
          calc (2/5 : ℝ) * ((2 : ℝ) ^ n' * (375/432 : ℝ) ^ n)
              ≤ 1 * ((2 : ℝ) ^ n' * (375/432 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_right (by norm_num) hpos
            _ = (2 : ℝ) ^ n' * (375/432 : ℝ) ^ n := one_mul _
        exact (h7.trans (le_of_eq h8)).trans h9

/-- Lemma 4.1 with explicit constants `C = 1`, `c = 1/5`: only an
exponentially small fraction of odd residues have `|a^(n)(N)| ≥ n'`. -/
lemma syrValList_tail_bound : ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ((Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
      (Finset.range (2 ^ n'))).card : ℝ)
      ≤ 1 * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by
  intro n n' hn hn'
  have hcard : ((Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
      (Finset.range (2 ^ n'))).card : ℝ)
      ≤ (∑ k ∈ Finset.range n, (Nat.choose (n' - 1) k : ℝ)) := by
    exact_mod_cast bad_card_le hn hn'
  have hbin := binom_tail_real hn hn'
  have hroot : (2:ℝ) ^ ((1:ℝ)/5) ≤ 432/375 := by
    have h5 : (2:ℝ) ≤ (432/375 : ℝ) ^ 5 := by norm_num
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) h5
      (by norm_num : (0:ℝ) ≤ (1:ℝ)/5)
    have h2 : (((432/375 : ℝ) ^ 5) : ℝ) ^ ((1:ℝ)/5) = 432/375 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 432/375),
        show ((5:ℕ):ℝ) * ((1:ℝ)/5) = 1 by norm_num, Real.rpow_one]
    rwa [h2] at h
  have hbase : (375/432 : ℝ) ≤ (2:ℝ) ^ (-(1/5 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (375/432 : ℝ) = (432/375 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num : (0:ℝ) < 432/375)
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)).mpr hroot
  have hpow : (375/432 : ℝ) ^ n ≤ (2 : ℝ) ^ (-(1/5 : ℝ) * (n : ℝ)) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hbase n
  calc ((Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
          (Finset.range (2 ^ n'))).card : ℝ)
      ≤ (∑ k ∈ Finset.range n, (Nat.choose (n' - 1) k : ℝ)) := hcard
    _ ≤ (2 : ℝ) ^ n' * (375/432 : ℝ) ^ n := hbin
    _ ≤ (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 1 * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * (n : ℝ)) := by ring

/-- Lemma 4.1 (tail bound): only an exponentially small fraction of odd
residues have `|a^(n)(N)| ≥ n'`. -/
theorem syrValList_tail : ∃ C c : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ((Finset.filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)
      (Finset.range (2 ^ n'))).card : ℝ)
      ≤ C * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-c * n) :=
  ⟨1, 1/5, by norm_num, le_refl 1, syrValList_tail_bound⟩

/-- Lists of length `n` with all entries `≤ s`, as a Finset. -/
def listsLen (n s : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Fin n → Fin (s + 1))).image
    (fun f => List.ofFn (fun i => (f i : ℕ)))

lemma listsLen_mem (n s : ℕ) (a : List ℕ) :
    a ∈ listsLen n s ↔ a.length = n ∧ ∀ x ∈ a, x ≤ s := by
  unfold listsLen
  constructor
  · intro ha
    rw [Finset.mem_image] at ha
    obtain ⟨f, -, rfl⟩ := ha
    constructor
    · exact List.length_ofFn
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, hi⟩ := hx
      have hfi : (f i : ℕ) < s + 1 := (f i).2
      omega
  · rintro ⟨hlen, hle⟩
    rw [Finset.mem_image]
    have hf : ∀ i : Fin n, a[i.1]'(by rw [hlen]; exact i.2) < s + 1 := by
      intro i
      have hi := hle _ (List.getElem_mem (by rw [hlen]; exact i.2))
      omega
    refine ⟨fun i => ⟨a[i.1]'(by rw [hlen]; exact i.2), hf i⟩, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro i hi₁ hi₂
    rw [List.getElem_ofFn]

/-- Positive lists of length `n` with sum `s`, as a Finset. -/
def fiberFinset (n s : ℕ) : Finset (List ℕ) :=
  (listsLen n s).filter (fun a => (∀ x ∈ a, 1 ≤ x) ∧ a.sum = s)

lemma fiberFinset_mem (n s : ℕ) (a : List ℕ) :
    a ∈ fiberFinset n s ↔ a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.sum = s := by
  unfold fiberFinset
  rw [Finset.mem_filter, listsLen_mem]
  constructor
  · rintro ⟨⟨hlen, hle⟩, hpos, hsum⟩
    exact ⟨hlen, hpos, hsum⟩
  · rintro ⟨hlen, hpos, hsum⟩
    refine ⟨⟨hlen, ?_⟩, hpos, hsum⟩
    intro x hx
    have h1 : x ≤ a.sum := List.single_le_sum (fun y _ => Nat.zero_le y) x hx
    omega

/-- The fiber has at most `C(s, n)` elements: the full partial-sums map is
injective on positive lists and lands in the `n`-subsets of `{1, …, s}`. -/
lemma fiberFinset_card_le (n s : ℕ) :
    (fiberFinset n s).card ≤ Nat.choose s n := by
  calc (fiberFinset n s).card
      ≤ ((Finset.Icc 1 s).powersetCard n).card := by
        apply Finset.card_le_card_of_injOn (fun a => (partialSums a).toFinset)
        · intro a ha
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          obtain ⟨hlen, hpos, hsum⟩ := (fiberFinset_mem n s a).mp ha
          constructor
          · intro y hy
            rw [List.mem_toFinset] at hy
            rw [Finset.mem_Icc]
            obtain ⟨i, hi, rfl⟩ := (partialSums_mem a y).mp hy
            have hi' : i < n := by rw [← hlen]; exact hi
            have h1 : 1 ≤ (a.take (i + 1)).sum := by
              have htake : a.take (i + 1) ≠ [] := by
                rw [← List.length_pos_iff_ne_nil, List.length_take]
                omega
              obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil htake
              have hxpos : 1 ≤ x := hpos x (by
                have hmem : x ∈ a.take (i + 1) := by
                  rw [hx]; exact List.mem_cons_self
                exact List.mem_of_mem_take hmem)
              have hmem : x ∈ a.take (i + 1) := by
                rw [hx]; exact List.mem_cons_self
              have hle : x ≤ (a.take (i + 1)).sum :=
                List.single_le_sum (fun y _ => Nat.zero_le y) x hmem
              omega
            have h2 : (a.take (i + 1)).sum ≤ a.sum := by
              have h := List.sum_take_add_sum_drop a (i + 1)
              omega
            constructor <;> omega
          · rw [List.toFinset_card_of_nodup (partialSums_nodup hpos),
              partialSums_length, hlen]
        · intro a ha b hb hEq
          obtain ⟨_, hpos_a, _⟩ := (fiberFinset_mem n s a).mp ha
          obtain ⟨_, hpos_b, _⟩ := (fiberFinset_mem n s b).mp hb
          exact partialSums_toFinset_inj hpos_a hpos_b hEq
    _ = Nat.choose s n := by
        rw [Finset.card_powersetCard, Nat.card_Icc]
        congr 1

/-- The geometric summand (ℝ version, as in `geom_tail`). -/
noncomputable def geomSummand (n n' : ℕ) (a : List ℕ) : ℝ :=
  if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then (1 / 2 : ℝ) ^ a.sum else 0

/-- The geometric summand in `ENNReal`. -/
noncomputable def geomSummandE (n n' : ℕ) (a : List ℕ) : ENNReal :=
  ENNReal.ofReal (geomSummand n n' a)

lemma geomSummand_nonneg (n n' : ℕ) (a : List ℕ) : 0 ≤ geomSummand n n' a := by
  unfold geomSummand
  split_ifs with h
  · positivity
  · exact le_refl 0

lemma geomSummandE_toReal (n n' : ℕ) (a : List ℕ) :
    (geomSummandE n n' a).toReal = geomSummand n n' a :=
  ENNReal.toReal_ofReal (geomSummand_nonneg n n' a)

lemma ofReal_half_pow (s : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ s) = (1 / 2 : ENNReal) ^ s := by
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1 / 2)]
  congr 1
  have h2 : (0:ℝ) < 2 := by norm_num
  rw [ENNReal.ofReal_div_of_pos h2]
  simp

/-- The fiber as a Finset of the subtype `{a // a.sum = s}`. -/
def fiberSubFinset (n s : ℕ) : Finset {a : List ℕ // a.sum = s} :=
  (fiberFinset n s).attach.map
    ⟨fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2.2⟩,
     fun a b h => by
       dsimp only at h
       injection h with h1
       exact Subtype.ext h1⟩

lemma fiberSubFinset_card (n s : ℕ) :
    (fiberSubFinset n s).card = (fiberFinset n s).card := by
  rw [fiberSubFinset, Finset.card_map, Finset.card_attach]

lemma mem_fiberSubFinset {n s : ℕ} {b : {a : List ℕ // a.sum = s}} :
    b ∈ fiberSubFinset n s ↔ b.1 ∈ fiberFinset n s := by
  constructor
  · intro hb
    rw [fiberSubFinset, Finset.mem_map] at hb
    obtain ⟨a, ha, hab⟩ := hb
    have h1 : a.1 = b.1 := congrArg Subtype.val hab
    rw [← h1]
    exact a.2
  · intro hb
    rw [fiberSubFinset, Finset.mem_map]
    refine ⟨⟨b.1, hb⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

/-- The inner fiber sum is at most `C(s, n) * (1/2)^s` (and `0` for `s < n'`). -/
lemma inner_tsum_le {n n' s : ℕ} :
    ∑' b : {a : List ℕ // a.sum = s}, geomSummandE n n' b.1
      ≤ if n' ≤ s then (Nat.choose s n : ENNReal) * (1 / 2 : ENNReal) ^ s else 0 := by
  have hsupp : ∀ b : {a : List ℕ // a.sum = s}, b ∉ fiberSubFinset n s →
      geomSummandE n n' b.1 = 0 := by
    intro b hb
    rw [mem_fiberSubFinset] at hb
    unfold geomSummandE geomSummand
    rw [ENNReal.ofReal_eq_zero]
    by_cases hcond : b.1.length = n ∧ (∀ x ∈ b.1, 1 ≤ x) ∧ n' ≤ b.1.sum
    · exfalso
      apply hb
      rw [fiberFinset_mem]
      exact ⟨hcond.1, hcond.2.1, b.2⟩
    · rw [ite_eq_right hcond]
  rw [tsum_eq_sum hsupp]
  by_cases hs : n' ≤ s
  · rw [ite_eq_left hs]
    have hterm : ∀ b ∈ fiberSubFinset n s,
        geomSummandE n n' b.1 = (1 / 2 : ENNReal) ^ s := by
      intro b hb
      rw [mem_fiberSubFinset] at hb
      obtain ⟨hlen, hpos, -⟩ := (fiberFinset_mem n s b.1).mp hb
      unfold geomSummandE geomSummand
      rw [ite_eq_left ⟨hlen, hpos, by rw [b.2]; exact hs⟩]
      rw [b.2]
      exact ofReal_half_pow s
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      fiberSubFinset_card]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast fiberFinset_card_le n s) (by positivity)
  · rw [ite_eq_right hs]
    have hz : ∀ b ∈ fiberSubFinset n s, geomSummandE n n' b.1 = 0 := by
      intro b hb
      by_cases hcond : b.1.length = n ∧ (∀ x ∈ b.1, 1 ≤ x) ∧ n' ≤ b.1.sum
      · exfalso
        rw [b.2] at hcond
        exact hs hcond.2.2
      · unfold geomSummandE geomSummand
        simp [hcond]
    exact (Finset.sum_eq_zero hz).le

/-- Negative binomial series: `∑' s, C(s,n) (2/3)^s = 3 * 2^n`. -/
lemma negBinom_tsum (n : ℕ) :
    ∑' s : ℕ, (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s = 3 * 2 ^ n := by
  have hsumm : Summable (fun s : ℕ => (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s) := by
    rw [← summable_nat_add_iff n]
    have h2 : (fun m : ℕ => (Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ (m + n))
        = (fun m : ℕ => (2 / 3 : ℝ) ^ n * ((Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ m)) := by
      funext m
      rw [pow_add]
      ring
    rw [h2]
    exact (summable_choose_mul_geometric_of_norm_lt_one n
      (show ‖(2/3 : ℝ)‖ < 1 by norm_num)).mul_left _
  have hshift : ∑' s : ℕ, (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s
      = ∑' m : ℕ, (Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ (m + n) := by
    have h0 : ∑ i ∈ Finset.range n, (Nat.choose i n : ℝ) * (2 / 3 : ℝ) ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega : i < n)]
      simp
    have hsum : HasSum (fun m : ℕ => (Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ (m + n))
        (∑' s : ℕ, (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s) := by
      apply (hasSum_nat_add_iff
        (f := fun s : ℕ => (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s)
        (g := ∑' s : ℕ, (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s) n).mpr
      rw [h0, add_zero]
      exact hsumm.hasSum
    exact hsum.tsum_eq.symm
  have hfactor : ∀ m : ℕ, (Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ (m + n)
      = (2 / 3 : ℝ) ^ n * ((Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ m) := by
    intro m
    rw [pow_add]
    ring
  have hnb := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) n
    (show ‖(2/3 : ℝ)‖ < 1 by norm_num)
  have h3 : (1 : ℝ) / (1 - 2/3) ^ (n + 1) = 3 ^ (n + 1) := by
    rw [show (1 - 2/3 : ℝ) = 1/3 by norm_num, one_div, ← inv_pow]
    norm_num
  have hfinal : (2/3 : ℝ) ^ n * 3 ^ (n + 1) = 3 * 2 ^ n := by
    calc (2/3 : ℝ) ^ n * 3 ^ (n + 1)
        = (2 ^ n / 3 ^ n) * (3 ^ n * 3) := by rw [div_pow, pow_succ]
      _ = (3 * 2 ^ n) * 3 ^ n / 3 ^ n := by
          rw [div_mul_eq_mul_div]; congr 1; ring
      _ = 3 * 2 ^ n := mul_div_cancel_right₀ _ (by positivity)
  rw [hshift, tsum_congr hfactor, tsum_mul_left, hnb, h3, hfinal]

/-- Negative binomial series in `ENNReal`. -/
lemma negBinom_tsum_ENNReal (n : ℕ) :
    ∑' s : ℕ, (Nat.choose s n : ENNReal) * (2 / 3 : ENNReal) ^ s = 3 * 2 ^ n := by
  have hnonneg : ∀ s : ℕ, 0 ≤ (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s := fun s => by
    positivity
  have hsumm : Summable (fun s : ℕ => (Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s) := by
    rw [← summable_nat_add_iff n]
    have h2 : (fun m : ℕ => (Nat.choose (m + n) n : ℝ) * (2 / 3 : ℝ) ^ (m + n))
        = (fun m : ℕ => (2 / 3 : ℝ) ^ n * ((Nat.choose (m + n) n : ℝ)
          * (2 / 3 : ℝ) ^ m)) := by
      funext m
      rw [pow_add]
      ring
    rw [h2]
    exact (summable_choose_mul_geometric_of_norm_lt_one n
      (show ‖(2/3 : ℝ)‖ < 1 by norm_num)).mul_left _
  have h := ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm
  rw [negBinom_tsum n] at h
  have hterm : ∀ s : ℕ, ENNReal.ofReal ((Nat.choose s n : ℝ) * (2 / 3 : ℝ) ^ s)
      = (Nat.choose s n : ENNReal) * (2 / 3 : ENNReal) ^ s := by
    intro s
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2/3),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)]
    norm_num
  rw [← tsum_congr hterm, ← h]
  simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow]

/-- The geometric tsum, in `ENNReal`, is at most `3 * (27/32)^n` when `3n ≤ n'`. -/
lemma geom_ENNReal_bound {n n' : ℕ} (hn' : 3 * n ≤ n') :
    ∑' a : List ℕ, geomSummandE n n' a ≤ 3 * (27 / 32 : ENNReal) ^ n := by
  have hfib : ∑' a : List ℕ, geomSummandE n n' a
      = ∑' s : ℕ, ∑' b : {a : List ℕ // a.sum = s}, geomSummandE n n' b.1 :=
    (tsum_fiberwise (fun a : List ℕ => geomSummandE n n' a)
      (fun a : List ℕ => a.sum)).symm
  rw [hfib]
  have hinner : ∑' s : ℕ, ∑' b : {a : List ℕ // a.sum = s}, geomSummandE n n' b.1
      ≤ ∑' s : ℕ, (if n' ≤ s then (Nat.choose s n : ENNReal) * (1 / 2 : ENNReal) ^ s
          else 0) :=
    tsum_le_tsum (fun s => inner_tsum_le)
  refine le_trans hinner ?_
  have hterm : ∀ s : ℕ, (if n' ≤ s then (Nat.choose s n : ENNReal)
        * (1 / 2 : ENNReal) ^ s else 0)
      ≤ (3 / 4 : ENNReal) ^ n' * ((Nat.choose s n : ENNReal)
        * (2 / 3 : ENNReal) ^ s) := by
    intro s
    by_cases hs : n' ≤ s
    · rw [ite_eq_left hs]
      have h34 : (3 / 4 : ENNReal) ^ s ≤ (3 / 4 : ENNReal) ^ n' :=
        pow_le_pow_of_le_one (by norm_num)
          (by rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num) hs
      have hsplit : (1 / 2 : ENNReal) ^ s
          = (3 / 4 : ENNReal) ^ s * (2 / 3 : ENNReal) ^ s := by
        rw [← mul_pow]
        congr 1
        apply le_antisymm <;>
          rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;> norm_num
      rw [hsplit]
      calc (Nat.choose s n : ENNReal) * ((3 / 4 : ENNReal) ^ s * (2 / 3 : ENNReal) ^ s)
          = (3 / 4 : ENNReal) ^ s * ((Nat.choose s n : ENNReal)
              * (2 / 3 : ENNReal) ^ s) := by ring
        _ ≤ (3 / 4 : ENNReal) ^ n' * ((Nat.choose s n : ENNReal)
              * (2 / 3 : ENNReal) ^ s) :=
            mul_le_mul_of_nonneg_right h34 (by positivity)
    · rw [ite_eq_right hs]
      exact zero_le
  calc ∑' s : ℕ, (if n' ≤ s then (Nat.choose s n : ENNReal) * (1 / 2 : ENNReal) ^ s
        else 0)
      ≤ ∑' s : ℕ, (3 / 4 : ENNReal) ^ n' * ((Nat.choose s n : ENNReal)
          * (2 / 3 : ENNReal) ^ s) := tsum_le_tsum hterm
    _ = (3 / 4 : ENNReal) ^ n' * ∑' s : ℕ, ((Nat.choose s n : ENNReal)
          * (2 / 3 : ENNReal) ^ s) := ENNReal.tsum_mul_left
    _ = (3 / 4 : ENNReal) ^ n' * (3 * 2 ^ n) := by rw [negBinom_tsum_ENNReal n]
    _ ≤ 3 * (27 / 32 : ENNReal) ^ n := by
        have h34n : (3 / 4 : ENNReal) ^ n' ≤ (3 / 4 : ENNReal) ^ (3 * n) :=
          pow_le_pow_of_le_one (by norm_num)
            (by rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num) hn'
        have hprod : (3 / 4 : ENNReal) ^ (3 * n) * 2 ^ n = (27 / 32 : ENNReal) ^ n := by
          rw [pow_mul, ← mul_pow]
          congr 1
          apply le_antisymm <;>
            rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] <;> norm_num
        calc (3 / 4 : ENNReal) ^ n' * (3 * 2 ^ n)
            = 3 * ((3 / 4 : ENNReal) ^ n' * 2 ^ n) := by ring
          _ ≤ 3 * ((3 / 4 : ENNReal) ^ (3 * n) * 2 ^ n) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h34n (by positivity)) (by norm_num)
          _ = 3 * (27 / 32 : ENNReal) ^ n := by rw [hprod]

/-- Geometric tail with explicit constants `C = 3`, `c = 1/5`. -/
lemma geom_tail_bound : ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ∑' a : List ℕ,
      (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then (1 / 2 : ℝ) ^ a.sum else 0)
      ≤ 3 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by
  intro n n' hn hn'
  have htoReal : (∑' a : List ℕ, geomSummandE n n' a).toReal
      = ∑' a : List ℕ, geomSummand n n' a := by
    have h := ENNReal.tsum_toReal_eq (f := fun a : List ℕ => geomSummandE n n' a)
      (fun a => ENNReal.ofReal_ne_top)
    rw [h]
    exact tsum_congr (fun a => geomSummandE_toReal n n' a)
  have hle := geom_ENNReal_bound (n := n) (n' := n') hn'
  have hleR := ENNReal.toReal_mono (b := 3 * (27 / 32 : ENNReal) ^ n) (by finiteness) hle
  rw [htoReal] at hleR
  have hrhs : (3 * (27 / 32 : ENNReal) ^ n).toReal = 3 * (27 / 32 : ℝ) ^ n := by
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [hrhs] at hleR
  have hroot : (2:ℝ) ^ ((1:ℝ)/5) ≤ 32/27 := by
    have h5 : (2:ℝ) ≤ (32/27 : ℝ) ^ 5 := by norm_num
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) h5
      (by norm_num : (0:ℝ) ≤ (1:ℝ)/5)
    have h2 : (((32/27 : ℝ) ^ 5) : ℝ) ^ ((1:ℝ)/5) = 32/27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 32/27),
        show ((5:ℕ):ℝ) * ((1:ℝ)/5) = 1 by norm_num, Real.rpow_one]
    rwa [h2] at h
  have hbase : (27/32 : ℝ) ≤ (2:ℝ) ^ (-(1/5 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (27/32 : ℝ) = (32/27 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num : (0:ℝ) < 32/27)
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)).mpr hroot
  have hpow : (27/32 : ℝ) ^ n ≤ (2 : ℝ) ^ (-(1/5 : ℝ) * (n : ℝ)) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hbase n
  change ∑' a : List ℕ, geomSummand n n' a ≤ 3 * (2 : ℝ) ^ (-(1/5 : ℝ) * (n : ℝ))
  calc ∑' a : List ℕ, geomSummand n n' a
      ≤ 3 * (27/32 : ℝ) ^ n := hleR
    _ ≤ 3 * (2 : ℝ) ^ (-(1/5 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- Geometric tail: the `Geom(2)^n` mass on tuples with `|a| ≥ n'` is
exponentially small in `n`. -/
theorem geom_tail : ∃ C c : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ∑' a : List ℕ,
      (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then (1 / 2 : ℝ) ^ a.sum else 0)
      ≤ C * (2 : ℝ) ^ (-c * n) :=
  ⟨3, 1/5, by norm_num, by norm_num, geom_tail_bound⟩

/-- Odd residues `N < 2^n'` whose `n`-Syracuse valuation has sum `≥ n'`. -/
def badFinset (n n' : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n')).filter (fun N => Odd N ∧ n' ≤ (syrValList N n).sum)

/-- The valuation lists attained by the bad residues. -/
def tailLists (n n' : ℕ) : Finset (List ℕ) :=
  (badFinset n n').image (fun N => syrValList N n)

/-- Proposition 1.9 (§4): the `n`-Syracuse valuation is exponentially close
in total variation to `Geom(2)^n`, in the counting form over odd residues
mod `2^n'`. -/
theorem prop_1_9 : ∃ C c : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ n n' : ℕ, 1 ≤ n → 3 * n ≤ n' →
    ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then
      |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum| else 0)
      ≤ C * (2 : ℝ) ^ (-c * n) := by
  refine ⟨5, 1/5, by norm_num, by norm_num, ?_⟩
  intro n n' hn hn'
  have hn1 : 1 ≤ n' := by omega
  have hpow2 : (2:ℝ) ^ n' / (2:ℝ) ^ (n' - 1) = 2 := by
    rw [div_eq_mul_inv, ← pow_sub₀ (2:ℝ) (by norm_num) (by omega : n' - 1 ≤ n'),
      show n' - (n' - 1) = 1 by omega, pow_one]
  -- Pointwise: the TV summand is at most the empirical tail summand plus the
  -- geometric tail summand (and it is exactly 0 when `|a| < n'`).
  have hpt : (fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then
        |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum| else 0)
      ≤ (fun a : List ℕ => (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
          (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) else 0)
        + (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
          (1 / 2 : ℝ) ^ a.sum else 0)) := by
    intro a
    dsimp only
    by_cases hlen : a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
    · by_cases hsum : a.sum < n'
      · have hcount : (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1)
            = (1 / 2 : ℝ) ^ a.sum := by
          rw [count_syrValList hn1 a hlen.1 hlen.2 hsum]
          push_cast
          rw [div_pow, one_pow, one_div,
            pow_sub₀ (2:ℝ) (by norm_num) (by omega : a.sum ≤ n' - 1)]
          field_simp
        have hnot : ¬ (a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum) :=
          fun h => by omega
        simp only [ite_eq_left hlen, hcount, sub_self, abs_zero, ite_eq_right hnot,
          add_zero, le_refl]
      · push Not at hsum
        rw [ite_eq_left hlen, ite_eq_left ⟨hlen.1, hlen.2, hsum⟩,
          ite_eq_left ⟨hlen.1, hlen.2, hsum⟩]
        calc |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum|
            ≤ |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1)|
              + |(1 / 2 : ℝ) ^ a.sum| := abs_sub _ _
          _ = (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1)
              + (1 / 2 : ℝ) ^ a.sum := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    · have hnot1 : ¬ (a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum) :=
        fun h => hlen ⟨h.1, h.2.1⟩
      simp only [ite_eq_right hlen, ite_eq_right hnot1, add_zero, le_refl]
  -- The empirical tail sum is `(bad card) / 2^(n'-1)` (double counting).
  have hmem : ∀ a ∈ tailLists n n', a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum := by
    intro a ha
    obtain ⟨N, hN, hNa⟩ := Finset.mem_image.mp ha
    have hNb := (Finset.mem_filter.mp hN).2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hNa]; exact syrValList_length N n
    · rw [← hNa]; exact syrValList_pos hNb.1 n
    · rw [← hNa]; exact hNb.2
  have hfilter : ∀ a ∈ tailLists n n',
      (Finset.filter (fun N => Odd N ∧ syrValList N n = a) (Finset.range (2 ^ n')))
      = (badFinset n n').filter (fun N => syrValList N n = a) := by
    intro a ha
    have hsuma : n' ≤ a.sum := (hmem a ha).2.2
    ext N
    simp only [badFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hNlt, hodd, hsa⟩
      exact ⟨⟨hNlt, hodd, by rw [hsa]; exact hsuma⟩, hsa⟩
    · rintro ⟨⟨hNlt, hodd, hle⟩, hsa⟩
      exact ⟨hNlt, hodd, hsa⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun N => syrValList N n)
    (s := badFinset n n') (t := tailLists n n') (by
      intro N hN
      exact Finset.mem_image.mpr ⟨N, hN, rfl⟩)
  have hsuppG : ∀ a : List ℕ, a ∉ tailLists n n' →
      (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
        (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) else 0) = 0 := by
    intro a ha
    by_cases hcond : a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum
    · rw [ite_eq_left hcond]
      by_contra hne
      have hcount0 : countValList n n' a ≠ 0 := by
        intro h0
        apply hne
        rw [h0]
        simp
      have hpos : 0 < countValList n n' a := Nat.pos_of_ne_zero hcount0
      obtain ⟨N, hN⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_range] at hN
      obtain ⟨hNlt, hodd, hsa⟩ := hN
      have hNbad : N ∈ badFinset n n' := by
        unfold badFinset
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hNlt, hodd, by rw [hsa]; exact hcond.2.2⟩
      exact ha (Finset.mem_image.mpr ⟨N, hNbad, hsa⟩)
    · exact ite_eq_right hcond
  have hG : ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
        (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) else 0)
      = ((badFinset n n').card : ℝ) / (2 : ℝ) ^ (n' - 1) := by
    rw [tsum_eq_sum hsuppG]
    calc ∑ a ∈ tailLists n n', (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
            (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) else 0)
        = ∑ a ∈ tailLists n n', (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [ite_eq_left (hmem a ha)]
      _ = (∑ a ∈ tailLists n n', (countValList n n' a : ℝ)) / (2 : ℝ) ^ (n' - 1) := by
          rw [Finset.sum_div]
      _ = ((badFinset n n').card : ℝ) / (2 : ℝ) ^ (n' - 1) := by
          congr 1
          calc ∑ a ∈ tailLists n n', (countValList n n' a : ℝ)
              = ∑ a ∈ tailLists n n',
                  (((badFinset n n').filter (fun N => syrValList N n = a)).card : ℝ) := by
                apply Finset.sum_congr rfl
                intro a ha
                unfold countValList
                rw [hfilter a ha]
            _ = (((badFinset n n').card : ℕ) : ℝ) := by
                rw [← Nat.cast_sum, ← hfib]
  have hGsum : Summable (fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
      (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) else 0) :=
    summable_of_ne_finset_zero hsuppG
  have hHsum : Summable (fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
      (1 / 2 : ℝ) ^ a.sum else 0) := by
    have hfin : ∑' a : List ℕ, geomSummandE n n' a ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) (geom_ENNReal_bound hn')
    have hs := ENNReal.summable_toReal hfin
    have hs2 : Summable (fun a : List ℕ => geomSummand n n' a) := by
      simpa only [geomSummandE_toReal] using hs
    exact hs2
  have hF0 : ∀ a : List ℕ, 0 ≤ (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then
      |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum| else 0) := by
    intro a
    split_ifs with h
    · exact abs_nonneg _
    · exact le_refl 0
  have hFsum : Summable (fun a : List ℕ => if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then
      |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum| else 0) :=
    Summable.of_nonneg_of_le hF0 hpt (hGsum.add hHsum)
  have hH : ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
        (1 / 2 : ℝ) ^ a.sum else 0) ≤ 3 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := geom_tail_bound n n' hn hn'
  have htailval : ((badFinset n n').card : ℝ)
      ≤ 1 * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := syrValList_tail_bound n n' hn hn'
  have hbad2 : ((badFinset n n').card : ℝ) / (2 : ℝ) ^ (n' - 1)
      ≤ 2 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by
    have h1 : ((badFinset n n').card : ℝ) / (2 : ℝ) ^ (n' - 1)
        ≤ (1 * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * n)) / (2 : ℝ) ^ (n' - 1) := by
      gcongr
    have h2 : (1 * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * n)) / (2 : ℝ) ^ (n' - 1)
        = 1 * 2 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by
      have e : (1 * (2 : ℝ) ^ n' * (2 : ℝ) ^ (-(1/5 : ℝ) * n)) / (2 : ℝ) ^ (n' - 1)
          = 1 * ((2 : ℝ) ^ n' / (2 : ℝ) ^ (n' - 1)) * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [e, hpow2]
    refine le_trans h1 ?_
    rw [h2]
    exact le_of_eq (by ring)
  calc ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then
        |(countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) - (1 / 2 : ℝ) ^ a.sum| else 0)
      ≤ ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
          (countValList n n' a : ℝ) / (2 : ℝ) ^ (n' - 1) else 0)
        + ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
          (1 / 2 : ℝ) ^ a.sum else 0) := by
        rw [← Summable.tsum_add hGsum hHsum]
        exact hFsum.tsum_le_tsum hpt (hGsum.add hHsum)
    _ = ((badFinset n n').card : ℝ) / (2 : ℝ) ^ (n' - 1)
        + ∑' a : List ℕ, (if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ n' ≤ a.sum then
          (1 / 2 : ℝ) ^ a.sum else 0) := by rw [hG]
    _ ≤ ((badFinset n n').card : ℝ) / (2 : ℝ) ^ (n' - 1)
        + 3 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by linarith [hH]
    _ ≤ 2 * (2 : ℝ) ^ (-(1/5 : ℝ) * n)
        + 3 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := add_le_add hbad2 (le_refl _)
    _ = 5 * (2 : ℝ) ^ (-(1/5 : ℝ) * n) := by ring

#print axioms prop_1_9

end Collatz.TaoSyracuse

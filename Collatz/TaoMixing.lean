import Collatz.TaoSyracuse
import Mathlib.Analysis.Fourier.ZMod

open Classical
open Collatz.TaoSyracuse
open scoped BigOperators

/-!
# Tao 2019, slice 2: fine-scale mixing of Syracuse offsets (§6)

All theorems stated, proofs pending (`sorry`). Check with
`lake env lean Collatz/TaoMixing.lean` — 0 errors, only `sorry` warnings.

## What this is

The second slice of Tao's "Almost all orbits of the Collatz map attain almost
bounded values" (arXiv:1909.03562): the Syracuse random variable
`Syrac(Z/3^nZ)` — the offset `F_n` of `n` iid geometrics, mod `3^n` — is
near-uniform at fine `3`-adic scales. This is the second input (with
Proposition 1.9) to the first-passage stabilisation, Proposition 1.11.

## Paper references (arXiv v7)

- (1.22): `Syrac(Z/3^nZ) ≡ F_n(Geom(2)^n) mod 3^n`.
- (1.23): projection compatibility `Syrac(Z/3^nZ) mod 3^k ≡ Syrac(Z/3^kZ)`.
- (1.25), (1.29): `Syrac ≡ 2^-a_1 + 3·2^-a_[1,2] + … + 3^(n-1)·2^-a_[1,n]`
  (the offset of the *reversed* tuple).
- Lemma 1.12: recursive formula for the Syrac distribution.
- (1.26)/(1.27): Proposition 1.14 and the oscillation `Osc_{m,n}`.
- (1.28): Proposition 1.17, Fourier decay `|E e^{-2πiξ·Syrac/3^n}| ≪ n^-A`.
- §6: Proposition 1.14 from Proposition 1.17 — good event `E` (6.2),
  stopping time `k ≈ n·log3/(2log2)`, the split of `X_n` at `k+1`,
  Plancherel (6.10), Lemma 6.2 (injectivity of `F_n`), Corollary 6.3
  (3-adic separation), collision bound.
- §7: Proposition 7.1, `S_χ(n) ≪ n^-A` — the proof of Proposition 1.17.

## Design choices

- Everything is in the repo's counting style: the Syrac distribution is a
  `∑'` over positive `List ℕ` tuples of the geometric weight, never a
  `PMF` / measure object. `syracVal a n` is the residue of `F_n(a.reverse)`
  mod `3^n`, computed from the integer numerator `offsetNum` and the explicit
  inverse of 2 mod `3^n`, `(3^n+1)/2`.
- The oscillation (1.27) uses `Y'.val % 3^m = Y.val % 3^m` for the
  `mod 3^m` classes (avoids carrying a divisibility hypothesis in the def).
- Fourier coefficients are `ZMod.dft` of the Syrac PMF, which is exactly the
  paper's `E e^{-2πiξ·Syrac/3^n}` (note `dft` already carries the minus sign).
- Decay rates are `∀ A > 0, ∃ C, … ≤ C * m^-A` (the Lean rendering of
  `≪_A`), and "n sufficiently large" is `∃ N₀, ∀ n ≥ N₀, …`.
- The `3`-adic separation (Corollary 6.3) and the collision bound carry the
  paper's `0.99` constant from (6.8); the size estimate it feeds on is the
  paper's own computation (`log²2 / (4 log(4/3)) ≈ 0.42 < 0.99·log 2`).

## What is provable now, and what is not

- Provable in this slice (no new analysis): `two_mul_invTwo`,
  `syracProb_nonneg`, `syracProb_sum`, `syracVal_proj`, `osc_le_two`,
  `syrOffset_injective` (Lemma 6.2), `syracVal_split`, `plancherel_osc`
  (finite Plancherel from `ZMod.dft` orthogonality — not found ready-made
  in Mathlib), `syracVal_prefix_injective` (Corollary 6.3),
  `collision_bound`, `fourierCoeff_eq_syracChar`.
- Blocked on Lemma 2.2 (§2, Chernoff-type local bound — not yet built):
  `good_event_compl`.
- Blocked on §7 (Slice 3): `prop_1_17` and `prop_7_1` (the Fourier decay
  itself), hence `prop_1_14_narrow` and `prop_1_14` (whose §6 assembly
  consumes Proposition 1.17).

## Not in this slice

- §7 (Proposition 7.1: white-point cancellation, black triangles, renewal
  process) — Slice 3, the hard core.
- §5 (Proposition 1.11, first passage) and §3 (Theorem 3.1) — later slices,
  conditional on Propositions 1.9 and 1.14.
-/

namespace Collatz.TaoMixing

/-- `NeZero (3 ^ n)` for the `ZMod` Fourier API (`ZMod.dft`, `ZMod.stdAddChar`). -/
instance {n : ℕ} : NeZero (3 ^ n) :=
  ⟨pow_ne_zero n (by norm_num)⟩

/-- The inverse of `2` mod `3^n`, explicitly `(3^n + 1) / 2`. -/
def invTwo (n : ℕ) : ZMod (3 ^ n) :=
  (((3 ^ n + 1) / 2 : ℕ) : ZMod (3 ^ n))

/-- The Syracuse offset of the tuple `a`, mod `3^n`: the residue of
`F_n(a.reverse)` (paper (1.29)). Uses `offsetNum a.reverse / 2^|a|`. -/
def syracVal (a : List ℕ) (n : ℕ) : ZMod (3 ^ n) :=
  (offsetNum a.reverse : ZMod (3 ^ n)) * (invTwo n) ^ a.sum

/-- The distribution of `Syrac(Z/3^nZ)` (1.22): the pushforward of
`Geom(2)^n` under the offset map, as a `∑'` over positive tuples. -/
noncomputable def syracProb (n : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  ∑' a : List ℕ,
    if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ syracVal a n = Y then (1 / 2 : ℝ) ^ a.sum
    else 0

/-- The oscillation (1.27): `L¹` distance of a tuple from its averages over
`mod 3^m` classes. -/
noncomputable def osc (m n : ℕ) (c : ZMod (3 ^ n) → ℝ) : ℝ :=
  ∑ Y : ZMod (3 ^ n),
    |c Y - (1 / 3 : ℝ) ^ (n - m) *
      ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m), c Y'|

/-- The geometric weight of a positive length-`n` tuple. -/
noncomputable def tupleProb (n : ℕ) (a : List ℕ) : ℝ :=
  if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) then (1 / 2 : ℝ) ^ a.sum else 0

/-- The interval sum `a_[i,j] = a_i + … + a_j` (1-indexed). -/
def intervalSum (a : List ℕ) (i j : ℕ) : ℕ :=
  ((a.drop (i - 1)).take (j - i + 1)).sum

/-- The good event `E` (6.2): every interval sum stays within
`C * (√((j-i) * log n) + log n)` of its mean `2 * (j - i)`. -/
noncomputable def goodTuple (C : ℝ) (n : ℕ) (a : List ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ n →
    |(intervalSum a i j : ℝ) - 2 * ((j : ℝ) - (i : ℝ))|
      ≤ C * (Real.sqrt (((j : ℝ) - (i : ℝ)) * Real.log n) + Real.log n)

/-- The good bounds (6.12) on intervals inside the prefix `a_1, …, a_{k+1}`. -/
noncomputable def goodPrefix (C : ℝ) (n k : ℕ) (a : List ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k + 1 →
    |(intervalSum a (i + 1) j : ℝ) - 2 * ((j : ℝ) - (i : ℝ))|
      ≤ C * (Real.sqrt (((j : ℝ) - (i : ℝ)) * Real.log n) + Real.log n)

/-- The low-part conditions `E_k ∧ B_k ∧ C_{k,l}` (up to the `l`-range,
which is a hypothesis in the theorems that use this): good prefix bounds
plus `a_[1,k+1] = l`. -/
noncomputable def lowCond (C : ℝ) (n k l : ℕ) (a : List ℕ) : Prop :=
  goodPrefix C n k a ∧ (a.take (k + 1)).sum = l

/-- The joint probability that the low part `F_{k+1}(a_{k+1}, …, a_1)` equals
`Y mod 3^n` and the low conditions hold. -/
noncomputable def lowProb (n k l : ℕ) (C : ℝ) (Y : ZMod (3 ^ n)) : ℝ :=
  ∑' a : List ℕ,
    if a.length = n ∧ (∀ x ∈ a, 1 ≤ x) ∧ lowCond C n k l a ∧
        syracVal (a.take (k + 1)) n = Y
    then (1 / 2 : ℝ) ^ a.sum else 0

/-- The Fourier coefficient `E e^{-2πiξ·Syrac/3^n}` (1.28), as `ZMod.dft`
of the Syrac PMF. -/
noncomputable def fourierCoeff (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  ZMod.dft (fun Y => (syracProb n Y : ℂ)) ξ

/-- The §7 quantity `S_χ(n)` (7.2): the expected character of the Syracuse
sum, as a `∑'` over positive tuples. -/
noncomputable def syracChar (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  ∑' a : List ℕ,
    if a.length = n ∧ (∀ x ∈ a, 1 ≤ x)
    then ((1 / 2 : ℂ) ^ a.sum) * ZMod.stdAddChar (-(ξ * syracVal a n))
    else 0

theorem two_mul_invTwo (n : ℕ) : (2 : ZMod (3 ^ n)) * invTwo n = 1 := by
  sorry

theorem syracProb_nonneg (n : ℕ) (Y : ZMod (3 ^ n)) : 0 ≤ syracProb n Y := by
  sorry

theorem syracProb_sum (n : ℕ) : ∑ Y : ZMod (3 ^ n), syracProb n Y = 1 := by
  sorry

/-- Projection compatibility (1.23). -/
theorem syracVal_proj {m n : ℕ} (a : List ℕ) (hmn : m ≤ n) :
    ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) (syracVal a n)
      = syracVal a m := by
  sorry

theorem osc_le_two {m n : ℕ} (c : ZMod (3 ^ n) → ℝ) (hnn : ∀ Y, 0 ≤ c Y)
    (hsum : ∑ Y, c Y = 1) : osc m n c ≤ 2 := by
  sorry

/-- Lemma 6.2: the `n`-Syracuse offset map is injective on positive tuples. -/
theorem syrOffset_injective {n : ℕ} (a b : List ℕ) (ha : a.length = n)
    (hb : b.length = n) (hposa : ∀ x ∈ a, 1 ≤ x) (hposb : ∀ x ∈ b, 1 ≤ x)
    (h : syrOffset a = syrOffset b) : a = b := by
  sorry

/-- The split of `X_n` at `k+1` (§6): the offset of the reversed tuple is
the low part plus `3^(k+1) * 2^-l` times the offset of the tail. -/
theorem syracVal_split {n k : ℕ} (a : List ℕ) (ha : a.length = n)
    (hk : k + 1 ≤ n) :
    syrOffset a.reverse
      = syrOffset ((a.take (k + 1)).reverse)
        + (3 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (a.take (k + 1)).sum
          * syrOffset ((a.drop (k + 1)).reverse) := by
  sorry

/-- Finite Plancherel for the oscillation (6.10): the `L²` distance from the
class averages equals the `L²` mass of the Fourier coefficients outside
`3^(n-m) * Z/3^nZ`. -/
theorem plancherel_osc {m n : ℕ} (hmn : m ≤ n) (g : ZMod (3 ^ n) → ℂ) :
    (3 : ℝ) ^ n * ∑ Y : ZMod (3 ^ n),
      ‖g Y - (1 / 3 : ℂ) ^ (n - m) *
        ∑ Y' ∈ Finset.univ.filter (fun Y' => Y'.val % 3 ^ m = Y.val % 3 ^ m),
          g Y'‖ ^ 2
    = ∑ ξ ∈ Finset.univ.filter
        (fun ξ : ZMod (3 ^ n) => ¬ (3 ^ (n - m) ∣ ξ.val)),
      ‖ZMod.dft g ξ‖ ^ 2 := by
  sorry

/-- Corollary 6.3: the low-part residues are distinct on the good set. -/
theorem syracVal_prefix_injective {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k l : ℕ, k + 1 ≤ n →
      (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2)
        - (99 / 100) * C ^ 2 * Real.log n →
      ∀ a b : List ℕ, a.length = n → b.length = n →
        (∀ x ∈ a, 1 ≤ x) → (∀ x ∈ b, 1 ≤ x) →
        goodPrefix C n k a → goodPrefix C n k b →
        (a.take (k + 1)).sum = l → (b.take (k + 1)).sum = l →
        syracVal (a.take (k + 1)) n = syracVal (b.take (k + 1)) n →
        a.take (k + 1) = b.take (k + 1) := by
  sorry

/-- Collision (Rényi-2) bound for the low part: the squared probabilities
sum to at most `2^-l`, since at most one good prefix hits each residue. -/
theorem collision_bound {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k l : ℕ, k + 1 ≤ n →
      (l : ℝ) ≤ (n : ℝ) * (Real.log 3 / Real.log 2)
        - (99 / 100) * C ^ 2 * Real.log n →
      ∑ Y : ZMod (3 ^ n), (lowProb n k l C Y) ^ 2 ≤ (1 / 2 : ℝ) ^ l := by
  sorry

/-- The good event has nearly full probability (6.3). Needs Lemma 2.2. -/
theorem good_event_compl :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ≤ n →
      ∑' a : List ℕ, (if ¬ goodTuple C n a then tupleProb n a else 0)
        ≤ (n : ℝ) ^ (-A - 1) := by
  sorry

/-- Proposition 1.14 in the regime `0.9n ≤ m ≤ n` (6.1). -/
theorem prop_1_14_narrow :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → 9 * n ≤ 10 * m → m ≤ n →
      osc m n (syracProb n) ≤ C * (m : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.14 (fine-scale mixing of `n`-Syracuse offsets). -/
theorem prop_1_14 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      osc m n (syracProb n) ≤ C * (m : ℝ) ^ (-A) := by
  sorry

/-- Proposition 1.17 (decay of the characteristic function). -/
theorem prop_1_17 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n),
      ξ.val % 3 ≠ 0 → ‖fourierCoeff n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  sorry

theorem fourierCoeff_eq_syracChar (n : ℕ) (ξ : ZMod (3 ^ n)) :
    fourierCoeff n ξ = syracChar n ξ := by
  sorry

/-- Proposition 7.1 (key Fourier decay estimate, §7 — Slice 3 target). -/
theorem prop_7_1 :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n),
      ξ.val % 3 ≠ 0 → ‖syracChar n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  sorry

#print axioms prop_1_14

end Collatz.TaoMixing

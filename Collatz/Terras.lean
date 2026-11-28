import Collatz.Function
import Collatz.OddCount

open BigOperators

namespace Collatz

/-- Terras's function `T` mapping `n : ℕ` to `n / 2` (if `n` is even) or `(3 * n + 1) / 2` (if `n` is odd). -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `T` agrees with the integer function `C` on non-negative values. -/
lemma T_cast (n : ℕ) : (T n : ℤ) = C n := by
  unfold T C
  split_ifs with h
  · have h2 : (n : ℤ) % 2 = 0 := by
      rw [Int.even_natCast, Nat.even_iff]
      omega
    have hlt : (n : ℤ) % 2 < 2 := by Nat.mod_lt n (by omega)
    simp only [h2, hlt, ↓reduceIte]
    omega
  · have hne : (n : ℤ) % 2 ≠ 0 := by
      rw [Int.even_natCast, Nat.even_iff]
      omega
    have h1 : n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
      omega
    simp only [h, hne, ↓reduceIte]
    omega

/-- Iterates of `T` agree with iterates of `C` on `ℕ`. -/
lemma iterate_cast (i n : ℕ) : ((T^[i] n : ℕ) : ℤ) = C^[i] (n : ℤ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', T_cast, ih]
    exact (Function.iterate_succ_apply' C i (n : ℤ)).symm

/-- Parity of the `i`-th iterate agrees between `T` and `C`. -/
lemma parity_cast (i n : ℕ) : (T^[i] n) % 2 = (C^[i] (n : ℤ)) % 2 := by
  rw [← Int.natCast_mod, iterate_cast]

/-- Number of odd steps in the first `k` iterations of `T`. -/
def oddSteps (k n : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => (T^[i] n) % 2 = 1)).card

/-- `oddSteps` agrees with the integer `oddCount`. -/
lemma oddSteps_eq_oddCount (k n : ℕ) : oddSteps k n = oddCount k (n : ℤ) := by
  have hset : (Finset.range k).filter (fun i => (T^[i] n) % 2 = 1)
            = (Finset.range k).filter (fun i => decide ((C^[i] (n : ℤ)) % 2 = 1)) := by
    apply Finset.filter_congr
    intro i _
    rw [decide_eq_true_eq]
    exact decide_eq_decide.mp (parity_cast i n)
  unfold oddSteps oddCount
  rw [hset]

/-- The `k`-step parity vector of `n`, where bit `i` is `true` iff `T^[i] n` is odd.
Represented as `Fin k → Bool` so it aligns directly with `Collatz.parityVec`. -/
def parityVec (k n : ℕ) : Fin k → Bool :=
  fun i => (T^[i.1] n) % 2 = 1

/-- `parityVec` agrees with the integer `parityVec`. -/
lemma parityVec_eq (k n : ℕ) : parityVec k n = Collatz.parityVec k (n : ℤ) := by
  ext i
  unfold parityVec Collatz.parityVec
  simp only [parity_cast]

/-- `parityVec` is periodic with period `2^k`. -/
lemma parityVec_mod (k n : ℕ) : parityVec k n = parityVec k (n % 2^k) := by
  rw [parityVec_eq, parityVec_eq (k := k) (n := n % 2^k)]
  have hcast : ((n % 2^k : ℕ) : ℤ) = (n : ℤ) % (2^k : ℤ) := by push_cast; rfl
  rw [hcast]
  exact Collatz.parityVec_mod k (n : ℤ)

/-- Stopping time definition for `T`: the smallest `k` such that `T^[k] n < n`. -/
def HasStoppingTime (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n < n

/-- **Affine Drop Criterion:**
If `3^(oddSteps k (n % 2^k)) < 2^k` and `n ≥ 8^k`, then `T^[k] n < n`
(so `n` has finite stopping time).

Writing `n = 2^k * q + r` with `r < 2^k`, the threshold `n ≥ 8^k = 2^k * 4^k`
ensures `q ≥ 4^k`, which dominates the affine remainder `T^[k] r < 4^k`. -/
theorem affine_drop_implies_stopping (k n : ℕ)
    (h_drop : 3 ^ (oddSteps k (n % 2^k)) < 2 ^ k)
    (h_large : n ≥ 8 ^ k) :
    T^[k] n < n := by
  sorry

end Collatz

import Collatz
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Constructions

/-!
# The 2-adic Collatz conjugacy — WORK IN PROGRESS

Status: definitions and statements sketched, proofs in progress (`sorry`).

## What this is

The classical 2-adic picture of the Collatz map (see e.g. Lagarias): the
parity sequence of the iterates of the compressed Collatz map gives a
homeomorphism from the 2-adic integers to binary sequences, and under this
homeomorphism the Collatz map becomes the shift map.

  `paritySeq : ℤ_[2] → (ℕ → Bool)`,  `paritySeq x n = parity of T₂^[n] x`
  `paritySeq (T₂ x) = shift (paritySeq x)`,  `shift s n = s (n + 1)`

The finite shadow of this is already proved in `Collatz.lean`: the
parity-vector map `ZMod (2^m) → (Fin m → Bool)` is bijective
(`parityVec_bijective`). The 2-adic version is its inverse limit.

## Proof plan

- `T₂` is defined on `ℚ_[2]` by cases on `x mod 2`, then restricted to `ℤ_[2]`:
  the two norm bounds (`‖x/2‖ ≤ 1` when `x` is even, `‖(3x+1)/2‖ ≤ 1` when
  `x` is odd) are the two `sorry`s in the definition.
- `paritySeq_eq_parityVec` (the bridge): the first `m` bits of `paritySeq x`
  are the finite parity vector of `x mod 2^m`. Its proof is the projection
  lemma: `T₂^[n] x mod 2` is determined by `x mod 2^(n+1)`, and agrees with
  `C^[n]` on integers (induction on `n`, using the descent property behind
  `C_mod_step` / `C_iter_parity_eq`).
- `paritySeq_bijective`: injectivity via `PadicInt.ext_of_toZModPow` +
  finite injectivity + the bridge; surjectivity via the explicit inverse
  from compatible families (`PadicInt.ofIntSeq`), or topologically: `paritySeq`
  is continuous, `ℤ_[2]` is compact, `(ℕ → Bool)` is Hausdorff, and the image
  is dense by finite surjectivity (`parityVec_bijective`).
- `paritySeq_T₂`: by definition of `paritySeq` (`Function.iterate_succ_apply'`).
- `continuous_paritySeq`: `continuous_pi`; each coordinate factors through
  `PadicInt.toZModPow (n+1)` (continuous into a discrete finite space) via
  the bridge.
- `exists_homeomorph_paritySeq`: a continuous bijection from a compact space
  to a Hausdorff space is a homeomorphism.
-/

namespace Collatz.TwoAdic

open scoped BigOperators

/-- The compressed Collatz map on 2-adic integers: `x / 2` if `x` is even,
`(3 * x + 1) / 2` if `x` is odd. Defined on `ℚ_[2]` and restricted to `ℤ_[2]`. -/
noncomputable def T₂ (x : ℤ_[2]) : ℤ_[2] :=
  if PadicInt.toZMod x = 0 then
    ⟨(x : ℚ_[2]) / 2, by sorry⟩
  else
    ⟨(3 * (x : ℚ_[2]) + 1) / 2, by sorry⟩

/-- The parity sequence of `x`: the `n`-th bit is the parity of `T₂^[n] x`. -/
noncomputable def paritySeq (x : ℤ_[2]) : ℕ → Bool :=
  fun n => decide (PadicInt.toZMod (T₂^[n] x) = 1)

/-- The left shift on binary sequences. -/
def shift (s : ℕ → Bool) : ℕ → Bool :=
  fun n => s (n + 1)

/-- **Bridge lemma.** The first `m` bits of the 2-adic parity sequence are the
finite parity vector of `x mod 2^m`. -/
theorem paritySeq_eq_parityVec (m n : ℕ) (hn : n < m) (x : ℤ_[2]) :
    paritySeq x n = parityVec m (PadicInt.toZModPow m x) ⟨n, hn⟩ := by
  sorry

/-- **The parity-sequence map is bijective.** -/
theorem paritySeq_bijective : Function.Bijective paritySeq := by
  sorry

/-- **Conjugacy.** The Collatz map on `ℤ_[2]` corresponds to the shift on
binary sequences. -/
theorem paritySeq_T₂ (x : ℤ_[2]) : paritySeq (T₂ x) = shift (paritySeq x) := by
  sorry

/-- The parity-sequence map is continuous (product topology). -/
theorem continuous_paritySeq : Continuous paritySeq := by
  sorry

/-- **Homeomorphism.** The parity-sequence map is a homeomorphism
`ℤ_[2] ≃ₜ (ℕ → Bool)`. -/
theorem exists_homeomorph_paritySeq :
    ∃ h : ℤ_[2] ≃ₜ (ℕ → Bool), (h : ℤ_[2] → (ℕ → Bool)) = paritySeq := by
  sorry

#print axioms paritySeq_bijective
#print axioms paritySeq_T₂

end Collatz.TwoAdic

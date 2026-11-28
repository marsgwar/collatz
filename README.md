# Collatz

Classical Collatz results, formalized and machine-checked in Lean 4 with Mathlib.

The main results live in [`Collatz.lean`](Collatz.lean), with Terras's density
theorem in [`Collatz/Terras.lean`](Collatz/Terras.lean) and the stopping-time
distribution (work in progress) in
[`Collatz/TerrasDistribution.lean`](Collatz/TerrasDistribution.lean). All
theorems in Parts 1-3 depend only on the standard axioms
`[propext, Classical.choice, Quot.sound]` - no `sorry`.

## Contents

**Part 1 - Compressed Collatz map and the parity-vector bijection.**
The compressed map `C(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`, and the
parity vector of its first `m` iterates.

- `C_mod_step` - congruence mod `2^(k+1)` steps down to congruence mod `2^k`.
- `C_iter_parity_eq` - congruence mod `2^m` determines the parity at each step `i < m`.
- `parityVec_bijective` - the parity-vector map `ZMod (2^m) → (Fin m → Bool)` is bijective.

**Part 1B - Terras's affine formula.**

- `oddCount` - number of odd iterates among the first `m` steps from `r`.
- `C_iter_affine` - `C^m(2^m * q + r) = 3^(oddCount m r) * q + C^m(r)` (Terras, 1976).
- `terras_contraction` - if `3^(oddCount m r) < 2^m`, the iterate contracts for large enough `q`.

**Part 2 - Accelerated Syracuse map and the trailing-ones lemma.**
With `T(n) = (3n+1) / 2^(v2(3n+1))`:

- `trailing_ones_iter` - for `n = 2^m * q - 1` with `q` odd, `T^j(n) = 2^(m-j) * 3^j * q - 1` for `j ≤ m - 1`.
- `trailing_ones_exit` - at step `m`, `v2(3 * T^(m-1)(n) + 1) ≥ 2` and `T^m(n) = (3^m * q - 1) / 2^(v2(3^m * q - 1))`.

**Part 3 - Terras's stopping-time density theorem** ([`Collatz/Terras.lean`](Collatz/Terras.lean)).
The set of positive integers with finite stopping time has natural density 1 (Terras, 1976).

- `parityVec_bijective` - the `k`-step parity-vector map on `Fin (2^k)` is bijective (transferred from Part 1).
- `card_residues_with_oddSteps` - exactly `Nat.choose k c` residues below `2^k` have `c` odd steps.
- `affine_drop_implies_stopping` - if `3^(oddSteps k r) < 2^k` and `8^k ≤ n`, then `n` has finite stopping time.
- `contracting_parity_density_tendsto_one` - the proportion of contracting parity vectors tends to 1.
- `terras_density_theorem` - the set `{n | HasFiniteStoppingTime n}` has natural density 1.

**Part 4 - Stopping-time distribution (work in progress)** ([`Collatz/TerrasDistribution.lean`](Collatz/TerrasDistribution.lean)).
For each fixed `k`, the exact density of the numbers whose `k`-th iterate drops.

- `drop_iff_of_large` - past the threshold `8^k`, `T^[k] n < n` iff the residue mod `2^k` is contracting.
- `drop_density` - the set `{n | T^[k] n < n}` has natural density `contractingCount k / 2^k`.
- `drop_density_tendsto_one` - the per-`k` densities tend to 1 (already proved as `contracting_parity_density_tendsto_one`).

## Building

Requires Lean 4.36.0 and Mathlib `v4.36.0` (pinned in `lake-manifest.json` and `lean-toolchain`).

```bash
lake exe cache get   # fetch precompiled Mathlib oleans
lake env lean Collatz.lean
lake env lean Collatz/Terras.lean
lake env lean Collatz/TerrasDistribution.lean  # work in progress: sorry warnings, no errors
```

`Collatz.lean` and `Collatz/Terras.lean` check with no errors and no warnings. A full `lake build` (which is
what CI runs) additionally shows three benign module-system warnings on
`Collatz/Terras.lean`; the build still succeeds. The `#print axioms` commands at
the end of each file report the theorems' axiom dependencies.

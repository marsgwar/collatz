# Collatz

Classical Collatz results, formalized and machine-checked in Lean 4 with Mathlib.

Everything lives in [`Collatz.lean`](Collatz.lean). All theorems depend only on
the standard axioms `[propext, Classical.choice, Quot.sound]` - no `sorry`.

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

## Building

Requires Lean 4.36.0 and Mathlib `v4.36.0` (pinned in `lake-manifest.json` and `lean-toolchain`).

```bash
lake exe cache get   # fetch precompiled Mathlib oleans
lake env lean Collatz.lean
```

The file checks with no errors and no warnings. The `#print axioms` commands at the end of the file report each theorem's axiom dependencies.

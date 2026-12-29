> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# mo-518426-lean

Standalone zero-import Lean `4.37.1` formalization of structural results and the infinite Fibonacci family for the equal-displacement binomial equation `C(n, k) = C(n - t, k + t)` from MathOverflow 518426 (`google-deepmind/formal-conjectures#12792`).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Contents

- `MO518426.lean` (`414` lines, `18,629` bytes, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, `-DautoImplicit=false`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `SHA256SUMS.txt`

## Verified Theorems (`namespace Mathoverflow518426`)

- `fac_pos`: `0 < fac n` (`[propext]`)
- `choose_self`: `choose n n = 1` (std-3)
- `choose_mul_fac`: `choose n k * fac k * fac (n - k) = fac n` for `k <= n` (std-3)
- `eq_iff_ascProd`: exact ascending-product characterization of `choose n k = choose (n - t) (k + t)` (std-3)
- `strict_upper_bound`: every solution with `1 <= k`, `1 <= t`, `k + 2*t <= n` satisfies `k + 2*t < n` (std-3)
- `t1_eq_iff`: exact `t = 1` quadratic reduction (std-3)
- `cassini_even`: Cassini identity for even Fibonacci indices (std-3)
- `t1_fibonacci_family`: unconditional infinite family of `t = 1` solutions `n = fib(2m) * fib(2m+1)`, `k = fib(2m-1) * fib(2m) - 1` for all `m >= 2` (std-3)
- `no_sol_t2_to_t5_le_30`: kernel-decided proof of no solutions for `2 <= t <= 5` and `n <= 30` (`0` axioms)

Note on docstring: line 6 of `MO518426.lean` mentions `n <= 40` in the header comment, whereas the actual Lean theorem `no_sol_t2_to_t5_le_30` (lines 35 and 406) proves `n <= 30`. The file is kept byte-for-byte identical to the audited SHA256.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO518426.lean
shasum -a 256 -c SHA256SUMS.txt
```

All exported theorems depend only on subsets of `[propext, Classical.choice, Quot.sound]`.
The general `t >= 2` finiteness question from MathOverflow 518426 remains open.

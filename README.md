# Two-Sided Bounds for the 2D Centered Hardy–Littlewood Maximal Constant (`C_47`)

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) two-sided rational bounds on the optimal weak-type $(1, 1)$ constant $c_2$ of the 2D centered Hardy–Littlewood maximal operator over axis-parallel squares ([`teorth/optimizationproblems` entry `47a`](https://teorth.github.io/optimizationproblems/constants/47a.html)):

$$1.7080333 = \frac{17080333}{10000000} \le c_2 \le \frac{3588453}{1000000} = 3.588453.$$

## Contents

- [`lower-bound-lean/`](lower-bound-lean/) — Lower bound $c_2 \ge 17080333/10000000 = 1.7080333$ (`solution`, Comparator config `lower-bound-lean/comparator.json`).
- [`upper-bound-lean/`](upper-bound-lean/) — Upper bound $c_2 \le 3588453/1000000 = 3.588453$ (`solution`, Comparator config `upper-bound-lean/comparator.json`; supersedes the earlier $3589013/1000000 = 3.589013$ version at commit `1bfa22bab5b5`).

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) and [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, literature comparisons, proof architectures, modeling scope, and verification instructions.

## Building

```bash
cd lower-bound-lean && lake exe cache get && lake build
cd ../upper-bound-lean && lake exe cache get && lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

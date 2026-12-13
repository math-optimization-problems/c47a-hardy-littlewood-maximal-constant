# 2D Centered Hardy–Littlewood Maximal Constant (`C_47a`)

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalizations establishing unconditional two-sided bounds

$$1.7080333 = \frac{17080333}{10000000} \le C_{47a} \le \frac{3589013}{1000000} = 3.589013$$

for the optimal weak-type $(1, 1)$ constant of the 2D centered Hardy–Littlewood maximal operator over axis-parallel squares (constant `47a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/47a.html)), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $C_{47a} \ge 17080333/10000000 = 1.7080333$ | `solution` | `lower-bound-lean/comparator.json` |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{47a} \le 3589013/1000000 = 3.589013$ | `solution` | `upper-bound-lean/comparator.json` |

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) and [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, literature comparisons, proof architectures, and scope.

## Building

```bash
cd lower-bound-lean && lake build
cd ../upper-bound-lean && lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

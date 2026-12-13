# 2D Centered Hardy-Littlewood Maximal Constant Upper Bound (`C_47a`)

This directory contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization establishing the unconditional upper bound

$$
C_{47} \le \frac{3589013}{1000000} = 3.589013
$$

for the weak-type $(1, 1)$ constant of the centered Hardy-Littlewood maximal operator associated to axis-parallel squares in $\mathbb{R}^2$ (`teorth/optimizationproblems`, `constants/47a.md`, where `*` denotes an unrefereed candidate entry). Prior upper bounds include Yongxi Lin's registered Lean bound $3.879$ (`[Lin2026]`, `PALOMAR-2026-09-19-000002` v2, commit `8e1ee3d`), Lin's subsequent $\alpha = 6/5$ kernel ($< 3.616$ in a Lean development whose build passed while the Comparator check was incomplete, cited in `[Tom2026]` ref. [10], and $< 3.615749$ verified by interval arithmetic in `[Tom2026]` Sections 1 and 5), Tejasvi Singh Tomar's spline-plus-radial bound $\le 3.59123^*$ (`[Tom2026]`, Theorem 1.2, using $\alpha = 47/40$, $R = 33/20$, $h = 1/32$), Will Kirschenman's rescaled bound $< 3.590869^*$ (`[Kir2026]`), and Ricardo Pinho's re-optimized bound $\le 1149/320 = 3.590625^*$ (`[Pinho2026c]`). Adapting Lin's partial-balayage comparison principle and the truncated radial power plus cubic B-spline kernel constructed and verified by Tomar within Lin's kernel family ($\alpha = 47/40$, $R = 33/20$), this formalization refines the spline grid to $h = 1/64$ and certifies all pointwise and integral inequalities inside Lean 4.36.0.

## Main Result

The target theorem `solution : C47aHardyLittlewoodUB.TargetStatement` is stated in `Challenge.lean` directly over Mathlib Lebesgue measure on $\mathbb{R} \times \mathbb{R}$, proved in `Solution.lean` without importing `Challenge.lean`, and audited via `comparator.json` and `AxiomAudit.lean` under only the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` without `native_decide`.

## Proof Architecture

1. **Definitions (`HardyLittlewoodMaximalUB.MaximalDefs`)**: Mirrors `Challenge.lean` (`closedSquare`, `M2`, `IsWeakType11Const`, `C_47`, `TargetStatement`).
2. **Balayage Potential Theory (`BalayageBarrier`, `BalayageHeat`, `BalayageOperators`, `BalayageEnergy`, `BalayageConvergence`, `BalayageLimit`)**: Reduces weak-type $(1, 1)$ admissibility of $c$ to four pointwise and integral inequalities on an explicit radial/diamond kernel `kCand`.
3. **Certified Rational Kernel Inequalities (`KernelCert*`, `OperatorCert`, `NonnegCert`, `MassCert`, `ObstacleCert`)**: Verifies pointwise operator nonnegativity (`OperatorCert`, 16 shards), nonnegativity away from the origin (`NonnegCert`), and the unit-diamond obstacle barrier $\ge 1$ away from the origin (`ObstacleCert`) via sharded exact rational Bernstein subdivision certificates (the single-point exception at the origin has Lebesgue measure zero and does not affect the almost-everywhere weak-type $(1, 1)$ comparison proof), while `MassCert` verifies the $L^1$ mass bound $< 2 \cdot 3589013 / 1000000$ by explicit integration of the radial and spline terms, a certified rational upper bound on $R^{33/40}$, and strict integer comparison.
4. **Assembly and Audit (`Solution`, `AxiomAudit`)**: Combines the four kernel certificates with `weakType11_of_kCand_certs` to prove `TargetStatement`.

## Scope and Limitations

The proof unconditionally certifies $C_{47} \le 3589013 / 1000000$ in Lean 4.36.0; it does not formalize lower bounds or other convex bodies.

## Building and Checking

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

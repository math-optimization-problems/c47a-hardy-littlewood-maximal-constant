# Lower Bound `C_47a >= 17080333/10000000 = 1.7080333` for the 2D Centered Hardy–Littlewood Maximal Constant

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing the unconditional rational lower bound

$$C_{47a} := c_2 \ge \frac{17080333}{10000000} = 1.7080333$$

for the optimal weak-type $(1, 1)$ constant of the 2D centered Hardy–Littlewood maximal operator associated to axis-parallel squares (constant `47a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/47a.html)), verified using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Comparison with Prior Literature

For $f \in L^1(\mathbb{R}^2)$, $M_2 f(x) := \sup_{r > 0} (4r^2)^{-1} \int_{Q(x,r)} |f(y)|\,dy$ where $Q(x,r) = [x_1-r, x_1+r] \times [x_2-r, x_2+r]$, and $c_2 = C_{47a}$ (denoted `C_47` in Lean) is the smallest constant with $\alpha |\{M_2 f \ge \alpha\}| \le c_2 \|f\|_1$:

- **Aldaz (2000, 2011)** ([doi:10.1023/A:1022497305532](https://doi.org/10.1023/A:1022497305532), [doi:10.4007/annals.2011.173.2.10](https://doi.org/10.4007/annals.2011.173.2.10)) proved $c_2 \ge 3/4 - \sqrt{2}/4 + \sqrt{6}/2 \approx 1.62119$ and $c_d \to \infty$; **Melas (2003)** ([doi:10.4007/annals.2003.157.647](https://doi.org/10.4007/annals.2003.157.647)) determined $c_1 = (11 + \sqrt{61})/12$.
- **Lin (2026)** (`[Lin2026]`, [`PALOMAR-2026-09-19-000002 v2`](https://palomar-registry.org/entry?id=PALOMAR-2026-09-19-000002&version=2)) introduced the periodic weighted-lattice and truncation-and-smearing lower-bound framework ($c_2 \ge 1.6855$).
- **Subsequent periodic-atom refinements** on `constants/47a.md` (an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`): **Abi-Farah (2026)** (`[AF2026]`, $1.686386$), **Tomar (2026)** (`[Tom2026]`, [doi:10.5281/zenodo.23716077](https://doi.org/10.5281/zenodo.23716077), $1.7027237335$), `[C47r2]` ($1.70311$), `[SCIEL2026]` ($1.70321^*$), `[Pinho2026b]` ($1.70559^*$), **Röhrig (2026)** (`[R2026d]`, $> 1.7061645^*$), **Weill (2026)** (`[Wei2026]`, $> 1.7069150840375^*$), **Pinho (2026)** (`[Pinho2026d]`, $> 1.7070088508278^*$), **Feng (2026)** (`[Feng2026c]`, $> 1.70700905654208317^*$), and **Sparks (2026)** (`[Sparks2026c47]`, $> 1.70700905654228802^*$). Known upper bounds are about $3.59$.

Adapting the periodic weighted-lattice and box-smearing $K \times K$ tiling methodology of Lin (2026), this formalization scales the periodic point-mass cloud from $3{,}537$ to $7{,}205$ strictly interior atoms—closing remaining coverage gaps in the fundamental cell with $22{,}471$ strict witness squares and $50{,}137$ coalesced disjoint covered rectangles—and proves $C_{47a} \ge 17080333 / 10000000 = 1.7080333$ in Lean 4.36.0.

## Main Result & Proof Architecture

The formal proof spans 25 `.lean` files (`Solution.lean` proves `solution : C47aHardyLittlewood.TargetStatement` without importing `Challenge.lean`):

1. `C47aHardyLittlewood.weakType11_ge_17080333_10000000`: Every admissible weak-type $(1, 1)$ constant $c$ for `M2` on $L^1(\mathbb{R}^2)$ satisfies $17080333 / 10000000 \le c$.
2. `C47aHardyLittlewood.c47_ge_17080333_10000000`: $17080333 / 10000000 \le C_{47}$, with nonemptiness of `{c | IsWeakType11Const c}` proved explicitly via Vitali covering (`isWeakType11Const_16`).

Module structure:

- `HardyLittlewoodMaximal/MaximalDefs.lean`: Verbatim mirror of canonical definitions from `Challenge.lean`.
- `HardyLittlewoodMaximal/GridGeometryCore.lean`: Mathlib-free exact integer verification core (`12 × 12 × 8` Cartesian `AtomGrid`, flat 4-level `WitAtlas`, bottom-up disjoint-rectangle coalescing stack `RectAccum` / `RectTile`).
- `HardyLittlewoodMaximal/AtomGridWest.lean`, `AtomGridEast.lean`, `AtomMeasure.lean`: `7,205` strictly interior fundamental-cell atoms (`Px = 327041080604864`, `Py = 273152870238005`, scale `10¹⁴`, total mass `522885210488651`).
- `HardyLittlewoodMaximal/WitnessAtlas0`–`5.lean`, `WitnessAtlas.lean`: `22,471` verified strict 42-cell witness squares (`4 r² < SCALE * periodicMass`).
- `HardyLittlewoodMaximal/CoverOct0`–`7.lean`, `AreaCover.lean`: `50,137` pairwise-disjoint covered rectangles coalescing to integer covered area `89310538663919276271455281232` (periodic ratio $> 1.7080333005 > 17080333/10000000$).
- `HardyLittlewoodMaximal/PeriodicTilingBridge.lean`: Vitali covering bound `IsWeakType11Const 16`, uniform box-smeared $L^1(\mathbb{R}^2)$ test functions, measure-monotonicity of the coalescing rectangle stack, and periodic $K \times K$ tiling limit as $K \to \infty$.
- `AxiomAudit.lean`: Prints axioms for principal theorems (`[propext, Classical.choice, Quot.sound]` only).

### Arithmetic and Tactics

All `7,205` atom checks, `22,471` strict witness squares, and `50,137` disjoint covered rectangles across `WitnessAtlas0`–`5` and `CoverOct0`–`7` are verified inside the Lean 4.36.0 kernel using `decide +kernel` and `decide` (without `native_decide`); measure-theoretic, Vitali-covering, and tiling-limit proofs use `simp`, `positivity`, `linarith`, `omega`, `nlinarith`, `ring`, `field_simp`, and `norm_num`.

## Scope & Limitations

- All definitions, finite integer certificates, Vitali covering nonemptiness, box-smeared $L^1(\mathbb{R}^2)$ integration, disjoint-rectangle volume additivity, and the $K \to \infty$ periodic tiling limit are verified inside Lean 4.36.0 under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Offline numerical search for the 7,205-atom periodic distribution and witness rectangles lies outside Lean; every geometric and analytic condition entering the proof is verified inside Lean 4.36.0.
- The lower bound $C_{47a} \ge 1.7080333$ remains well below known upper bounds (about $3.59$) and does not determine the exact value of $c_2$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

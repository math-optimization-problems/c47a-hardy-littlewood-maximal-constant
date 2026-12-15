# A Lower Bound for the 2D Centered Hardy–Littlewood Maximal Constant

We prove in Lean 4 that the optimal weak-type $(1, 1)$ constant $c_2$ of the 2D centered Hardy–Littlewood maximal operator over axis-parallel squares (constant `47a`, denoted `C_47` in Lean and in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/47a.html)) satisfies

$$c_2 \ge \frac{17080333}{10000000} = 1.7080333.$$

## Background and Prior Bounds

For $f \in L^1(\mathbb{R}^2)$, let $M_2 f(x) := \sup_{r > 0} (4r^2)^{-1} \int_{Q(x,r)} |f(y)|\,dy$ where $Q(x,r) = [x_1-r, x_1+r] \times [x_2-r, x_2+r]$, and let $c_2 = \inf\{c \ge 0 : \alpha |\{M_2 f \ge \alpha\}| \le c \|f\|_1\ \forall f \in L^1(\mathbb{R}^2), \alpha > 0\}$.

Prior bounds on $c_2$ (snapshot as of 2026-12-15; on `teorth/optimizationproblems`, an asterisk `*` indicates limited independent verification under the tracker's conventions, and this formalization is likewise unreviewed):

- **J. M. Aldaz (2000, 2011)** ([doi:10.1023/a:1022497305532](https://doi.org/10.1023/a:1022497305532), [doi:10.4007/annals.2011.173.2.10](https://doi.org/10.4007/annals.2011.173.2.10)): proved $c_2 \ge 3/4 - \sqrt{2}/4 + \sqrt{6}/2 \approx 1.62119$ (Proposition 1.4) and $c_d \to \infty$ as $d \to \infty$. In dimension 1, **A. D. Melas (2003)** ([doi:10.4007/annals.2003.157.647](https://doi.org/10.4007/annals.2003.157.647)) determined $c_1 = (11 + \sqrt{61})/12$.
- **Y. Lin (2026)** ([`PALOMAR-2026-09-19-000002 v2`](https://palomar-registry.org/entry?id=PALOMAR-2026-09-19-000002&version=2)): introduced the periodic weighted-lattice and truncation-and-smearing framework, proving $c_2 \ge 1.6855$ (and upper bound $3.879$).
- **T. S. Tomar (2026)** ([doi:10.5281/zenodo.23716077](https://doi.org/10.5281/zenodo.23716077)): $c_2 \ge 1.7027237335$.
- **Subsequent periodic-atom candidate bounds on `constants/47a.md`**: **C. Weill (2026)** ($> 1.7069150840375^*$, 3,537-atom measure), **R. Pinho (2026)** ($> 1.7070088508278^*$), **K. Feng (2026)** ($> 1.70700905654208317^*$), **Z. Sparks (2026)** ($> 1.70700905654228802^*$), and **M. Kawane (2026)** ([doi:10.5281/zenodo.25139858](https://doi.org/10.5281/zenodo.25139858), $> 1.707175791470^*$). Intermediate entries (including `1.7032090736*`) and recent candidate upper bounds (around $3.59^*$, versus Lin's registered upper bound $3.879$) are listed on [`constants/47a.md`](https://teorth.github.io/optimizationproblems/constants/47a.html).

Adapting Lin's periodic weighted-lattice and box-smearing $K \times K$ tiling framework, this formalization certifies a 7,205-atom periodic measure with 22,471 box-and-radius witnesses (each checked against a $6 \times 7$ window of periodic cells) and 50,137 pairwise-disjoint covered rectangles, certifying a covered area of approximately $99.97574\%$ of the fundamental cell.

## Proof Architecture

The package contains 25 `.lean` files; the proof uses 23 modules (excluding `Challenge.lean` and `AxiomAudit.lean`). `Solution.lean` proves `solution : C47aHardyLittlewood.TargetStatement` without importing `Challenge.lean`:

1. `C47aHardyLittlewood.weakType11_ge_17080333_10000000`: every admissible weak-type $(1, 1)$ constant $c$ for `M2` on $L^1(\mathbb{R}^2)$ satisfies $17080333 / 10000000 \le c$.
2. `C47aHardyLittlewood.c47_ge_17080333_10000000`: $17080333 / 10000000 \le C_{47}$, with nonemptiness of `{c | IsWeakType11Const c}` proved via Vitali covering (`isWeakType11Const_16`).

For any integer $K \ge 10$, smearing the $K \times K$ periodic tiling of the 7,205 atoms onto uniform boxes of radius $\varepsilon = 1 / (32 S^2 R_{\max})$ (where $S = 10^{14}$ and $R_{\max} = 3 \times 10^{14}$) produces an integrable test function whose level set $\{M_2 f \ge 1\}$ contains the 50,137 certified disjoint rectangles inside each of the $(K - 6)(K - 7)$ counted interior period cells, so it intersects each counted interior cell in an area of at least $A / S^2$, yielding

$$(K - 6)(K - 7)\frac{A}{S^2} \le c K^2 \frac{M}{S}, \qquad c \ge \left(1 - \frac{6}{K}\right)\left(1 - \frac{7}{K}\right)\frac{A}{SM},$$

and letting $K \to \infty$ gives $c \ge A / (S M)$.

Module overview:

- `HardyLittlewoodMaximal/MaximalDefs.lean`: definitions identical to `Challenge.lean` (docstrings omitted).
- `HardyLittlewoodMaximal/GridGeometryCore.lean`: natural-number checkers for atom masses, witness inequalities, and disjoint rectangle merges.
- `HardyLittlewoodMaximal/AtomGridWest.lean`, `AtomGridEast.lean`, `AtomMeasure.lean`: 7,205 strictly interior fundamental-cell atoms ($P_x = 327041080604864$, $P_y = 273152870238005$, $S = 10^{14}$, total mass $M = 522885210488651$).
- `HardyLittlewoodMaximal/WitnessAtlas0`–`5.lean`, `WitnessAtlas.lean`: 22,471 distinct box-and-radius witnesses (padded to 22,528 slots with 57 unused duplicates of witness 0), each verified against a $6 \times 7$ periodic cell window ($4 r^2 < S \cdot \text{periodicMass}$).
- `HardyLittlewoodMaximal/CoverOct0`–`7.lean`, `AreaCover.lean`: 50,137 pairwise-disjoint covered rectangles summing to integer area $A = 89310538663919276271455281232$. The periodic ratio is $A / (S M) \approx 1.7080333670263$; Lean certifies the shorter rational lower bound $17080333 / 10000000 = 1.7080333$.
- `HardyLittlewoodMaximal/PeriodicTilingBridge.lean`: Vitali covering bound `IsWeakType11Const 16`, box-smeared $L^1(\mathbb{R}^2)$ test functions, volume lower bound from the merged disjoint rectangles, and the $K \to \infty$ tiling limit.
- `AxiomAudit.lean`: prints the axioms of `solution` (run via `lake build AxiomAudit`).

Finite certificate checks use `decide` and `decide +kernel`; no `native_decide` is used.

## Scope & Limitations

- `Solution.lean` and its 22 transitively imported proof modules contain no `sorry` or `native_decide`. The main theorem `solution` uses only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` contains the single intentional Comparator `sorry` placeholder (one expected warning during default build).
- The numerical search for the 7,205-atom distribution and witnesses was performed outside Lean (search scripts are not included); Lean verifies the resulting finite certificate and analytic tiling bridge.
- `IsWeakType11Const` uses non-strict level sets $\{M_2 f \ge \alpha\}$, which yields the same optimal constant as the strict formulation $\{M_2 f > \alpha\}$ by a standard limit argument (not formalized here). The proof establishes $17080333/10000000 \le C_{47}$ and nonemptiness of admissible constants, without separately exporting `IsWeakType11Const C_47`.
- The exact value of $c_2$ remains open.

## Building & Verification

Toolchain: Lean 4.36.0 with Mathlib v4.36.0.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

`SHA256SUMS.txt` covers the 32 files in `lower-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

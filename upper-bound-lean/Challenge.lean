module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.CompletePartialOrder

/-!
# Palomar Challenge: 2D Centered Hardy–Littlewood Maximal Constant `C_47 ≤ 3588453/1000000`

Exact canonical definition matching `teorth/optimizationproblems` `constants/47a.md`:
- For `x : ℝ × ℝ` and `r > 0`, `closedSquare x r` is the closed `ℓ_∞` ball `[x.1 - r, x.1 + r] ×
  [x.2 - r, x.2 + r]` of sidelength `2r` and 2D Lebesgue measure `4r²`.
- `M2 f x := ⨆ r > 0, (volume (closedSquare x r))⁻¹ * ∫⁻ y in closedSquare x r, ENNReal.ofReal |f y|`
  is the centered Hardy–Littlewood maximal operator associated to axis-parallel squares in `ℝ²`.
- `IsWeakType11Const c` asserts `0 ≤ c` and the weak-type `(1, 1)` inequality
  `α * |{x ∈ ℝ² : M2 f x ≥ α}| ≤ c * ‖f‖₁` for all `f ∈ L¹(ℝ²)` and `α > 0`.
- `C_47 := sInf {c : ℝ | IsWeakType11Const c}` is the optimal weak-type `(1, 1)` constant `c₂`.

Target statement (`TargetStatement`):
1. `IsWeakType11Const (3588453 / 1000000)`.
2. `C_47 ≤ 3588453 / 1000000` (`= 3.588453`).
-/

@[expose] public section

open MeasureTheory

namespace C47aHardyLittlewoodUB

/-- The closed `ℓ_∞` ball (axis-parallel square) centered at `x : ℝ × ℝ` with radius `r`. -/
def closedSquare (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (x.1 - r) (x.1 + r) ×ˢ Set.Icc (x.2 - r) (x.2 + r)

/-- Centered 2D Hardy–Littlewood maximal operator associated to axis-parallel squares. -/
noncomputable def M2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ENNReal :=
  ⨆ r : {r : ℝ // 0 < r},
    (volume (closedSquare x r.1))⁻¹ *
      ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |f y|

/-- Admissibility of a weak-type `(1, 1)` constant `c` for `M2` on `L¹(ℝ²)`. -/
def IsWeakType11Const (c : ℝ) : Prop :=
  0 ≤ c ∧
  ∀ (f : ℝ × ℝ → ℝ), Integrable f volume → ∀ α : ℝ, 0 < α →
    ENNReal.ofReal α * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} ≤
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal |f y|

/-- The optimal 2D centered Hardy–Littlewood maximal constant `C_47 := c₂`. -/
noncomputable def C_47 : ℝ := sInf {c : ℝ | IsWeakType11Const c}

/-- Target statement: `3588453 / 1000000` is an admissible weak-type `(1, 1)` constant, and
`C_47 ≤ 3588453 / 1000000`. -/
abbrev TargetStatement : Prop :=
  IsWeakType11Const ((3588453 : ℝ) / 1000000) ∧
  C_47 ≤ (3588453 : ℝ) / 1000000

end C47aHardyLittlewoodUB

/-- Principal Palomar challenge theorem for `C_47 ≤ 3588453 / 1000000 = 3.588453`. -/
theorem solution : C47aHardyLittlewoodUB.TargetStatement := by sorry

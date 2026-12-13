module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.CompletePartialOrder


@[expose] public section

open MeasureTheory

namespace C47aHardyLittlewood

def closedSquare (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (x.1 - r) (x.1 + r) ×ˢ Set.Icc (x.2 - r) (x.2 + r)

noncomputable def M2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ENNReal :=
  ⨆ r : {r : ℝ // 0 < r},
    (volume (closedSquare x r.1))⁻¹ *
      ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |f y|

def IsWeakType11Const (c : ℝ) : Prop :=
  0 ≤ c ∧
  ∀ (f : ℝ × ℝ → ℝ), Integrable f volume → ∀ α : ℝ, 0 < α →
    ENNReal.ofReal α * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} ≤
      ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal |f y|

noncomputable def C_47 : ℝ := sInf {c : ℝ | IsWeakType11Const c}

abbrev TargetStatement : Prop :=
  (∀ c : ℝ, IsWeakType11Const c → (17080333 : ℝ) / 10000000 ≤ c) ∧
  (17080333 : ℝ) / 10000000 ≤ C_47

end C47aHardyLittlewood

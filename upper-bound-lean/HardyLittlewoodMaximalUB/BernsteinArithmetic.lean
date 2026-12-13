module

public import HardyLittlewoodMaximalUB.SplineCoefficients
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public section

namespace C47aHardyLittlewoodUB

def rootScale : Nat := 100000000
def rRootNum : Nat := 101259808

theorem rRoot_upper_valid :
    33 * (rootScale ^ 40) ≤ 20 * (rRootNum ^ 40) := by decide

theorem c3_mass_bound_rat :
    (cRadNum * 47 * (rRootNum ^ 33) * 8192 +
      sumCanonWeighted * 33 * (rootScale ^ 33)) * boundDen <
    boundNum * coeffDen * 33 * (rootScale ^ 33) * 8192 := by
  have hsum := sumCanonWeighted_eq
  rw [hsum]
  decide

lemma rpow_div40_le_of_le_pow40 {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (p : ℕ)
    (hle : x ≤ q ^ (40 : ℕ)) :
    x ^ ((p : ℝ) / 40) ≤ q ^ p := by
  have hp40 : (0 : ℝ) ≤ (p : ℝ) / 40 := by positivity
  calc
    x ^ ((p : ℝ) / 40) ≤ (q ^ (40 : ℕ)) ^ ((p : ℝ) / 40) :=
      Real.rpow_le_rpow hx hle hp40
    _ = (q ^ (40 : ℝ)) ^ ((p : ℝ) / 40) := by rw [← Real.rpow_natCast q 40]; norm_num
    _ = q ^ ((40 : ℝ) * ((p : ℝ) / 40)) := by rw [← Real.rpow_mul hq]
    _ = q ^ (p : ℝ) := by congr 1; ring
    _ = q ^ p := Real.rpow_natCast q p

lemma pow_le_rpow_div40_of_pow40_le {x q : ℝ} (hq : 0 ≤ q) (p : ℕ)
    (hle : q ^ (40 : ℕ) ≤ x) :
    q ^ p ≤ x ^ ((p : ℝ) / 40) := by
  have hq40 : 0 ≤ q ^ (40 : ℕ) := pow_nonneg hq 40
  have hp40 : (0 : ℝ) ≤ (p : ℝ) / 40 := by positivity
  calc
    q ^ p = q ^ (p : ℝ) := (Real.rpow_natCast q p).symm
    _ = q ^ ((40 : ℝ) * ((p : ℝ) / 40)) := by congr 1; ring
    _ = (q ^ (40 : ℝ)) ^ ((p : ℝ) / 40) := by rw [Real.rpow_mul hq]
    _ = (q ^ (40 : ℕ)) ^ ((p : ℝ) / 40) := by rw [← Real.rpow_natCast q 40]; norm_num
    _ ≤ x ^ ((p : ℝ) / 40) := Real.rpow_le_rpow hq40 hle hp40

def bernsteinBasis3 (k : Fin 4) (s : ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => (1 - s) ^ 3
  | ⟨1, _⟩ => 3 * s * (1 - s) ^ 2
  | ⟨2, _⟩ => 3 * s ^ 2 * (1 - s)
  | ⟨3, _⟩ => s ^ 3

lemma bernsteinBasis3_nonneg (k : Fin 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ bernsteinBasis3 k s := by
  fin_cases k <;> simp only [bernsteinBasis3]
  · exact pow_nonneg (sub_nonneg.mpr hs1) 3
  · exact mul_nonneg (mul_nonneg (by norm_num) hs0) (sq_nonneg (1 - s))
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (sub_nonneg.mpr hs1)
  · exact pow_nonneg hs0 3

lemma bernsteinBasis3_sum (s : ℝ) :
    bernsteinBasis3 0 s + bernsteinBasis3 1 s + bernsteinBasis3 2 s + bernsteinBasis3 3 s = 1 := by
  simp only [bernsteinBasis3]
  ring

noncomputable def cubicBSplinePiece (m : Fin 4) (t : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => (1 - t) ^ 3 / 6
  | ⟨1, _⟩ => (4 - 6 * t ^ 2 + 3 * t ^ 3) / 6
  | ⟨2, _⟩ => (1 + 3 * t + 3 * t ^ 2 - 3 * t ^ 3) / 6
  | ⟨3, _⟩ => t ^ 3 / 6

lemma cubicBSplinePiece_nonneg (m : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ cubicBSplinePiece m t := by
  fin_cases m <;> simp only [cubicBSplinePiece]
  · exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht1) 3) (by norm_num)
  · nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  · nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  · exact div_nonneg (pow_nonneg ht0 3) (by norm_num)

def cubicSplineBezControlsScaled (m : Nat) (l h D : Int) : Int × Int × Int × Int :=
  let w := h - l
  let c0 : Int :=
    match m with
    | 0 => (D - l) ^ 3
    | 1 => 4 * D ^ 3 - 6 * l * l * D + 3 * l ^ 3
    | 2 => D ^ 3 + 3 * l * D ^ 2 + 3 * l * l * D - 3 * l ^ 3
    | _ => l ^ 3
  let c1 : Int :=
    match m with
    | 0 => -3 * (D - l) ^ 2 * w
    | 1 => (-12 * l * D + 9 * l * l) * w
    | 2 => (3 * D ^ 2 + 6 * l * D - 9 * l * l) * w
    | _ => 3 * l * l * w
  let c2 : Int :=
    match m with
    | 0 => 3 * (D - l) * w * w
    | 1 => (-6 * D + 9 * l) * w * w
    | 2 => (3 * D - 9 * l) * w * w
    | _ => 3 * l * w * w
  let c3 : Int :=
    match m with
    | 0 => -w ^ 3
    | 1 => 3 * w ^ 3
    | 2 => -3 * w ^ 3
    | _ => w ^ 3
  (3 * c0, 3 * c0 + c1, 3 * c0 + 2 * c1 + c2, 3 * (c0 + c1 + c2 + c3))

end C47aHardyLittlewoodUB

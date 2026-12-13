module

public import HardyLittlewoodMaximalUB.OperatorSplineSound
public import HardyLittlewoodMaximalUB.OperatorRadTable
public import HardyLittlewoodMaximalUB.OperatorTailTable
public import HardyLittlewoodMaximalUB.OperatorExtTable


@[expose] public section

namespace C47aHardyLittlewoodUB

abbrev NetRowIv := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
abbrev Net4Iv := NetRowIv × NetRowIv × NetRowIv × NetRowIv

def netRowGet (r : NetRowIv) (l : Fin 4) : ℤ × ℤ :=
  match l.1 with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | _ => r.2.2.2

def net4Get (M : Net4Iv) (k l : Fin 4) : ℤ × ℤ :=
  match k.1 with
  | 0 => netRowGet M.1 l
  | 1 => netRowGet M.2.1 l
  | 2 => netRowGet M.2.2.1 l
  | _ => netRowGet M.2.2.2 l

def mkNet4Iv (f : Fin 4 → Fin 4 → ℤ × ℤ) : Net4Iv :=
  ((f 0 0, f 0 1, f 0 2, f 0 3),
   (f 1 0, f 1 1, f 1 2, f 1 3),
   (f 2 0, f 2 1, f 2 2, f 2 3),
   (f 3 0, f 3 1, f 3 2, f 3 3))

lemma net4Get_mkNet4Iv (f : Fin 4 → Fin 4 → ℤ × ℤ) (k l : Fin 4) :
    net4Get (mkNet4Iv f) k l = f k l := by
  fin_cases k <;> fin_cases l <;> rfl

private lemma m11Weight_eq (k : Fin 4) (s : ℝ) :
    3 * s ^ (k : ℕ) = ∑ a : Fin 4, (m11Weight k a : ℝ) * bernsteinBasis3 a ((s + 1) / 2) := by
  fin_cases k <;>
    simp only [Fin.sum_univ_four, m11Weight, bernsteinBasis3,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat] <;>
    ring

def bernCenteredCtrl (M : Net4Iv) (a b : Fin 4) : ℤ :=
  sum4 fun k => sum4 fun l =>
    let w := m11Weight k a * m11Weight l b
    let iv := net4Get M k l
    w * (if w ≥ 0 then iv.1 else iv.2)

def colMin4 (p0 p1 n1 p2 n2 p3 n3 : ℤ) : ℤ :=
  let c0 := 3 * (p0 - n1 + p2 - n3)
  let c1 := 3 * (p0 + p3) - n1 - n2
  let c2 := 3 * (p0 - n3) + p1 - n2
  let c3 := 3 * (p0 + p1 + p2 + p3)
  min (min c0 c1) (min c2 c3)

def rowPos0 (r : NetRowIv) : ℤ := 3 * (r.1.1 - r.2.1.2 + r.2.2.1.1 - r.2.2.2.2)
def rowNeg0 (r : NetRowIv) : ℤ := 3 * (r.1.2 - r.2.1.1 + r.2.2.1.2 - r.2.2.2.1)
def rowPos1 (r : NetRowIv) : ℤ := 3 * (r.1.1 + r.2.2.2.1) - r.2.1.2 - r.2.2.1.2
def rowNeg1 (r : NetRowIv) : ℤ := 3 * (r.1.2 + r.2.2.2.2) - r.2.1.1 - r.2.2.1.1
def rowPos2 (r : NetRowIv) : ℤ := 3 * (r.1.1 - r.2.2.2.2) + r.2.1.1 - r.2.2.1.2
def rowNeg2 (r : NetRowIv) : ℤ := 3 * (r.1.2 - r.2.2.2.1) + r.2.1.2 - r.2.2.1.1
def rowPos3 (r : NetRowIv) : ℤ := 3 * (r.1.1 + r.2.1.1 + r.2.2.1.1 + r.2.2.2.1)
def rowNeg3 (r : NetRowIv) : ℤ := 3 * (r.1.2 + r.2.1.2 + r.2.2.1.2 + r.2.2.2.2)

def bernCenteredMin9Int (M : Net4Iv) : ℤ :=
  let b0 := colMin4 (rowPos0 M.1) (rowPos0 M.2.1) (rowNeg0 M.2.1)
    (rowPos0 M.2.2.1) (rowNeg0 M.2.2.1) (rowPos0 M.2.2.2) (rowNeg0 M.2.2.2)
  let b1 := colMin4 (rowPos1 M.1) (rowPos1 M.2.1) (rowNeg1 M.2.1)
    (rowPos1 M.2.2.1) (rowNeg1 M.2.2.1) (rowPos1 M.2.2.2) (rowNeg1 M.2.2.2)
  let b2 := colMin4 (rowPos2 M.1) (rowPos2 M.2.1) (rowNeg2 M.2.1)
    (rowPos2 M.2.2.1) (rowNeg2 M.2.2.1) (rowPos2 M.2.2.2) (rowNeg2 M.2.2.2)
  let b3 := colMin4 (rowPos3 M.1) (rowPos3 M.2.1) (rowNeg3 M.2.1)
    (rowPos3 M.2.2.1) (rowNeg3 M.2.2.1) (rowPos3 M.2.2.2) (rowNeg3 M.2.2.2)
  min (min b0 b1) (min b2 b3)

private lemma row_bern_eq (r : NetRowIv) (b : Fin 4) :
    (∀ w : ℤ, w = 1 ∨ w = 3 →
      w * (match b.1 with | 0 => rowPos0 r | 1 => rowPos1 r | 2 => rowPos2 r | _ => rowPos3 r) =
        sum4 fun l => let u := w * m11Weight l b; u * (if u ≥ 0 then (netRowGet r l).1 else (netRowGet r l).2)) ∧
    (∀ w : ℤ, w = -1 ∨ w = -3 →
      w * (match b.1 with | 0 => rowNeg0 r | 1 => rowNeg1 r | 2 => rowNeg2 r | _ => rowNeg3 r) =
        sum4 fun l => let u := w * m11Weight l b; u * (if u ≥ 0 then (netRowGet r l).1 else (netRowGet r l).2)) := by
  constructor <;> intro w hw <;> rcases hw with rfl | rfl <;> fin_cases b <;>
    simp only [rowPos0, rowPos1, rowPos2, rowPos3, rowNeg0, rowNeg1, rowNeg2, rowNeg3,
      sum4, netRowGet, m11Weight, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] <;>
    norm_num <;> ring

lemma bernCenteredMin9Int_le (M : Net4Iv) (a b : Fin 4) :
    bernCenteredMin9Int M ≤ bernCenteredCtrl M a b := by
  have hcol : ∀ p0 p1 n1 p2 n2 p3 n3 : ℤ,
      colMin4 p0 p1 n1 p2 n2 p3 n3 ≤ 3 * (p0 - n1 + p2 - n3) ∧
      colMin4 p0 p1 n1 p2 n2 p3 n3 ≤ 3 * (p0 + p3) - n1 - n2 ∧
      colMin4 p0 p1 n1 p2 n2 p3 n3 ≤ 3 * (p0 - n3) + p1 - n2 ∧
      colMin4 p0 p1 n1 p2 n2 p3 n3 ≤ 3 * (p0 + p1 + p2 + p3) := fun _ _ _ _ _ _ _ =>
    ⟨le_trans (min_le_left _ _) (min_le_left _ _),
     le_trans (min_le_left _ _) (min_le_right _ _),
     le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hrow : ∀ r : NetRowIv,
      (∀ w : ℤ, w = 1 ∨ w = 3 →
        w * (match b.1 with | 0 => rowPos0 r | 1 => rowPos1 r | 2 => rowPos2 r | _ => rowPos3 r) =
          sum4 fun l => let u := w * m11Weight l b; u * (if u ≥ 0 then (netRowGet r l).1 else (netRowGet r l).2)) ∧
      (∀ w : ℤ, w = -1 ∨ w = -3 →
        w * (match b.1 with | 0 => rowNeg0 r | 1 => rowNeg1 r | 2 => rowNeg2 r | _ => rowNeg3 r) =
          sum4 fun l => let u := w * m11Weight l b; u * (if u ≥ 0 then (netRowGet r l).1 else (netRowGet r l).2)) :=
    fun r => row_bern_eq r b
  have hcm : bernCenteredMin9Int M ≤
      colMin4
        (match b.1 with | 0 => rowPos0 M.1 | 1 => rowPos1 M.1 | 2 => rowPos2 M.1 | _ => rowPos3 M.1)
        (match b.1 with | 0 => rowPos0 M.2.1 | 1 => rowPos1 M.2.1 | 2 => rowPos2 M.2.1 | _ => rowPos3 M.2.1)
        (match b.1 with | 0 => rowNeg0 M.2.1 | 1 => rowNeg1 M.2.1 | 2 => rowNeg2 M.2.1 | _ => rowNeg3 M.2.1)
        (match b.1 with | 0 => rowPos0 M.2.2.1 | 1 => rowPos1 M.2.2.1 | 2 => rowPos2 M.2.2.1 | _ => rowPos3 M.2.2.1)
        (match b.1 with | 0 => rowNeg0 M.2.2.1 | 1 => rowNeg1 M.2.2.1 | 2 => rowNeg2 M.2.2.1 | _ => rowNeg3 M.2.2.1)
        (match b.1 with | 0 => rowPos0 M.2.2.2 | 1 => rowPos1 M.2.2.2 | 2 => rowPos2 M.2.2.2 | _ => rowPos3 M.2.2.2)
        (match b.1 with | 0 => rowNeg0 M.2.2.2 | 1 => rowNeg1 M.2.2.2 | 2 => rowNeg2 M.2.2.2 | _ => rowNeg3 M.2.2.2) := by
    unfold bernCenteredMin9Int
    fin_cases b
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hc := hcol
    (match b.1 with | 0 => rowPos0 M.1 | 1 => rowPos1 M.1 | 2 => rowPos2 M.1 | _ => rowPos3 M.1)
    (match b.1 with | 0 => rowPos0 M.2.1 | 1 => rowPos1 M.2.1 | 2 => rowPos2 M.2.1 | _ => rowPos3 M.2.1)
    (match b.1 with | 0 => rowNeg0 M.2.1 | 1 => rowNeg1 M.2.1 | 2 => rowNeg2 M.2.1 | _ => rowNeg3 M.2.1)
    (match b.1 with | 0 => rowPos0 M.2.2.1 | 1 => rowPos1 M.2.2.1 | 2 => rowPos2 M.2.2.1 | _ => rowPos3 M.2.2.1)
    (match b.1 with | 0 => rowNeg0 M.2.2.1 | 1 => rowNeg1 M.2.2.1 | 2 => rowNeg2 M.2.2.1 | _ => rowNeg3 M.2.2.1)
    (match b.1 with | 0 => rowPos0 M.2.2.2 | 1 => rowPos1 M.2.2.2 | 2 => rowPos2 M.2.2.2 | _ => rowPos3 M.2.2.2)
    (match b.1 with | 0 => rowNeg0 M.2.2.2 | 1 => rowNeg1 M.2.2.2 | 2 => rowNeg2 M.2.2.2 | _ => rowNeg3 M.2.2.2)
  refine le_trans hcm ?_
  unfold bernCenteredCtrl
  have hsum : (sum4 fun k => sum4 fun l =>
      let w := m11Weight k a * m11Weight l b; w * (if w ≥ 0 then (net4Get M k l).1 else (net4Get M k l).2)) =
      (sum4 fun l => let u := m11Weight 0 a * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.1 l).1 else (netRowGet M.1 l).2)) +
      (sum4 fun l => let u := m11Weight 1 a * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.1 l).1 else (netRowGet M.2.1 l).2)) +
      (sum4 fun l => let u := m11Weight 2 a * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.1 l).1 else (netRowGet M.2.2.1 l).2)) +
      (sum4 fun l => let u := m11Weight 3 a * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.2 l).1 else (netRowGet M.2.2.2 l).2)) := rfl
  rw [hsum]
  fin_cases a
  · refine le_trans hc.1 (le_of_eq ?_)
    have h0 := (hrow M.1).1 3 (Or.inr rfl)
    have h1 := (hrow M.2.1).2 (-3) (Or.inr rfl)
    have h2 := (hrow M.2.2.1).1 3 (Or.inr rfl)
    have h3 := (hrow M.2.2.2).2 (-3) (Or.inr rfl)
    change _ = (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.1 l).1 else (netRowGet M.1 l).2)) +
      (sum4 fun l => let u := (-3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.1 l).1 else (netRowGet M.2.1 l).2)) +
      (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.1 l).1 else (netRowGet M.2.2.1 l).2)) +
      (sum4 fun l => let u := (-3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.2 l).1 else (netRowGet M.2.2.2 l).2))
    rw [← h0, ← h1, ← h2, ← h3]; ring
  · refine le_trans hc.2.1 (le_of_eq ?_)
    have h0 := (hrow M.1).1 3 (Or.inr rfl)
    have h1 := (hrow M.2.1).2 (-1) (Or.inl rfl)
    have h2 := (hrow M.2.2.1).2 (-1) (Or.inl rfl)
    have h3 := (hrow M.2.2.2).1 3 (Or.inr rfl)
    change _ = (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.1 l).1 else (netRowGet M.1 l).2)) +
      (sum4 fun l => let u := (-1 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.1 l).1 else (netRowGet M.2.1 l).2)) +
      (sum4 fun l => let u := (-1 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.1 l).1 else (netRowGet M.2.2.1 l).2)) +
      (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.2 l).1 else (netRowGet M.2.2.2 l).2))
    rw [← h0, ← h1, ← h2, ← h3]; ring
  · refine le_trans hc.2.2.1 (le_of_eq ?_)
    have h0 := (hrow M.1).1 3 (Or.inr rfl)
    have h1 := (hrow M.2.1).1 1 (Or.inl rfl)
    have h2 := (hrow M.2.2.1).2 (-1) (Or.inl rfl)
    have h3 := (hrow M.2.2.2).2 (-3) (Or.inr rfl)
    change _ = (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.1 l).1 else (netRowGet M.1 l).2)) +
      (sum4 fun l => let u := (1 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.1 l).1 else (netRowGet M.2.1 l).2)) +
      (sum4 fun l => let u := (-1 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.1 l).1 else (netRowGet M.2.2.1 l).2)) +
      (sum4 fun l => let u := (-3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.2 l).1 else (netRowGet M.2.2.2 l).2))
    rw [← h0, ← h1, ← h2, ← h3]; ring
  · refine le_trans hc.2.2.2 (le_of_eq ?_)
    have h0 := (hrow M.1).1 3 (Or.inr rfl)
    have h1 := (hrow M.2.1).1 3 (Or.inr rfl)
    have h2 := (hrow M.2.2.1).1 3 (Or.inr rfl)
    have h3 := (hrow M.2.2.2).1 3 (Or.inr rfl)
    change _ = (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.1 l).1 else (netRowGet M.1 l).2)) +
      (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.1 l).1 else (netRowGet M.2.1 l).2)) +
      (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.1 l).1 else (netRowGet M.2.2.1 l).2)) +
      (sum4 fun l => let u := (3 : ℤ) * m11Weight l b; u * (if u ≥ 0 then (netRowGet M.2.2.2 l).1 else (netRowGet M.2.2.2 l).2))
    rw [← h0, ← h1, ← h2, ← h3]; ring

lemma bernCenteredMin9Int_sound (M : Net4Iv) (C : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ k l : Fin 4, ((net4Get M k l).1 : ℝ) / opScale ≤ C k l ∧ C k l ≤ ((net4Get M k l).2 : ℝ) / opScale)
    {s t : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    (bernCenteredMin9Int M : ℝ) / (9 * opScale) ≤
      ∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ) := by
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hs0' : 0 ≤ (s + 1) / 2 := by linarith
  have hs1' : (s + 1) / 2 ≤ 1 := by linarith
  have ht0' : 0 ≤ (t + 1) / 2 := by linarith
  have ht1' : (t + 1) / 2 ≤ 1 := by linarith
  have hpart : ∀ u : ℝ, ∑ a : Fin 4, bernsteinBasis3 a u = 1 := fun u => by
    simp only [Fin.sum_univ_four, bernsteinBasis3]; ring
  have h9id : 9 * ∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ k : Fin 4, ∑ l : Fin 4, (m11Weight k a : ℝ) * (m11Weight l b : ℝ) * C k l) *
          (bernsteinBasis3 a ((s + 1) / 2) * bernsteinBasis3 b ((t + 1) / 2)) := by
    have hstep : ∀ k l : Fin 4,
        9 * (C k l * s ^ (k : ℕ) * t ^ (l : ℕ)) =
          ∑ a : Fin 4, ∑ b : Fin 4,
            ((m11Weight k a : ℝ) * (m11Weight l b : ℝ) * C k l) *
              (bernsteinBasis3 a ((s + 1) / 2) * bernsteinBasis3 b ((t + 1) / 2)) := fun k l => by
      have hk := m11Weight_eq k s
      have hl := m11Weight_eq l t
      calc 9 * (C k l * s ^ (k : ℕ) * t ^ (l : ℕ))
          = C k l * ((3 * s ^ (k : ℕ)) * (3 * t ^ (l : ℕ))) := by ring
        _ = C k l * ((∑ a : Fin 4, (m11Weight k a : ℝ) * bernsteinBasis3 a ((s + 1) / 2)) *
              (∑ b : Fin 4, (m11Weight l b : ℝ) * bernsteinBasis3 b ((t + 1) / 2))) := by rw [hk, hl]
        _ = ∑ a : Fin 4, ∑ b : Fin 4,
              ((m11Weight k a : ℝ) * (m11Weight l b : ℝ) * C k l) *
                (bernsteinBasis3 a ((s + 1) / 2) * bernsteinBasis3 b ((t + 1) / 2)) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hstep]
    rw [sum4_swap_fin4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_mul]
  have hctrl_le : ∀ a b : Fin 4,
      (bernCenteredMin9Int M : ℝ) / opScale ≤
        ∑ k : Fin 4, ∑ l : Fin 4, (m11Weight k a : ℝ) * (m11Weight l b : ℝ) * C k l := fun a b => by
    have h1 : (bernCenteredMin9Int M : ℝ) / opScale ≤ (bernCenteredCtrl M a b : ℝ) / opScale :=
      div_le_div_of_nonneg_right (by exact_mod_cast bernCenteredMin9Int_le M a b) hsc.le
    refine le_trans h1 ?_
    unfold bernCenteredCtrl
    simp only [sum4_eq_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    set w : ℤ := m11Weight k a * m11Weight l b
    have hw_cast : (w : ℝ) = (m11Weight k a : ℝ) * (m11Weight l b : ℝ) := by dsimp [w]; push_cast; ring
    rw [← hw_cast]
    split_ifs with hwp
    · rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC k l).1 (by exact_mod_cast hwp)
    · rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonpos_left (hC k l).2 (by exact_mod_cast le_of_not_ge hwp)
  have hsum_ge : (bernCenteredMin9Int M : ℝ) / opScale ≤
      9 * ∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ) := by
    rw [h9id]
    have h1 : (bernCenteredMin9Int M : ℝ) / opScale =
        ∑ a : Fin 4, ∑ b : Fin 4, ((bernCenteredMin9Int M : ℝ) / opScale) *
          (bernsteinBasis3 a ((s + 1) / 2) * bernsteinBasis3 b ((t + 1) / 2)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpart, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_right (hctrl_le a b)
      (mul_nonneg (bernsteinBasis3_nonneg a hs0' hs1') (bernsteinBasis3_nonneg b ht0' ht1'))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 9 * opScale)]
  have h2 := (div_le_iff₀ hsc).mp hsum_ge
  linarith

def addRatIv (acc iv : ℤ × ℤ) (num den : ℤ) : ℤ × ℤ :=
  if num ≥ 0 then
    (acc.1 + Int.ediv (num * iv.1) den, acc.2 + (-Int.ediv (-(num * iv.2)) den))
  else
    (acc.1 + Int.ediv (num * iv.2) den, acc.2 + (-Int.ediv (-(num * iv.1)) den))

lemma addRatIv_sound {acc iv : ℤ × ℤ} {num den : ℤ} (hden : 0 < den) {a v : ℝ}
    (ha1 : (acc.1 : ℝ) / opScale ≤ a) (ha2 : a ≤ (acc.2 : ℝ) / opScale)
    (hv1 : (iv.1 : ℝ) / opScale ≤ v) (hv2 : v ≤ (iv.2 : ℝ) / opScale) :
    ((addRatIv acc iv num den).1 : ℝ) / opScale ≤ a + ((num : ℝ) / den) * v ∧
      a + ((num : ℝ) / den) * v ≤ ((addRatIv acc iv num den).2 : ℝ) / opScale := by
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hdR : (0 : ℝ) < den := Int.cast_pos.mpr hden
  unfold addRatIv
  split_ifs with hnn
  · have hnR : (0 : ℝ) ≤ num := by exact_mod_cast hnn
    have hlo : (Int.ediv (num * iv.1) den : ℝ) / opScale ≤ ((num : ℝ) / den) * v := by
      refine le_trans (div_le_div_of_nonneg_right (int_ediv_le_real (num * iv.1) den hden) hsc.le) ?_
      rw [show ((num * iv.1 : ℤ) : ℝ) / den / opScale = ((num : ℝ) / den) * ((iv.1 : ℝ) / opScale) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hv1 (div_nonneg hnR hdR.le)
    have hhi : ((num : ℝ) / den) * v ≤ ((-Int.ediv (-(num * iv.2)) den : ℤ) : ℝ) / opScale := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (real_le_neg_int_ediv (num * iv.2) den hden) hsc.le)
      rw [show ((num * iv.2 : ℤ) : ℝ) / den / opScale = ((num : ℝ) / den) * ((iv.2 : ℝ) / opScale) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hv2 (div_nonneg hnR hdR.le)
    rw [Int.cast_add, Int.cast_add, add_div, add_div]; constructor <;> linarith
  · have hnR : (num : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hnn
    have hlo : (Int.ediv (num * iv.2) den : ℝ) / opScale ≤ ((num : ℝ) / den) * v := by
      refine le_trans (div_le_div_of_nonneg_right (int_ediv_le_real (num * iv.2) den hden) hsc.le) ?_
      rw [show ((num * iv.2 : ℤ) : ℝ) / den / opScale = ((num : ℝ) / den) * ((iv.2 : ℝ) / opScale) by push_cast; ring]
      exact mul_le_mul_of_nonpos_left hv2 (div_nonpos_of_nonpos_of_nonneg hnR hdR.le)
    have hhi : ((num : ℝ) / den) * v ≤ ((-Int.ediv (-(num * iv.1)) den : ℤ) : ℝ) / opScale := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (real_le_neg_int_ediv (num * iv.1) den hden) hsc.le)
      rw [show ((num * iv.1 : ℤ) : ℝ) / den / opScale = ((num : ℝ) / den) * ((iv.1 : ℝ) / opScale) by push_cast; ring]
      exact mul_le_mul_of_nonpos_left hv1 (div_nonpos_of_nonpos_of_nonneg hnR hdR.le)
    rw [Int.cast_add, Int.cast_add, add_div, add_div]; constructor <;> linarith

def addT3Net (M : Net4Iv) (v0 v1 v2 v3 : ℤ × ℤ)
    (w delN delD dxN dxD dyN dyD : ℤ) : Net4Iv :=
  let wc : ℤ := w * (cRadNum : ℤ)
  let cd : ℤ := (coeffDen : ℤ)
  let d1 := delN; let d2 := delN * delN; let d3 := d2 * delN
  let D1 := delD; let D2 := delD * delD; let D3 := D2 * delD
  let x1 := dxN; let x2 := dxN * dxN; let x3 := x2 * dxN
  let X1 := dxD; let X2 := dxD * dxD; let X3 := X2 * dxD
  let y1 := dyN; let y2 := dyN * dyN; let y3 := y2 * dyN
  let Y1 := dyD; let Y2 := dyD * dyD; let Y3 := Y2 * dyD
  let c00 := addRatIv (addRatIv (addRatIv (addRatIv M.1.1 v0 wc cd)
      v1 (wc * d1) (cd * D1)) v2 (wc * d2) (2 * cd * D2)) v3 (wc * d3) (6 * cd * D3)
  let c01 := addRatIv (addRatIv (addRatIv M.1.2.1
      v1 (wc * y1) (cd * Y1)) v2 (wc * d1 * y1) (cd * D1 * Y1)) v3 (wc * d2 * y1) (2 * cd * D2 * Y1)
  let c02 := addRatIv (addRatIv M.1.2.2.1
      v2 (wc * y2) (2 * cd * Y2)) v3 (wc * d1 * y2) (2 * cd * D1 * Y2)
  let c03 := addRatIv M.1.2.2.2 v3 (wc * y3) (6 * cd * Y3)
  let c10 := addRatIv (addRatIv (addRatIv M.2.1.1
      v1 (wc * x1) (cd * X1)) v2 (wc * d1 * x1) (cd * D1 * X1)) v3 (wc * d2 * x1) (2 * cd * D2 * X1)
  let c11 := addRatIv (addRatIv M.2.1.2.1
      v2 (wc * x1 * y1) (cd * X1 * Y1)) v3 (wc * d1 * x1 * y1) (cd * D1 * X1 * Y1)
  let c12 := addRatIv M.2.1.2.2.1 v3 (wc * x1 * y2) (2 * cd * X1 * Y2)
  let c20 := addRatIv (addRatIv M.2.2.1.1
      v2 (wc * x2) (2 * cd * X2)) v3 (wc * d1 * x2) (2 * cd * D1 * X2)
  let c21 := addRatIv M.2.2.1.2.1 v3 (wc * x2 * y1) (2 * cd * X2 * Y1)
  let c30 := addRatIv M.2.2.2.1 v3 (wc * x3) (6 * cd * X3)
  ((c00, c01, c02, c03),
   (c10, c11, c12, M.2.1.2.2.2),
   (c20, c21, M.2.2.1.2.2.1, M.2.2.1.2.2.2),
   (c30, M.2.2.2.2.1, M.2.2.2.2.2.1, M.2.2.2.2.2.2))

noncomputable def t3PolyCoeff (α v0 v1 v2 v3 δ dx dy : ℝ) (k l : Fin 4) : ℝ :=
  match k.1, l.1 with
  | 0, 0 => α * (v0 + v1 * δ + v2 / 2 * δ ^ 2 + v3 / 6 * δ ^ 3)
  | 0, 1 => α * (v1 * dy + v2 * δ * dy + v3 / 2 * δ ^ 2 * dy)
  | 0, 2 => α * (v2 / 2 * dy ^ 2 + v3 / 2 * δ * dy ^ 2)
  | 0, 3 => α * (v3 / 6 * dy ^ 3)
  | 1, 0 => α * (v1 * dx + v2 * δ * dx + v3 / 2 * δ ^ 2 * dx)
  | 1, 1 => α * (v2 * dx * dy + v3 * δ * dx * dy)
  | 1, 2 => α * (v3 / 2 * dx * dy ^ 2)
  | 2, 0 => α * (v2 / 2 * dx ^ 2 + v3 / 2 * δ * dx ^ 2)
  | 2, 1 => α * (v3 / 2 * dx ^ 2 * dy)
  | 3, 0 => α * (v3 / 6 * dx ^ 3)
  | _, _ => 0

lemma t3PolyCoeff_sum_eq (α v0 v1 v2 v3 δ dx dy s t : ℝ) :
    ∑ k : Fin 4, ∑ l : Fin 4, t3PolyCoeff α v0 v1 v2 v3 δ dx dy k l * s ^ (k : ℕ) * t ^ (l : ℕ) =
      α * (v0 + v1 * (δ + dx * s + dy * t) + v2 / 2 * (δ + dx * s + dy * t) ^ 2 +
        v3 / 6 * (δ + dx * s + dy * t) ^ 3) := by
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.sum_univ_four, t3PolyCoeff, h0, h1, h2, h3]
  ring

lemma addT3Net_sound {M : Net4Iv} {C : Fin 4 → Fin 4 → ℝ}
    (hC : ∀ k l : Fin 4, ((net4Get M k l).1 : ℝ) / opScale ≤ C k l ∧ C k l ≤ ((net4Get M k l).2 : ℝ) / opScale)
    {iv0 iv1 iv2 iv3 : ℤ × ℤ} {v0 v1 v2 v3 : ℝ}
    (h0 : (iv0.1 : ℝ) / opScale ≤ v0 ∧ v0 ≤ (iv0.2 : ℝ) / opScale)
    (h1 : (iv1.1 : ℝ) / opScale ≤ v1 ∧ v1 ≤ (iv1.2 : ℝ) / opScale)
    (h2 : (iv2.1 : ℝ) / opScale ≤ v2 ∧ v2 ≤ (iv2.2 : ℝ) / opScale)
    (h3 : (iv3.1 : ℝ) / opScale ≤ v3 ∧ v3 ≤ (iv3.2 : ℝ) / opScale)
    {w delN delD dxN dxD dyN dyD : ℤ} (hdelD : 0 < delD) (hdxD : 0 < dxD) (hdyD : 0 < dyD) :
    let α : ℝ := ((w : ℝ) * cRadNum) / coeffDen
    let δ : ℝ := (delN : ℝ) / delD
    let dx : ℝ := (dxN : ℝ) / dxD
    let dy : ℝ := (dyN : ℝ) / dyD
    let M' := addT3Net M iv0 iv1 iv2 iv3 w delN delD dxN dxD dyN dyD
    ∀ k l : Fin 4,
      ((net4Get M' k l).1 : ℝ) / opScale ≤ C k l + t3PolyCoeff α v0 v1 v2 v3 δ dx dy k l ∧
      C k l + t3PolyCoeff α v0 v1 v2 v3 δ dx dy k l ≤ ((net4Get M' k l).2 : ℝ) / opScale := by
  have hcd : (0 : ℤ) < coeffDen := by norm_num [coeffDen]
  have hcdR : (coeffDen : ℝ) ≠ 0 := by exact_mod_cast hcd.ne'
  have hdelDR : (delD : ℝ) ≠ 0 := by exact_mod_cast hdelD.ne'
  have hdxDR : (dxD : ℝ) ≠ 0 := by exact_mod_cast hdxD.ne'
  have hdyDR : (dyD : ℝ) ≠ 0 := by exact_mod_cast hdyD.ne'
  dsimp only
  intro k l
  fin_cases k <;> fin_cases l <;>
    dsimp [addT3Net, net4Get, netRowGet, t3PolyCoeff]
  · have a0 := addRatIv_sound (num := w * (cRadNum : ℤ)) (den := (coeffDen : ℤ)) (by positivity) (hC 0 0).1 (hC 0 0).2 h0.1 h0.2
    have a1 := addRatIv_sound (num := w * (cRadNum : ℤ) * delN) (den := (coeffDen : ℤ) * delD) (by positivity) a0.1 a0.2 h1.1 h1.2
    have a2 := addRatIv_sound (num := w * (cRadNum : ℤ) * (delN * delN)) (den := 2 * (coeffDen : ℤ) * (delD * delD)) (by positivity) a1.1 a1.2 h2.1 h2.2
    have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * (delN * delN * delN)) (den := 6 * (coeffDen : ℤ) * (delD * delD * delD)) (by positivity) a2.1 a2.2 h3.1 h3.2
    have heq : C 0 0 + (((w * (cRadNum : ℤ) : ℤ) : ℝ) / (coeffDen : ℤ)) * v0 +
        (((w * (cRadNum : ℤ) * delN : ℤ) : ℝ) / ((coeffDen : ℤ) * delD : ℤ)) * v1 +
        (((w * (cRadNum : ℤ) * (delN * delN) : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * (delD * delD) : ℤ)) * v2 +
        (((w * (cRadNum : ℤ) * (delN * delN * delN) : ℤ) : ℝ) / (6 * (coeffDen : ℤ) * (delD * delD * delD) : ℤ)) * v3 =
        C 0 0 + (w : ℝ) * cRadNum / coeffDen *
          (v0 + v1 * ((delN : ℝ) / delD) + v2 / 2 * ((delN : ℝ) / delD) ^ 2 + v3 / 6 * ((delN : ℝ) / delD) ^ 3) := by
      push_cast; field_simp [hcdR, hdelDR]; ring
    exact heq ▸ a3
  · have a1 := addRatIv_sound (num := w * (cRadNum : ℤ) * dyN) (den := (coeffDen : ℤ) * dyD) (by positivity) (hC 0 1).1 (hC 0 1).2 h1.1 h1.2
    have a2 := addRatIv_sound (num := w * (cRadNum : ℤ) * delN * dyN) (den := (coeffDen : ℤ) * delD * dyD) (by positivity) a1.1 a1.2 h2.1 h2.2
    have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * (delN * delN) * dyN) (den := 2 * (coeffDen : ℤ) * (delD * delD) * dyD) (by positivity) a2.1 a2.2 h3.1 h3.2
    have heq : C 0 1 + (((w * (cRadNum : ℤ) * dyN : ℤ) : ℝ) / ((coeffDen : ℤ) * dyD : ℤ)) * v1 +
        (((w * (cRadNum : ℤ) * delN * dyN : ℤ) : ℝ) / ((coeffDen : ℤ) * delD * dyD : ℤ)) * v2 +
        (((w * (cRadNum : ℤ) * (delN * delN) * dyN : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * (delD * delD) * dyD : ℤ)) * v3 =
        C 0 1 + (w : ℝ) * cRadNum / coeffDen *
          (v1 * ((dyN : ℝ) / dyD) + v2 * ((delN : ℝ) / delD) * ((dyN : ℝ) / dyD) +
            v3 / 2 * ((delN : ℝ) / delD) ^ 2 * ((dyN : ℝ) / dyD)) := by push_cast; field_simp [hcdR, hdelDR, hdyDR]; ring
    exact heq ▸ a3
  · have a2 := addRatIv_sound (num := w * (cRadNum : ℤ) * (dyN * dyN)) (den := 2 * (coeffDen : ℤ) * (dyD * dyD)) (by positivity) (hC 0 2).1 (hC 0 2).2 h2.1 h2.2
    have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * delN * (dyN * dyN)) (den := 2 * (coeffDen : ℤ) * delD * (dyD * dyD)) (by positivity) a2.1 a2.2 h3.1 h3.2
    have heq : C 0 2 + (((w * (cRadNum : ℤ) * (dyN * dyN) : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * (dyD * dyD) : ℤ)) * v2 +
        (((w * (cRadNum : ℤ) * delN * (dyN * dyN) : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * delD * (dyD * dyD) : ℤ)) * v3 =
        C 0 2 + (w : ℝ) * cRadNum / coeffDen *
          (v2 / 2 * ((dyN : ℝ) / dyD) ^ 2 + v3 / 2 * ((delN : ℝ) / delD) * ((dyN : ℝ) / dyD) ^ 2) := by push_cast; field_simp [hcdR, hdelDR, hdyDR]; ring
    exact heq ▸ a3
  · have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * (dyN * dyN * dyN)) (den := 6 * (coeffDen : ℤ) * (dyD * dyD * dyD)) (by positivity) (hC 0 3).1 (hC 0 3).2 h3.1 h3.2
    have heq : C 0 3 + (((w * (cRadNum : ℤ) * (dyN * dyN * dyN) : ℤ) : ℝ) / (6 * (coeffDen : ℤ) * (dyD * dyD * dyD) : ℤ)) * v3 =
        C 0 3 + (w : ℝ) * cRadNum / coeffDen * (v3 / 6 * ((dyN : ℝ) / dyD) ^ 3) := by push_cast; field_simp [hcdR, hdyDR]
    exact heq ▸ a3
  · have a1 := addRatIv_sound (num := w * (cRadNum : ℤ) * dxN) (den := (coeffDen : ℤ) * dxD) (by positivity) (hC 1 0).1 (hC 1 0).2 h1.1 h1.2
    have a2 := addRatIv_sound (num := w * (cRadNum : ℤ) * delN * dxN) (den := (coeffDen : ℤ) * delD * dxD) (by positivity) a1.1 a1.2 h2.1 h2.2
    have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * (delN * delN) * dxN) (den := 2 * (coeffDen : ℤ) * (delD * delD) * dxD) (by positivity) a2.1 a2.2 h3.1 h3.2
    have heq : C 1 0 + (((w * (cRadNum : ℤ) * dxN : ℤ) : ℝ) / ((coeffDen : ℤ) * dxD : ℤ)) * v1 +
        (((w * (cRadNum : ℤ) * delN * dxN : ℤ) : ℝ) / ((coeffDen : ℤ) * delD * dxD : ℤ)) * v2 +
        (((w * (cRadNum : ℤ) * (delN * delN) * dxN : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * (delD * delD) * dxD : ℤ)) * v3 =
        C 1 0 + (w : ℝ) * cRadNum / coeffDen *
          (v1 * ((dxN : ℝ) / dxD) + v2 * ((delN : ℝ) / delD) * ((dxN : ℝ) / dxD) +
            v3 / 2 * ((delN : ℝ) / delD) ^ 2 * ((dxN : ℝ) / dxD)) := by push_cast; field_simp [hcdR, hdelDR, hdxDR]; ring
    exact heq ▸ a3
  · have a2 := addRatIv_sound (num := w * (cRadNum : ℤ) * dxN * dyN) (den := (coeffDen : ℤ) * dxD * dyD) (by positivity) (hC 1 1).1 (hC 1 1).2 h2.1 h2.2
    have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * delN * dxN * dyN) (den := (coeffDen : ℤ) * delD * dxD * dyD) (by positivity) a2.1 a2.2 h3.1 h3.2
    have heq : C 1 1 + (((w * (cRadNum : ℤ) * dxN * dyN : ℤ) : ℝ) / ((coeffDen : ℤ) * dxD * dyD : ℤ)) * v2 +
        (((w * (cRadNum : ℤ) * delN * dxN * dyN : ℤ) : ℝ) / ((coeffDen : ℤ) * delD * dxD * dyD : ℤ)) * v3 =
        C 1 1 + (w : ℝ) * cRadNum / coeffDen *
          (v2 * ((dxN : ℝ) / dxD) * ((dyN : ℝ) / dyD) + v3 * ((delN : ℝ) / delD) * ((dxN : ℝ) / dxD) * ((dyN : ℝ) / dyD)) := by
      push_cast; field_simp [hcdR, hdelDR, hdxDR, hdyDR]; ring
    exact heq ▸ a3
  · have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * dxN * (dyN * dyN)) (den := 2 * (coeffDen : ℤ) * dxD * (dyD * dyD)) (by positivity) (hC 1 2).1 (hC 1 2).2 h3.1 h3.2
    have heq : C 1 2 + (((w * (cRadNum : ℤ) * dxN * (dyN * dyN) : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * dxD * (dyD * dyD) : ℤ)) * v3 =
        C 1 2 + (w : ℝ) * cRadNum / coeffDen * (v3 / 2 * ((dxN : ℝ) / dxD) * ((dyN : ℝ) / dyD) ^ 2) := by push_cast; field_simp [hcdR, hdxDR, hdyDR]
    exact heq ▸ a3
  · show ((net4Get M 1 3).1 : ℝ) / opScale ≤ C 1 3 + 0 ∧ C 1 3 + 0 ≤ ((net4Get M 1 3).2 : ℝ) / opScale
    rw [add_zero]; exact hC 1 3
  · have a2 := addRatIv_sound (num := w * (cRadNum : ℤ) * (dxN * dxN)) (den := 2 * (coeffDen : ℤ) * (dxD * dxD)) (by positivity) (hC 2 0).1 (hC 2 0).2 h2.1 h2.2
    have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * delN * (dxN * dxN)) (den := 2 * (coeffDen : ℤ) * delD * (dxD * dxD)) (by positivity) a2.1 a2.2 h3.1 h3.2
    have heq : C 2 0 + (((w * (cRadNum : ℤ) * (dxN * dxN) : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * (dxD * dxD) : ℤ)) * v2 +
        (((w * (cRadNum : ℤ) * delN * (dxN * dxN) : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * delD * (dxD * dxD) : ℤ)) * v3 =
        C 2 0 + (w : ℝ) * cRadNum / coeffDen *
          (v2 / 2 * ((dxN : ℝ) / dxD) ^ 2 + v3 / 2 * ((delN : ℝ) / delD) * ((dxN : ℝ) / dxD) ^ 2) := by push_cast; field_simp [hcdR, hdelDR, hdxDR]; ring
    exact heq ▸ a3
  · have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * (dxN * dxN) * dyN) (den := 2 * (coeffDen : ℤ) * (dxD * dxD) * dyD) (by positivity) (hC 2 1).1 (hC 2 1).2 h3.1 h3.2
    have heq : C 2 1 + (((w * (cRadNum : ℤ) * (dxN * dxN) * dyN : ℤ) : ℝ) / (2 * (coeffDen : ℤ) * (dxD * dxD) * dyD : ℤ)) * v3 =
        C 2 1 + (w : ℝ) * cRadNum / coeffDen * (v3 / 2 * ((dxN : ℝ) / dxD) ^ 2 * ((dyN : ℝ) / dyD)) := by push_cast; field_simp [hcdR, hdxDR, hdyDR]
    exact heq ▸ a3
  · show ((net4Get M 2 2).1 : ℝ) / opScale ≤ C 2 2 + 0 ∧ C 2 2 + 0 ≤ ((net4Get M 2 2).2 : ℝ) / opScale
    rw [add_zero]; exact hC 2 2
  · show ((net4Get M 2 3).1 : ℝ) / opScale ≤ C 2 3 + 0 ∧ C 2 3 + 0 ≤ ((net4Get M 2 3).2 : ℝ) / opScale
    rw [add_zero]; exact hC 2 3
  · have a3 := addRatIv_sound (num := w * (cRadNum : ℤ) * (dxN * dxN * dxN)) (den := 6 * (coeffDen : ℤ) * (dxD * dxD * dxD)) (by positivity) (hC 3 0).1 (hC 3 0).2 h3.1 h3.2
    have heq : C 3 0 + (((w * (cRadNum : ℤ) * (dxN * dxN * dxN) : ℤ) : ℝ) / (6 * (coeffDen : ℤ) * (dxD * dxD * dxD) : ℤ)) * v3 =
        C 3 0 + (w : ℝ) * cRadNum / coeffDen * (v3 / 6 * ((dxN : ℝ) / dxD) ^ 3) := by push_cast; field_simp [hcdR, hdxDR]
    exact heq ▸ a3
  · show ((net4Get M 3 1).1 : ℝ) / opScale ≤ C 3 1 + 0 ∧ C 3 1 + 0 ≤ ((net4Get M 3 1).2 : ℝ) / opScale
    rw [add_zero]; exact hC 3 1
  · show ((net4Get M 3 2).1 : ℝ) / opScale ≤ C 3 2 + 0 ∧ C 3 2 + 0 ≤ ((net4Get M 3 2).2 : ℝ) / opScale
    rw [add_zero]; exact hC 3 2
  · show ((net4Get M 3 3).1 : ℝ) / opScale ≤ C 3 3 + 0 ∧ C 3 3 + 0 ≤ ((net4Get M 3 3).2 : ℝ) / opScale
    rw [add_zero]; exact hC 3 3

end C47aHardyLittlewoodUB

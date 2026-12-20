module

public import HardyLittlewoodMaximalUB.ObstacleCert


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma kRad_nonneg' (x y : ℝ) : 0 ≤ kRad x y := by
  dsimp only [kRad]
  split_ifs with h1 h2
  · exact le_rfl
  · have hpos : 0 < |x| + |y| := by
      rcases not_and_or.mp h2 with hx | hy
      · linarith [abs_pos.mpr hx, abs_nonneg y]
      · linarith [abs_pos.mpr hy, abs_nonneg x]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith [alphaVal_pos]))
  · exact le_rfl

lemma kCand_nonneg_of_cell_allNN {i j : ℤ} {x y : ℝ}
    (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ i + 1)
    (hy1 : (j : ℝ) ≤ y / hVal) (hy2 : y / hVal ≤ j + 1)
    (hnn : ∀ m n : Fin 4, 0 ≤ coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1)) :
    0 ≤ kCand x y := by
  have hsp : 0 ≤ kSpline x y := by
    rw [kSpline_local_eq hx1 hx2 hy1 hy2]
    refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
    refine mul_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast hnn m n) (by dsimp [coeffDen]; positivity))
      (cubicBSplinePiece_nonneg m (sub_nonneg.mpr hx1) (by linarith)))
      (cubicBSplinePiece_nonneg n (sub_nonneg.mpr hy1) (by linarith))
  have hrad : 0 ≤ ((cRadNum : ℝ) / coeffDen) * kRad x y :=
    mul_nonneg (by dsimp [cRadNum, coeffDen]; positivity) (kRad_nonneg' x y)
  dsimp only [kCand]; linarith

def checkC2AllNN (i j : Nat) : Bool :=
  allRange (fun m => allRange (fun n =>
    decide (0 ≤ coeffScaled ((i : ℤ) + (m : ℤ) - 1) ((j : ℤ) + (n : ℤ) - 1))) 3 0 4) 3 0 4

lemma kCand_nonneg_of_allNN_bool {i j : Nat} (hall : checkC2AllNN i j = true)
    {x y : ℝ}
    (hi1 : (i : ℝ) ≤ x / hVal) (hi2 : x / hVal ≤ (i : ℝ) + 1)
    (hj1 : (j : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ (j : ℝ) + 1) :
    0 ≤ kCand x y := by
  unfold checkC2AllNN at hall
  refine kCand_nonneg_of_cell_allNN (i := (i : ℤ)) (j := (j : ℤ))
    (by exact_mod_cast hi1) (by exact_mod_cast hi2) (by exact_mod_cast hj1) (by exact_mod_cast hj2)
    fun m n => by
      have h1 := allRange_spec _ 2 0 4 (by norm_num) hall m.1 (Nat.zero_le _) m.2
      exact of_decide_eq_true (allRange_spec _ 2 0 4 (by norm_num) h1 n.1 (Nat.zero_le _) n.2)

private lemma absurd_of_strict_diag' {i j ax wx Dx ay Dy : ℤ} (hDx : 0 < Dx) (hDy : 0 < Dy)
    (hdiag : (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx)
    {x y : ℝ} (hyx : y ≤ x)
    (hx2 : x / hVal ≤ i + ((ax : ℝ) + wx) / Dx) (hy1 : (j : ℝ) + (ay : ℝ) / Dy ≤ y / hVal) :
    False := by
  have hDxR : (0 : ℝ) < Dx := Int.cast_pos.mpr hDx
  have hDyR : (0 : ℝ) < Dy := Int.cast_pos.mpr hDy
  have hdR : (((i * Dx + ax + wx) * Dy : ℤ) : ℝ) < ((j * Dy + ay) * Dx : ℤ) := by exact_mod_cast hdiag
  have hxr : (i : ℝ) + ((ax : ℝ) + wx) / Dx < (j : ℝ) + (ay : ℝ) / Dy := by
    rw [← mul_lt_mul_iff_left₀ (mul_pos hDxR hDyR)]
    have e1 : ((i : ℝ) + ((ax : ℝ) + wx) / Dx) * (Dx * Dy) = (((i * Dx + ax + wx) * Dy : ℤ) : ℝ) := by
      push_cast; field_simp [hDxR.ne']; ring
    have e2 : ((j : ℝ) + (ay : ℝ) / Dy) * (Dx * Dy) = (((j * Dy + ay) * Dx : ℤ) : ℝ) := by
      push_cast; field_simp [hDyR.ne']
    linarith
  have h2 : y / hVal ≤ x / hVal := div_le_div_of_nonneg_right hyx hVal_pos.le
  linarith

def checkSqPlan : Nat → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → List Nat → Option (List Nat)
  | 0, _, _, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, _, _, _, [] => none
  | _ + 1, i, j, ax, wx, Dx, ay, _, Dy, 0 :: tail =>
    if (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx then some tail else none
  | _ + 1, i, j, ax, wx, Dx, ay, wy, Dy, 1 :: tail =>
    if checkSplOnly i j ax wx Dx ay wy Dy then some tail else none
  | _ + 1, _, _, _, _, _, _, _, _, 2 :: [] => none
  | _ + 1, i, j, ax, wx, Dx, ay, wy, Dy, 2 :: m0 :: rest =>
    if checkSqWithM0 i j ax wx Dx ay wy Dy m0 0 then some rest else none
  | fuel + 1, i, j, ax, wx, Dx, ay, wy, Dy, 3 :: tail =>
    match checkSqPlan fuel i j (2 * ax) wx (2 * Dx) ay wy Dy tail with
    | some rest1 => checkSqPlan fuel i j (2 * ax + wx) wx (2 * Dx) ay wy Dy rest1
    | none => none
  | fuel + 1, i, j, ax, wx, Dx, ay, wy, Dy, 4 :: tail =>
    match checkSqPlan fuel i j ax wx Dx (2 * ay) wy (2 * Dy) tail with
    | some rest1 => checkSqPlan fuel i j ax wx Dx (2 * ay + wy) wy (2 * Dy) rest1
    | none => none
  | _ + 1, _, _, _, _, _, _, _, _, (_ + 5) :: _ => none

lemma checkSqPlan_sound :
    ∀ (fuel : Nat) {i j ax wx Dx ay wy Dy : ℤ} {ops rest : List Nat},
      0 < Dx → 0 < Dy → 0 ≤ ax → ax + wx ≤ Dx → 0 ≤ wx →
      0 ≤ ay → ay + wy ≤ Dy → 0 ≤ wy →
      checkSqPlan fuel i j ax wx Dx ay wy Dy ops = some rest →
      ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → 0 < x + y →
        (i : ℝ) + (ax : ℝ) / Dx ≤ x / hVal → x / hVal ≤ i + ((ax : ℝ) + wx) / Dx →
        (j : ℝ) + (ay : ℝ) / Dy ≤ y / hVal → y / hVal ≤ j + ((ay : ℝ) + wy) / Dy →
        0 ≤ kCand x y
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by
      cases hchk
  | _ + 1, _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by
      cases hchk
  | _ + 1, i, j, ax, wx, Dx, ay, _, Dy, 0 :: _, _, hDx, hDy, _, _, _, _, _, _,
      hchk, _, _, _, hyx, _, _, hx2, hy1, _ => by
      dsimp only [checkSqPlan] at hchk
      by_cases hdiag : (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx
      · exact False.elim (absurd_of_strict_diag' hDx hDy hdiag hyx hx2 hy1)
      · simp only [hdiag, ↓reduceIte] at hchk; cases hchk
  | _ + 1, i, j, ax, wx, Dx, ay, wy, Dy, 1 :: _, _, hDx, hDy, hax0, hax1, hwx, hay0, hay1, hwy,
      hchk, _, _, _, _, _, hx1, hx2, hy1, hy2 => by
      dsimp only [checkSqPlan] at hchk
      by_cases hspl : checkSplOnly i j ax wx Dx ay wy Dy = true
      · exact checkSplOnly_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hspl hx1 hx2 hy1 hy2
      · simp only [hspl] at hchk; cases hchk
  | _ + 1, _, _, _, _, _, _, _, _, 2 :: [], _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by
      cases hchk
  | _ + 1, i, j, ax, wx, Dx, ay, wy, Dy, 2 :: m0 :: _, _, hDx, hDy, hax0, hax1, hwx, hay0, hay1, hwy,
      hchk, _, _, hy0, hyx, hpos, hx1, hx2, hy1, hy2 => by
      dsimp only [checkSqPlan] at hchk
      by_cases hm0 : checkSqWithM0 i j ax wx Dx ay wy Dy m0 0 = true
      · have hres := checkSqWithM0_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hm0 hpos
          hx1 hx2 hy1 hy2 (le_trans hy0 hyx) hy0
        simpa using hres
      · simp only [hm0] at hchk; cases hchk
  | fuel + 1, i, j, ax, wx, Dx, ay, wy, Dy, 3 :: tail, _, hDx, hDy, hax0, hax1, hwx, hay0, hay1, hwy,
      hchk, x, y, hy0, hyx, hpos, hx1, hx2, hy1, hy2 => by
      dsimp only [checkSqPlan] at hchk
      cases hL : checkSqPlan fuel i j (2 * ax) wx (2 * Dx) ay wy Dy tail with
      | none => rw [hL] at hchk; cases hchk
      | some _ =>
        rw [hL] at hchk
        dsimp only at hchk
        have hDxR : (0 : ℝ) < Dx := Int.cast_pos.mpr hDx
        let mid : ℝ := (i : ℝ) + (2 * (ax : ℝ) + wx) / (2 * Dx)
        rcases le_total (x / hVal) mid with hm | hm
        · refine checkSqPlan_sound fuel (by omega) hDy (by omega) (by omega) hwx hay0 hay1 hwy
            hL hy0 hyx hpos ?_ ?_ hy1 hy2
          · convert hx1 using 1; push_cast; field_simp [hDxR.ne']
          · convert hm using 1; push_cast; ring
        · refine checkSqPlan_sound fuel (by omega) hDy (by omega) (by omega) hwx hay0 hay1 hwy
            hchk hy0 hyx hpos ?_ ?_ hy1 hy2
          · convert hm using 1; push_cast; ring
          · convert hx2 using 1; push_cast; field_simp [hDxR.ne']; ring
  | fuel + 1, i, j, ax, wx, Dx, ay, wy, Dy, 4 :: tail, _, hDx, hDy, hax0, hax1, hwx, hay0, hay1, hwy,
      hchk, x, y, hy0, hyx, hpos, hx1, hx2, hy1, hy2 => by
      dsimp only [checkSqPlan] at hchk
      cases hL : checkSqPlan fuel i j ax wx Dx (2 * ay) wy (2 * Dy) tail with
      | none => rw [hL] at hchk; cases hchk
      | some _ =>
        rw [hL] at hchk
        dsimp only at hchk
        have hDyR : (0 : ℝ) < Dy := Int.cast_pos.mpr hDy
        let mid : ℝ := (j : ℝ) + (2 * (ay : ℝ) + wy) / (2 * Dy)
        rcases le_total (y / hVal) mid with hm | hm
        · refine checkSqPlan_sound fuel hDx (by omega) hax0 hax1 hwx (by omega) (by omega) hwy
            hL hy0 hyx hpos hx1 hx2 ?_ ?_
          · convert hy1 using 1; push_cast; field_simp [hDyR.ne']
          · convert hm using 1; push_cast; ring
        · refine checkSqPlan_sound fuel hDx (by omega) hax0 hax1 hwx (by omega) (by omega) hwy
            hchk hy0 hyx hpos hx1 hx2 ?_ ?_
          · convert hm using 1; push_cast; ring
          · convert hy2 using 1; push_cast; field_simp [hDyR.ne']; ring
  | _ + 1, _, _, _, _, _, _, _, _, (_ + 5) :: _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by
      cases hchk

def checkC2CellPlan (i j : Nat) (ops : List Nat) : Bool :=
  match ops with
  | [] => checkC2AllNN i j
  | _ => (checkSqPlan 25 (i : ℤ) (j : ℤ) 0 1 1 0 1 1 ops).isSome

lemma checkC2CellPlan_sound {i j : Nat} {ops : List Nat}
    (hchk : checkC2CellPlan i j ops = true)
    {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y)
    (hi1 : (i : ℝ) ≤ x / hVal) (hi2 : x / hVal ≤ (i : ℝ) + 1)
    (hj1 : (j : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ (j : ℝ) + 1) :
    0 ≤ kCand x y := by
  unfold checkC2CellPlan at hchk
  cases ops with
  | nil =>
    dsimp only at hchk
    exact kCand_nonneg_of_allNN_bool hchk hi1 hi2 hj1 hj2
  | cons op tail =>
    dsimp only at hchk
    cases hp : checkSqPlan 25 (i : ℤ) (j : ℤ) 0 1 1 0 1 1 (op :: tail) with
    | none => rw [hp] at hchk; cases hchk
    | some _ =>
      exact checkSqPlan_sound 25 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hp hy0 hyx hpos (by simpa using hi1) (by simpa using hi2)
        (by simpa using hj1) (by simpa using hj2)

end C47aHardyLittlewoodUB

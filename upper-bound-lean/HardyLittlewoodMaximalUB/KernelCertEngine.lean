module

public import HardyLittlewoodMaximalUB.KernelCertSq


@[expose] public section

namespace C47aHardyLittlewoodUB

def checkSplOnly (i j ax wx Dx ay wy Dy : ℤ) : Bool :=
  bern2dCheck (splineNetInt i j ax wx Dx ay wy Dy)

lemma checkSplOnly_sound {i j ax wx Dx ay wy Dy : ℤ}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hax0 : 0 ≤ ax) (hax1 : ax + wx ≤ Dx) (hwx : 0 ≤ wx)
    (hay0 : 0 ≤ ay) (hay1 : ay + wy ≤ Dy) (hwy : 0 ≤ wy)
    (hchk : checkSplOnly i j ax wx Dx ay wy Dy = true)
    {x y : ℝ}
    (hx1 : (i : ℝ) + (ax : ℝ) / Dx ≤ x / hVal) (hx2 : x / hVal ≤ i + ((ax : ℝ) + wx) / Dx)
    (hy1 : (j : ℝ) + (ay : ℝ) / Dy ≤ y / hVal) (hy2 : y / hVal ≤ j + ((ay : ℝ) + wy) / Dy) :
    0 ≤ kCand x y := by
  have hDxR : (0 : ℝ) < Dx := Int.cast_pos.mpr hDx
  have hDyR : (0 : ℝ) < Dy := Int.cast_pos.mpr hDy
  have haxR : (0 : ℝ) ≤ ax := by exact_mod_cast hax0
  have hayR : (0 : ℝ) ≤ ay := by exact_mod_cast hay0
  have hi1 : (i : ℝ) ≤ x / hVal := by linarith [div_nonneg haxR hDxR.le]
  have hi2 : x / hVal ≤ i + 1 := by
    have : ((ax : ℝ) + wx) / Dx ≤ 1 := (div_le_one hDxR).mpr (by exact_mod_cast hax1)
    linarith
  have hj1 : (j : ℝ) ≤ y / hVal := by linarith [div_nonneg hayR hDyR.le]
  have hj2 : y / hVal ≤ j + 1 := by
    have : ((ay : ℝ) + wy) / Dy ≤ 1 := (div_le_one hDyR).mpr (by exact_mod_cast hay1)
    linarith
  let s : ℝ := if wx = 0 then 0 else ((x / hVal - i) * Dx - ax) / wx
  let t : ℝ := if wy = 0 then 0 else ((y / hVal - j) * Dy - ay) / wy
  have hs0 : 0 ≤ s := by
    dsimp [s]; split_ifs with hw
    · exact le_rfl
    · have hw' : (0 : ℝ) < wx := Int.cast_pos.mpr (lt_of_le_of_ne hwx (Ne.symm hw))
      refine div_nonneg ?_ hw'.le
      have := (div_le_iff₀ hDxR).mp (by linarith : (ax : ℝ) / Dx ≤ x / hVal - i); linarith
  have hs1 : s ≤ 1 := by
    dsimp [s]; split_ifs with hw
    · exact zero_le_one
    · have hw' : (0 : ℝ) < wx := Int.cast_pos.mpr (lt_of_le_of_ne hwx (Ne.symm hw))
      rw [div_le_one hw']
      have := (le_div_iff₀ hDxR).mp (by linarith : x / hVal - i ≤ ((ax : ℝ) + wx) / Dx); linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]; split_ifs with hw
    · exact le_rfl
    · have hw' : (0 : ℝ) < wy := Int.cast_pos.mpr (lt_of_le_of_ne hwy (Ne.symm hw))
      refine div_nonneg ?_ hw'.le
      have := (div_le_iff₀ hDyR).mp (by linarith : (ay : ℝ) / Dy ≤ y / hVal - j); linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]; split_ifs with hw
    · exact zero_le_one
    · have hw' : (0 : ℝ) < wy := Int.cast_pos.mpr (lt_of_le_of_ne hwy (Ne.symm hw))
      rw [div_le_one hw']
      have := (le_div_iff₀ hDyR).mp (by linarith : y / hVal - j ≤ ((ay : ℝ) + wy) / Dy); linarith
  have hxeq : x / hVal - i = ((ax : ℝ) + wx * s) / Dx := by
    dsimp [s]; split_ifs with hw
    · subst hw; simp only [Int.cast_zero, add_zero, zero_mul] at hx1 hx2 ⊢; linarith
    · have hw' : (wx : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
      field_simp [hDxR.ne', hw']; ring
  have hyeq : y / hVal - j = ((ay : ℝ) + wy * t) / Dy := by
    dsimp [t]; split_ifs with hw
    · subst hw; simp only [Int.cast_zero, add_zero, zero_mul] at hy1 hy2 ⊢; linarith
    · have hw' : (wy : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
      field_simp [hDyR.ne', hw']; ring
  have hspl_eq : 36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 * kSpline x y =
      ∑ k : Fin 4, ∑ l : Fin 4, (splineNetInt i j ax wx Dx ay wy Dy k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) := by
    rw [kSpline_local_eq hi1 hi2 hj1 hj2, hxeq, hyeq]
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have hterm : ∀ m n : Fin 4,
        36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 *
          (((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
            cubicBSplinePiece m (((ax : ℝ) + wx * s) / Dx) *
            cubicBSplinePiece n (((ay : ℝ) + wy * t) / Dy)) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          ((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) *
            (splineMonoScaled m ax wx Dx k : ℝ) * (splineMonoScaled n ay wy Dy l : ℝ)) *
            s ^ (k : ℕ) * t ^ (l : ℕ) := fun m n => by
      have h1 := splineMonoScaled_eq m ax wx Dx hDxR.ne' s
      have h2 := splineMonoScaled_eq n ay wy Dy hDyR.ne' t
      have hmul : 36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 *
            (((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
              cubicBSplinePiece m (((ax : ℝ) + wx * s) / Dx) *
              cubicBSplinePiece n (((ay : ℝ) + wy * t) / Dy)) =
          (coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) *
            ((6 * (Dx : ℝ) ^ 3 * cubicBSplinePiece m (((ax : ℝ) + wx * s) / Dx)) *
              (6 * (Dy : ℝ) ^ 3 * cubicBSplinePiece n (((ay : ℝ) + wy * t) / Dy))) := by
        field_simp [hcd]; ring
      rw [hmul, h1, h2, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hterm]
    rw [sum4_swap_fin4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [splineNetInt_eq_sum]
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  have hnn := bern2d_nonneg_of_controls _ (bern2dCheck_spec _ hchk) hs0 hs1 ht0 ht1
  have hDpos : (0 : ℝ) < 36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 := by dsimp [coeffDen]; positivity
  have hsp0 : 0 ≤ kSpline x y := by nlinarith
  have hrad0 : 0 ≤ ((cRadNum : ℝ) / coeffDen) * kRad x y := by
    refine mul_nonneg (by dsimp [cRadNum, coeffDen]; positivity) ?_
    by_cases h0 : x = 0 ∧ y = 0
    · simp [kRad, h0.1, h0.2]
    · rw [not_and_or] at h0; rw [kRad_eq_max_of_ne h0]; exact le_max_right _ _
  dsimp only [kCand]; linarith

def checkSqBox (i j ax wx Dx ay wy Dy : ℤ) (target : ℤ) (splOk : Bool) : Bool :=
  if splOk && target == 0 && checkSplOnly i j ax wx Dx ay wy Dy then true
  else
    let num : ℤ := 2 * (i + j) * Dx * Dy + (2 * ax + wx) * Dy + (2 * ay + wy) * Dx
    let raw : ℤ := (2 * num + Dx * Dy) / (2 * Dx * Dy)
    let m₀ : Nat := max 1 (min 211 raw.toNat)
    if checkSqWithM0 i j ax wx Dx ay wy Dy m₀ target then true
    else if m₀ < 211 then checkSqWithM0 i j ax wx Dx ay wy Dy (m₀ + 1) target
    else false

lemma checkSqBox_sound {i j ax wx Dx ay wy Dy : ℤ} {target : ℤ} {splOk : Bool}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hax0 : 0 ≤ ax) (hax1 : ax + wx ≤ Dx) (hwx : 0 ≤ wx)
    (hay0 : 0 ≤ ay) (hay1 : ay + wy ≤ Dy) (hwy : 0 ≤ wy)
    (hchk : checkSqBox i j ax wx Dx ay wy Dy target splOk = true)
    {x y : ℝ} (hpos : 0 < x + y)
    (hx1 : (i : ℝ) + (ax : ℝ) / Dx ≤ x / hVal) (hx2 : x / hVal ≤ i + ((ax : ℝ) + wx) / Dx)
    (hy1 : (j : ℝ) + (ay : ℝ) / Dy ≤ y / hVal) (hy2 : y / hVal ≤ j + ((ay : ℝ) + wy) / Dy)
    (hxi : 0 ≤ x) (hyi : 0 ≤ y) :
    (target : ℝ) ≤ kCand x y := by
  unfold checkSqBox at hchk
  split_ifs at hchk with hsp
  · simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    rw [hsp.1.2, Int.cast_zero]
    exact checkSplOnly_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hsp.2 hx1 hx2 hy1 hy2
  · dsimp only at hchk
    split_ifs at hchk with hm hm2
    · exact checkSqWithM0_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hm hpos hx1 hx2 hy1 hy2 hxi hyi
    · exact checkSqWithM0_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hchk hpos hx1 hx2 hy1 hy2 hxi hyi

def checkSqRec : Nat → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool → Bool
  | 0, i, j, ax, wx, Dx, ay, wy, Dy, target, splOk =>
      decide ((i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx) ||
        checkSqBox i j ax wx Dx ay wy Dy target splOk
  | fuel + 1, i, j, ax, wx, Dx, ay, wy, Dy, target, splOk =>
      if (i * Dx + ax + wx) * Dy < (j * Dy + ay) * Dx then true
      else if checkSqBox i j ax wx Dx ay wy Dy target splOk then true
      else if wx * Dy ≥ wy * Dx then
        checkSqRec fuel i j (2 * ax) wx (2 * Dx) ay wy Dy target splOk &&
        checkSqRec fuel i j (2 * ax + wx) wx (2 * Dx) ay wy Dy target splOk
      else
        checkSqRec fuel i j ax wx Dx (2 * ay) wy (2 * Dy) target splOk &&
        checkSqRec fuel i j ax wx Dx (2 * ay + wy) wy (2 * Dy) target splOk

private lemma absurd_of_strict_diag {i j ax wx Dx ay Dy : ℤ} (hDx : 0 < Dx) (hDy : 0 < Dy)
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

lemma checkSqRec_sound :
    ∀ (fuel : Nat) {i j ax wx Dx ay wy Dy target : ℤ} {splOk : Bool},
      0 < Dx → 0 < Dy → 0 ≤ ax → ax + wx ≤ Dx → 0 ≤ wx →
      0 ≤ ay → ay + wy ≤ Dy → 0 ≤ wy →
      checkSqRec fuel i j ax wx Dx ay wy Dy target splOk = true →
      ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → 0 < x + y →
        (i : ℝ) + (ax : ℝ) / Dx ≤ x / hVal → x / hVal ≤ i + ((ax : ℝ) + wx) / Dx →
        (j : ℝ) + (ay : ℝ) / Dy ≤ y / hVal → y / hVal ≤ j + ((ay : ℝ) + wy) / Dy →
        (target : ℝ) ≤ kCand x y
  | 0, i, j, ax, wx, Dx, ay, wy, Dy, target, splOk, hDx, hDy, hax0, hax1, hwx, hay0, hay1, hwy,
      hchk, x, y, hy0, hyx, hpos, hx1, hx2, hy1, hy2 => by
      unfold checkSqRec at hchk
      rw [Bool.or_eq_true, decide_eq_true_iff] at hchk
      rcases hchk with hdiag | hbox
      · exact False.elim (absurd_of_strict_diag hDx hDy hdiag hyx hx2 hy1)
      · exact checkSqBox_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hbox hpos hx1 hx2 hy1 hy2 (le_trans hy0 hyx) hy0
  | fuel + 1, i, j, ax, wx, Dx, ay, wy, Dy, target, splOk, hDx, hDy, hax0, hax1, hwx, hay0, hay1, hwy,
      hchk, x, y, hy0, hyx, hpos, hx1, hx2, hy1, hy2 => by
      unfold checkSqRec at hchk
      split_ifs at hchk with hdiag hbox hsplit
      · exact False.elim (absurd_of_strict_diag hDx hDy hdiag hyx hx2 hy1)
      · exact checkSqBox_sound hDx hDy hax0 hax1 hwx hay0 hay1 hwy hbox hpos hx1 hx2 hy1 hy2 (le_trans hy0 hyx) hy0
      · rw [Bool.and_eq_true] at hchk
        have hDxR : (0 : ℝ) < Dx := Int.cast_pos.mpr hDx
        let mid : ℝ := (i : ℝ) + (2 * (ax : ℝ) + wx) / (2 * Dx)
        rcases le_total (x / hVal) mid with hm | hm
        · refine checkSqRec_sound fuel (by omega) hDy (by omega) (by omega) hwx hay0 hay1 hwy
            hchk.1 hy0 hyx hpos ?_ ?_ hy1 hy2
          · convert hx1 using 1; push_cast; field_simp [hDxR.ne']
          · convert hm using 1; push_cast; ring
        · refine checkSqRec_sound fuel (by omega) hDy (by omega) (by omega) hwx hay0 hay1 hwy
            hchk.2 hy0 hyx hpos ?_ ?_ hy1 hy2
          · convert hm using 1; push_cast; ring
          · convert hx2 using 1; push_cast; field_simp [hDxR.ne']; ring
      · rw [Bool.and_eq_true] at hchk
        have hDyR : (0 : ℝ) < Dy := Int.cast_pos.mpr hDy
        let mid : ℝ := (j : ℝ) + (2 * (ay : ℝ) + wy) / (2 * Dy)
        rcases le_total (y / hVal) mid with hm | hm
        · refine checkSqRec_sound fuel hDx (by omega) hax0 hax1 hwx (by omega) (by omega) hwy
            hchk.1 hy0 hyx hpos hx1 hx2 ?_ ?_
          · convert hy1 using 1; push_cast; field_simp [hDyR.ne']
          · convert hm using 1; push_cast; ring
        · refine checkSqRec_sound fuel hDx (by omega) hax0 hax1 hwx (by omega) (by omega) hwy
            hchk.2 hy0 hyx hpos hx1 hx2 ?_ ?_
          · convert hm using 1; push_cast; ring
          · convert hy2 using 1; push_cast; field_simp [hDyR.ne']; ring

def checkTriBox (i j : ℤ) (m₀ : Nat) (target : ℤ) : Bool :=
  let E : ℤ := (m₀ : ℤ)
  let A : ℤ := 2 * (i + j) - E
  decide (1 ≤ m₀ ∧ m₀ ≤ 211 ∧ 2 * (A + 2) ≤ E) &&
    triBern6Check (combinedNetInt i j 0 1 1 0 1 1 m₀ target)

lemma checkTriBox_sound {i j : ℤ} {m₀ : Nat} {target : ℤ}
    (hchk : checkTriBox i j m₀ target = true)
    {x y : ℝ} (hxi : 0 ≤ x) (hyi : 0 ≤ y) (hpos : 0 < x + y)
    (hx1 : (i : ℝ) ≤ x / hVal) (hy1 : (j : ℝ) ≤ y / hVal)
    (hsum : x / hVal + y / hVal ≤ i + j + 1) :
    (target : ℝ) ≤ kCand x y := by
  unfold checkTriBox at hchk
  rw [Bool.and_eq_true, decide_eq_true_iff] at hchk
  rcases hchk with ⟨⟨hm1, hm2, hdelta⟩, htri⟩
  let s : ℝ := x / hVal - i
  let t : ℝ := y / hVal - j
  have hs0 : 0 ≤ s := sub_nonneg.mpr hx1
  have ht0 : 0 ≤ t := sub_nonneg.mpr hy1
  have hst1 : s + t ≤ 1 := by dsimp [s, t]; linarith
  have hi2 : x / hVal ≤ i + 1 := by dsimp [s, t] at *; linarith
  have hj2 : y / hVal ≤ j + 1 := by dsimp [s, t] at *; linarith
  have hspl_eq : 36 * (coeffDen : ℝ) * kSpline x y =
      ∑ k : Fin 4, ∑ l : Fin 4, (splineNetInt i j 0 1 1 0 1 1 k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) := by
    rw [kSpline_local_eq hx1 hi2 hy1 hj2]
    change 36 * (coeffDen : ℝ) * ∑ m : Fin 4, ∑ n : Fin 4,
        ((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
          cubicBSplinePiece m s * cubicBSplinePiece n t = _
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have hterm : ∀ m n : Fin 4,
        36 * (coeffDen : ℝ) * (((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
            cubicBSplinePiece m s * cubicBSplinePiece n t) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          ((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) *
            (splineMonoScaled m 0 1 1 k : ℝ) * (splineMonoScaled n 0 1 1 l : ℝ)) *
            s ^ (k : ℕ) * t ^ (l : ℕ) := fun m n => by
      have h1 := splineMonoScaled_eq m 0 1 1 (by norm_num) s
      have h2 := splineMonoScaled_eq n 0 1 1 (by norm_num) t
      simp only [Int.cast_zero, Int.cast_one, one_pow, mul_one, zero_add, one_mul, div_one] at h1 h2
      have hmul : 36 * (coeffDen : ℝ) * (((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
            cubicBSplinePiece m s * cubicBSplinePiece n t) =
          (coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) *
            ((6 * cubicBSplinePiece m s) * (6 * cubicBSplinePiece n t)) := by
        field_simp [hcd]; ring
      rw [hmul, h1, h2, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hterm]
    rw [sum4_swap_fin4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [splineNetInt_eq_sum]
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  let E : ℤ := (m₀ : ℤ)
  let A : ℤ := 2 * (i + j) - E
  have hEpos : (0 : ℝ) < E := by dsimp [E]; positivity
  let s₀ : ℝ := (m₀ : ℝ) / 128
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hdelta_eq : (x + y - s₀) / s₀ = ((A : ℝ) + 2 * s + 2 * t) / E := by
    have hx_val : x = ((i : ℝ) + s) * hVal := by dsimp [s]; field_simp [hVal_pos.ne']; ring
    have hy_val : y = ((j : ℝ) + t) * hVal := by dsimp [t]; field_simp [hVal_pos.ne']; ring
    rw [hx_val, hy_val, show hVal = 1 / 64 by norm_num [hVal, hInv]]
    dsimp [s₀, E, A]; push_cast
    have hm0ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0ne]; ring
  have hdelta_le : (x + y - s₀) / s₀ ≤ 1 / 2 := by
    rw [hdelta_eq, div_le_div_iff₀ hEpos (by norm_num)]
    have hle_int : (2 * (A + 2) : ℝ) ≤ E := by exact_mod_cast hdelta
    nlinarith
  have hxy_lt2 : x + y < 2 * s₀ := by have := (div_le_iff₀ hs₀).mp hdelta_le; linarith
  have hQnn := qPoly_nonneg_of_le_half hdelta_le
  have hrad_t3 := rpow_neg_taylor3_lower alphaVal_pos hs₀ hpos hxy_lt2
  have hpLo := pLoVal_le_rpow_neg_alpha hm1 hm2
  have hrCut := rVal_rpow_neg_alpha_le
  have hne0 : x ≠ 0 ∨ y ≠ 0 := by by_contra h; push Not at h; linarith [h.1, h.2]
  have hkRad_lb : ((pLoVal m₀ : ℝ) / pScale) *
        (1 - alphaVal * ((x + y - s₀) / s₀) + alphaVal * (alphaVal + 1) / 2 * ((x + y - s₀) / s₀) ^ 2 -
          alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * ((x + y - s₀) / s₀) ^ 3) -
      (rCutHi : ℝ) / pScale ≤ kRad x y := by
    rw [kRad_eq_max_of_ne hne0, abs_of_nonneg hxi, abs_of_nonneg hyi]
    refine le_trans ?_ (le_max_left _ _)
    have h1 := mul_le_mul_of_nonneg_right hpLo hQnn
    linarith
  have hpoly_nn := triBern6_nonneg_of_controls _ (triBern6Check_spec _ htri) hs0 ht0 hst1
  let Dtot : ℝ := 36 * (coeffDen : ℝ) * (pScale : ℝ) * 384000 * (E : ℝ) ^ 3
  have hDtot : 0 < Dtot := by dsimp [Dtot, coeffDen, pScale]; positivity
  let Kconst : ℝ := 36 * ((cRadNum : ℝ) * (rCutHi : ℝ) + (target : ℝ) * (coeffDen : ℝ) * (pScale : ℝ)) *
    384000 * (E : ℝ) ^ 3
  have hcomb_eq : (∑ k : Fin 4, ∑ l : Fin 4,
        (combinedNetInt i j 0 1 1 0 1 1 m₀ target k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
      (pScale : ℝ) * 384000 * (E : ℝ) ^ 3 *
        (∑ k : Fin 4, ∑ l : Fin 4, (splineNetInt i j 0 1 1 0 1 1 k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) +
      36 * (cRadNum : ℝ) * (pLoVal m₀ : ℝ) *
        (∑ k : Fin 4, ∑ l : Fin 4, (qTaylorNetInt A 2 2 E k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) -
      Kconst := by
    have hE' : (m₀ : ℤ) * 1 * 1 = E := by dsimp [E]; ring
    have hA' : 2 * ((i + j) * 1 * 1 + 0 * 1 + 0 * 1) - E = A := by dsimp [A]; ring
    have hc := combined_poly_sum_eq (splineNetInt i j 0 1 1 0 1 1) (qTaylorNetInt A 2 2 E)
      ((pScale : ℤ) * 384000 * E ^ 3) (36 * (cRadNum : ℤ) * (pLoVal m₀ : ℤ))
      (36 * ((cRadNum : ℤ) * (rCutHi : ℤ) + target * (coeffDen : ℤ) * (pScale : ℤ)) * 384000 * E ^ 3) s t
    have heq_f : ∀ k l : Fin 4, combinedNetInt i j 0 1 1 0 1 1 m₀ target k l =
        if k == 0 && l == 0 then
          splineNetInt i j 0 1 1 0 1 1 k l * ((pScale : ℤ) * 384000 * E ^ 3) +
            36 * (cRadNum : ℤ) * (pLoVal m₀ : ℤ) * qTaylorNetInt A 2 2 E k l -
            36 * ((cRadNum : ℤ) * (rCutHi : ℤ) + target * (coeffDen : ℤ) * (pScale : ℤ)) * 384000 * E ^ 3
        else
          splineNetInt i j 0 1 1 0 1 1 k l * ((pScale : ℤ) * 384000 * E ^ 3) +
            36 * (cRadNum : ℤ) * (pLoVal m₀ : ℤ) * qTaylorNetInt A 2 2 E k l := fun k l => by
      unfold combinedNetInt
      have h21 : (2 : ℤ) * 1 * 1 = 2 := rfl
      have h36 : (36 : ℤ) * 1 ^ 3 * 1 ^ 3 = 36 := rfl
      simp only [hE', hA', h21, h36]
    simp_rw [heq_f]; rw [hc]; dsimp only [Kconst]; push_cast; ring
  rw [hcomb_eq, ← hspl_eq, ← qTaylorNetInt_eq A 2 2 E hEpos.ne' s t] at hpoly_nn
  have hqeq : ((A : ℝ) + (2 : ℤ) * s + (2 : ℤ) * t) / E = (x + y - s₀) / s₀ := by
    rw [hdelta_eq]; norm_num
  rw [hqeq] at hpoly_nn
  have hbound : Dtot * (kCand x y - (target : ℝ)) ≥
      (pScale : ℝ) * 384000 * (E : ℝ) ^ 3 * (36 * (coeffDen : ℝ) * kSpline x y) +
      36 * (cRadNum : ℝ) * (pLoVal m₀ : ℝ) *
        (384000 * (E : ℝ) ^ 3 *
          (1 - alphaVal * ((x + y - s₀) / s₀) + alphaVal * (alphaVal + 1) / 2 * ((x + y - s₀) / s₀) ^ 2 -
            alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * ((x + y - s₀) / s₀) ^ 3)) -
      Kconst := by
    dsimp only [Dtot, Kconst, kCand]
    have hcr : (0 : ℝ) ≤ 36 * (cRadNum : ℝ) * (pScale : ℝ) * 384000 * (E : ℝ) ^ 3 := by
      dsimp [cRadNum, pScale]; positivity
    have hmul := mul_le_mul_of_nonneg_left hkRad_lb hcr
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have hps : (pScale : ℝ) ≠ 0 := by norm_num [pScale]
    have halg : 36 * (coeffDen : ℝ) * (pScale : ℝ) * 384000 * (E : ℝ) ^ 3 *
          (kSpline x y + (cRadNum : ℝ) / coeffDen * kRad x y - target) =
        (pScale : ℝ) * 384000 * (E : ℝ) ^ 3 * (36 * (coeffDen : ℝ) * kSpline x y) +
        (36 * (cRadNum : ℝ) * (pScale : ℝ) * 384000 * (E : ℝ) ^ 3) * kRad x y -
        36 * ((target : ℝ) * (coeffDen : ℝ) * (pScale : ℝ)) * 384000 * (E : ℝ) ^ 3 := by
      field_simp [hcd]
    have halg2 : (36 * (cRadNum : ℝ) * (pScale : ℝ) * 384000 * (E : ℝ) ^ 3) *
          (((pLoVal m₀ : ℝ) / pScale) *
            (1 - alphaVal * ((x + y - s₀) / s₀) + alphaVal * (alphaVal + 1) / 2 * ((x + y - s₀) / s₀) ^ 2 -
              alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * ((x + y - s₀) / s₀) ^ 3) -
            (rCutHi : ℝ) / pScale) =
        36 * (cRadNum : ℝ) * (pLoVal m₀ : ℝ) *
          (384000 * (E : ℝ) ^ 3 *
            (1 - alphaVal * ((x + y - s₀) / s₀) + alphaVal * (alphaVal + 1) / 2 * ((x + y - s₀) / s₀) ^ 2 -
              alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * ((x + y - s₀) / s₀) ^ 3)) -
        36 * ((cRadNum : ℝ) * (rCutHi : ℝ)) * 384000 * (E : ℝ) ^ 3 := by
      field_simp [hps]
    linarith
  have hsub_nn : 0 ≤ Dtot * (kCand x y - (target : ℝ)) := le_trans hpoly_nn hbound
  nlinarith

end C47aHardyLittlewoodUB

module

public import HardyLittlewoodMaximalUB.OperatorCertExtSound


@[expose] public section

namespace C47aHardyLittlewoodUB

private lemma getRow4_valid {j0 i0 aNum : ℤ} {dw : Nat} (hi0 : 0 ≤ i0)
    (hin : i0 * ((1 <<< dw : Nat) : ℤ) ≤ aNum ∧ aNum + 1 ≤ (i0 + 1) * ((1 <<< dw : Nat) : ℤ))
    {f0 f1L f1R : Row4} (hf0 : f0 = farRow4 j0 i0 0)
    (hf1 : dw = 0 ∨ (f1L = farRow4 j0 i0 1 ∧ f1R = farRow4 j0 i0 2)) :
    Row4Valid j0 aNum dw (getRow4 j0 i0 aNum dw f0 f1L f1R) := by
  unfold getRow4
  by_cases hdw : dw = 0
  · subst hdw; rw [hf0]
    simp only [beq_self_eq_true, ↓reduceIte]
    have haeq : aNum = i0 := by simp only [Nat.shiftLeft_eq, pow_zero, one_mul] at hin; omega
    subst haeq
    refine row4IvFromFar_valid hi0 (by norm_num) fun s hs1 hs2 => ?_
    refine ⟨by norm_num; linarith, by norm_num; linarith, ?_⟩
    push_cast; norm_num; ring
  · have hdw_b : (dw == 0) = false := by simp [hdw]
    simp only [hdw_b, Bool.false_eq_true, ↓reduceIte]
    rcases hf1 with h0 | ⟨rfl, rfl⟩
    · exact absurd h0 hdw
    · set D : ℤ := ((1 <<< (dw - 1) : Nat) : ℤ)
      have hD : (0 : ℤ) < D := by
        dsimp [D]
        have hpos : 0 < (1 <<< (dw - 1) : Nat) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
        exact Nat.cast_pos.mpr hpos
      have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
      have hp1 : ((1 <<< dw : Nat) : ℤ) = 2 * D := by
        have h : (1 <<< dw : Nat) = 2 * (1 <<< (dw - 1) : Nat) := by
          simp only [Nat.shiftLeft_eq, one_mul]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [show D = ((1 <<< (dw - 1) : Nat) : ℤ) from rfl, h, Nat.cast_mul]; rfl
      have hp2 : ((1 <<< (dw + 1) : Nat) : ℝ) = 4 * (D : ℝ) := by
        have h : (1 <<< (dw + 1) : Nat) = 4 * (1 <<< (dw - 1) : Nat) := by
          simp only [Nat.shiftLeft_eq, one_mul]
          rw [show dw + 1 = (dw - 1) + 2 by omega, pow_add]; ring
        have h1 : ((1 <<< (dw + 1) : Nat) : ℝ) = ((4 * (1 <<< (dw - 1) : Nat) : Nat) : ℝ) := congrArg Nat.cast h
        rw [show (D : ℝ) = ((1 <<< (dw - 1) : Nat) : ℝ) by dsimp [D]; exact Int.cast_natCast _]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
      split_ifs with hleft
      · refine row4IvFromFar_valid hi0 hD fun s hs1 hs2 => ?_
        have hlo : -D ≤ 2 * aNum + 1 - (4 * i0 + 1) * D - 1 := by
          have h1 := hin.1; rw [hp1, mul_left_comm] at h1
          have h2 : (4 * i0 + 1) * D = 4 * (i0 * D) + D := by ring
          omega
        have hhi : 2 * aNum + 1 - (4 * i0 + 1) * D + 1 ≤ D := by
          have hleft' : 2 * (aNum + 1) ≤ (2 * i0 + 1) * (2 * D) := by simpa [hp1] using hleft
          have h1 : (2 * i0 + 1) * (2 * D) = 4 * (i0 * D) + 2 * D := by ring
          have h2 : (4 * i0 + 1) * D = 4 * (i0 * D) + D := by ring
          omega
        refine ⟨?_, ?_, ?_⟩
        · rw [le_div_iff₀ hDR]
          have h1 : ((-D : ℤ) : ℝ) ≤ ((2 * aNum + 1 - (4 * i0 + 1) * D - 1 : ℤ) : ℝ) := Int.cast_le.mpr hlo
          simp only [Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
          linarith
        · rw [div_le_iff₀ hDR]
          have h1 : ((2 * aNum + 1 - (4 * i0 + 1) * D + 1 : ℤ) : ℝ) ≤ (D : ℝ) := Int.cast_le.mpr hhi
          simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
          linarith
        · rw [hp2]
          simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
          field_simp [hDR.ne']; ring
      · refine row4IvFromFar_valid hi0 hD fun s hs1 hs2 => ?_
        have hlo : -D ≤ 2 * aNum + 1 - (4 * i0 + 3) * D - 1 := by
          have hleft' : ¬(2 * (aNum + 1) ≤ (2 * i0 + 1) * (2 * D)) := by simpa [hp1] using hleft
          have h1 : (2 * i0 + 1) * (2 * D) = 4 * (i0 * D) + 2 * D := by ring
          have h2 : (4 * i0 + 3) * D = 4 * (i0 * D) + 3 * D := by ring
          omega
        have hhi : 2 * aNum + 1 - (4 * i0 + 3) * D + 1 ≤ D := by
          have h1 : aNum + 1 ≤ (i0 + 1) * (2 * D) := by simpa [hp1] using hin.2
          have h2 : (i0 + 1) * (2 * D) = 2 * (i0 * D) + 2 * D := by ring
          have h3 : (4 * i0 + 3) * D = 4 * (i0 * D) + 3 * D := by ring
          omega
        refine ⟨?_, ?_, ?_⟩
        · rw [le_div_iff₀ hDR]
          have h1 : ((-D : ℤ) : ℝ) ≤ ((2 * aNum + 1 - (4 * i0 + 3) * D - 1 : ℤ) : ℝ) := Int.cast_le.mpr hlo
          simp only [Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
          linarith
        · rw [div_le_iff₀ hDR]
          have h1 : ((2 * aNum + 1 - (4 * i0 + 3) * D + 1 : ℤ) : ℝ) ≤ (D : ℝ) := Int.cast_le.mpr hhi
          simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
          linarith
        · rw [hp2]
          simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
          field_simp [hDR.ne']; ring

lemma checkOpBox_sound {i j ax ay : ℤ} {dwx dwy lvl : Nat} {fx0 fx1L fx1R fy0 fy1L fy1R : Row4}
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hxin : i * ((1 <<< dwx : Nat) : ℤ) ≤ ax ∧ ax + 1 ≤ (i + 1) * ((1 <<< dwx : Nat) : ℤ))
    (hyin : j * ((1 <<< dwy : Nat) : ℤ) ≤ ay ∧ ay + 1 ≤ (j + 1) * ((1 <<< dwy : Nat) : ℤ))
    (hfx0 : fx0 = farRow4 j i 0) (hfx1 : dwx = 0 ∨ (fx1L = farRow4 j i 1 ∧ fx1R = farRow4 j i 2))
    (hfy0 : fy0 = farRow4 i j 0) (hfy1 : dwy = 0 ∨ (fy1L = farRow4 i j 1 ∧ fy1R = farRow4 i j 2))
    (hchk : checkOpBox i j ax dwx ay dwy lvl fx0 fx1L fx1R fy0 fy1L fy1R = true)
    {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hneR : x + y ≠ rVal)
    (hx1 : (ax : ℝ) / ((1 <<< dwx : Nat) : ℝ) ≤ x / hVal)
    (hx2 : x / hVal ≤ ((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ))
    (hy1 : (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) ≤ y / hVal)
    (hy2 : y / hVal ≤ ((ay + 1 : ℤ) : ℝ) / ((1 <<< dwy : Nat) : ℝ)) :
    0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  have hax0 : 0 ≤ ax := le_trans (mul_nonneg hi0 (by positivity)) hxin.1
  have hay0 : 0 ≤ ay := le_trans (mul_nonneg hj0 (by positivity)) hyin.1
  have hpX : (0 : ℝ) < ((1 <<< dwx : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpY : (0 : ℝ) < ((1 <<< dwy : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpX1 : ((1 <<< (dwx + 1) : Nat) : ℝ) = 2 * ((1 <<< dwx : Nat) : ℝ) := by
    simp only [Nat.shiftLeft_eq, one_mul, pow_succ']; push_cast; ring
  have hpY1 : ((1 <<< (dwy + 1) : Nat) : ℝ) = 2 * ((1 <<< dwy : Nat) : ℝ) := by
    simp only [Nat.shiftLeft_eq, one_mul, pow_succ']; push_cast; ring
  let s : ℝ := ((1 <<< (dwx + 1) : Nat) : ℝ) * (x / hVal) - (2 * ax + 1 : ℤ)
  let t : ℝ := ((1 <<< (dwy + 1) : Nat) : ℝ) * (y / hVal) - (2 * ay + 1 : ℤ)
  have hs1 : -1 ≤ s := by
    dsimp [s]; rw [hpX1]; push_cast
    have := (div_le_iff₀ hpX).mp hx1; linarith
  have hs2 : s ≤ 1 := by
    dsimp [s]; rw [hpX1]; push_cast
    have := (le_div_iff₀ hpX).mp hx2; push_cast at this; linarith
  have ht1 : -1 ≤ t := by
    dsimp [t]; rw [hpY1]; push_cast
    have := (div_le_iff₀ hpY).mp hy1; linarith
  have ht2 : t ≤ 1 := by
    dsimp [t]; rw [hpY1]; push_cast
    have := (le_div_iff₀ hpY).mp hy2; push_cast at this; linarith
  have hxEq : (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal = x := by
    dsimp [s]; field_simp [hVal_pos.ne', (by rw [hpX1]; positivity : ((1 <<< (dwx + 1) : Nat) : ℝ) ≠ 0)]; ring
  have hyEq : (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal = y := by
    dsimp [t]; field_simp [hVal_pos.ne', (by rw [hpY1]; positivity : ((1 <<< (dwy + 1) : Nat) : ℝ) ≠ 0)]; ring
  rw [← hxEq] at hx0 hneR ⊢
  rw [← hyEq] at hy0 hneR ⊢
  unfold checkOpBox at hchk; dsimp only at hchk
  split_ifs at hchk with hfast hlvl
  · rw [Bool.or_eq_true] at hfast
    obtain ⟨C, hCiv, hCle⟩ := buildSplineNet_sound hxin hyin
      (getRow4_valid hi0 hxin hfx0 hfx1) (getRow4_valid hj0 hyin hfy0 hfy1)
    have hCm : ∀ k l : Fin 4, ((net4Get (mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy _ _)) k l).1 : ℝ) / opScale ≤ C k l ∧
        C k l ≤ ((net4Get (mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy _ _)) k l).2 : ℝ) / opScale := fun k l => by
      rw [net4Get_mkNet4Iv]; exact hCiv k l
    rcases hfast with hint | hnon
    · simpa only [Nat.cast_zero] using checkOpInterior_sound hax0 hay0 hCm hint hs1 hs2 ht1 ht2 hx0 hy0 (hCle hs1 hs2 ht1 ht2)
    · simpa only [Nat.cast_zero] using checkOpNonInterior_sound hax0 hay0 hCm hnon hs1 hs2 ht1 ht2 hx0 hy0 hneR (hCle hs1 hs2 ht1 ht2)
  · obtain ⟨C, hCiv, hCle⟩ := buildSplineNet_sound hxin hyin
      (exactRow4Iv_valid j ax dwx) (exactRow4Iv_valid i ay dwy)
    have hCm : ∀ k l : Fin 4, ((net4Get (mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy _ _)) k l).1 : ℝ) / opScale ≤ C k l ∧
        C k l ≤ ((net4Get (mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy _ _)) k l).2 : ℝ) / opScale := fun k l => by
      rw [net4Get_mkNet4Iv]; exact hCiv k l
    simpa only [Nat.cast_zero] using checkOpInterior_sound hax0 hay0 hCm hchk hs1 hs2 ht1 ht2 hx0 hy0 (hCle hs1 hs2 ht1 ht2)

private lemma absurd_op_strict_diag {ax ay : ℤ} {dwx dwy : Nat}
    (hdiag : (ax + 1) * ((1 <<< dwy : Nat) : ℤ) < ay * ((1 <<< dwx : Nat) : ℤ))
    {x y : ℝ} (hyx : y ≤ x)
    (hx2 : x / hVal ≤ ((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ))
    (hy1 : (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) ≤ y / hVal) : False := by
  have hpX : (0 : ℝ) < ((1 <<< dwx : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpY : (0 : ℝ) < ((1 <<< dwy : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hd : (((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ)) < (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) := by
    rw [div_lt_div_iff₀ hpX hpY]
    have h1 : (((ax + 1) * ((1 <<< dwy : Nat) : ℤ) : ℤ) : ℝ) < ((ay * ((1 <<< dwx : Nat) : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hdiag
    convert h1 using 1 <;> simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_one]
  have hle : y / hVal ≤ x / hVal := div_le_div_of_nonneg_right hyx hVal_pos.le
  linarith

lemma checkOpRec_sound {i j : ℤ} (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) :
    ∀ (fuel : Nat) {ax ay : ℤ} {dwx dwy lvl : Nat},
      i * ((1 <<< dwx : Nat) : ℤ) ≤ ax ∧ ax + 1 ≤ (i + 1) * ((1 <<< dwx : Nat) : ℤ) →
      j * ((1 <<< dwy : Nat) : ℤ) ≤ ay ∧ ay + 1 ≤ (j + 1) * ((1 <<< dwy : Nat) : ℤ) →
      checkOpRec i j (farRow4 j i 0) (farRow4 j i 1) (farRow4 j i 2)
        (farRow4 i j 0) (farRow4 i j 1) (farRow4 i j 2) fuel ax dwx ay dwy lvl = true →
      ∀ {x y : ℝ}, 0 < y → y ≤ x → x + y ≠ rVal →
        (ax : ℝ) / ((1 <<< dwx : Nat) : ℝ) ≤ x / hVal →
        x / hVal ≤ ((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ) →
        (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) ≤ y / hVal →
        y / hVal ≤ ((ay + 1 : ℤ) : ℝ) / ((1 <<< dwy : Nat) : ℝ) →
        0 ≤ aOp (fun a => kCand a.1 a.2) x y
  | 0, ax, ay, dwx, dwy, lvl, hxin, hyin, hchk, x, y, hy0, hyx, hneR, hx1, hx2, hy1, hy2 => by
      unfold checkOpRec at hchk
      rw [Bool.or_eq_true, decide_eq_true_iff] at hchk
      rcases hchk with hdiag | hbox
      · exact False.elim (absurd_op_strict_diag hdiag hyx hx2 hy1)
      · exact checkOpBox_sound hi0 hj0 hxin hyin rfl (Or.inr ⟨rfl, rfl⟩) rfl (Or.inr ⟨rfl, rfl⟩)
          hbox (lt_of_lt_of_le hy0 hyx) hy0 hneR hx1 hx2 hy1 hy2
  | fuel + 1, ax, ay, dwx, dwy, lvl, hxin, hyin, hchk, x, y, hy0, hyx, hneR, hx1, hx2, hy1, hy2 => by
      unfold checkOpRec at hchk
      split_ifs at hchk with hdiag hbox hsplit
      · exact False.elim (absurd_op_strict_diag hdiag hyx hx2 hy1)
      · exact checkOpBox_sound hi0 hj0 hxin hyin rfl (Or.inr ⟨rfl, rfl⟩) rfl (Or.inr ⟨rfl, rfl⟩)
          hbox (lt_of_lt_of_le hy0 hyx) hy0 hneR hx1 hx2 hy1 hy2
      · rw [Bool.and_eq_true] at hchk
        have hpX1 : ((1 <<< (dwx + 1) : Nat) : ℤ) = 2 * ((1 <<< dwx : Nat) : ℤ) := by
          have h : (1 <<< (dwx + 1) : Nat) = 2 * (1 <<< dwx : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
          have h' : ((1 <<< (dwx + 1) : Nat) : ℤ) = ((2 * (1 <<< dwx : Nat) : Nat) : ℤ) := congrArg Nat.cast h
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
        have hpX1R : ((1 <<< (dwx + 1) : Nat) : ℝ) = 2 * ((1 <<< dwx : Nat) : ℝ) := by
          have h : (1 <<< (dwx + 1) : Nat) = 2 * (1 <<< dwx : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
          have h' : ((1 <<< (dwx + 1) : Nat) : ℝ) = ((2 * (1 <<< dwx : Nat) : Nat) : ℝ) := congrArg Nat.cast h
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
        let mid : ℝ := ((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ)
        rcases le_total (x / hVal) mid with hm | hm
        · refine checkOpRec_sound hi0 hj0 fuel ⟨by rw [hpX1, mul_left_comm]; omega, by rw [hpX1, mul_left_comm]; omega⟩ hyin
            hchk.1 hy0 hyx hneR ?_ hm hy1 hy2
          rw [hpX1R]; push_cast; linarith [show (2 * (ax : ℝ)) / (2 * ((1 <<< dwx : Nat) : ℝ)) = (ax : ℝ) / ((1 <<< dwx : Nat) : ℝ) by ring]
        · refine checkOpRec_sound hi0 hj0 fuel ⟨by rw [hpX1, mul_left_comm]; omega, by rw [hpX1, mul_left_comm]; omega⟩ hyin
            hchk.2 hy0 hyx hneR hm ?_ hy1 hy2
          rw [hpX1R]; push_cast
          have h2 : (2 * (ax : ℝ) + 1 + 1) / (2 * ((1 <<< dwx : Nat) : ℝ)) = ((ax : ℝ) + 1) / ((1 <<< dwx : Nat) : ℝ) := by ring
          push_cast at hx2; linarith
      · rw [Bool.and_eq_true] at hchk
        have hpY1 : ((1 <<< (dwy + 1) : Nat) : ℤ) = 2 * ((1 <<< dwy : Nat) : ℤ) := by
          have h : (1 <<< (dwy + 1) : Nat) = 2 * (1 <<< dwy : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
          have h' : ((1 <<< (dwy + 1) : Nat) : ℤ) = ((2 * (1 <<< dwy : Nat) : Nat) : ℤ) := congrArg Nat.cast h
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
        have hpY1R : ((1 <<< (dwy + 1) : Nat) : ℝ) = 2 * ((1 <<< dwy : Nat) : ℝ) := by
          have h : (1 <<< (dwy + 1) : Nat) = 2 * (1 <<< dwy : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
          have h' : ((1 <<< (dwy + 1) : Nat) : ℝ) = ((2 * (1 <<< dwy : Nat) : Nat) : ℝ) := congrArg Nat.cast h
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
        let mid : ℝ := ((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ)
        rcases le_total (y / hVal) mid with hm | hm
        · refine checkOpRec_sound hi0 hj0 fuel hxin ⟨by rw [hpY1, mul_left_comm]; omega, by rw [hpY1, mul_left_comm]; omega⟩
            hchk.1 hy0 hyx hneR hx1 hx2 ?_ hm
          rw [hpY1R]; push_cast; linarith [show (2 * (ay : ℝ)) / (2 * ((1 <<< dwy : Nat) : ℝ)) = (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) by ring]
        · refine checkOpRec_sound hi0 hj0 fuel hxin ⟨by rw [hpY1, mul_left_comm]; omega, by rw [hpY1, mul_left_comm]; omega⟩
            hchk.2 hy0 hyx hneR hx1 hx2 hm ?_
          rw [hpY1R]; push_cast
          have h2 : (2 * (ay : ℝ) + 1 + 1) / (2 * ((1 <<< dwy : Nat) : ℝ)) = ((ay : ℝ) + 1) / ((1 <<< dwy : Nat) : ℝ) := by ring
          push_cast at hy2; linarith

lemma checkOpCell_sound {i j : Nat} (hchk : checkOpCell i j = true)
    {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hneR : x + y ≠ rVal)
    (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1)
    (hy1 : (j : ℝ) ≤ y / hVal) (hy2 : y / hVal ≤ (j : ℝ) + 1) :
    0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  unfold checkOpCell at hchk; dsimp only at hchk
  split_ifs at hchk with hskip hbox0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hskip
    have hsp0 : kSpline x y = 0 := by
      rw [kSpline_local_eq (i := (i : ℤ)) (j := (j : ℤ)) (by exact_mod_cast hx1) (by exact_mod_cast hx2)
        (by exact_mod_cast hy1) (by exact_mod_cast hy2)]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      have h1 := allRange_spec _ 2 0 4 (by norm_num) hskip.2 m.1 (Nat.zero_le _) m.2
      have h0 := of_decide_eq_true (allRange_spec _ 2 0 4 (by norm_num) h1 n.1 (Nat.zero_le _) n.2)
      simp [h0]
    have hrad0 : kRad x y = 0 := by
      have hsum : rVal ≤ |x| + |y| := by
        rw [abs_of_pos hx0, abs_of_pos hy0]
        have hh : hVal = 1 / 64 := by norm_num [hVal, hInv]
        have h1 : (33 : ℝ) * 64 ≤ 20 * ((i : ℝ) + j) := by exact_mod_cast hskip.1
        dsimp [rVal]; rw [hh] at hx1 hy1; linarith
      dsimp only [kRad]
      by_cases hle : |x| + |y| ≤ rVal
      · have heq : |x| + |y| = rVal := le_antisymm hle hsum
        have hne0 : ¬(x = 0 ∧ y = 0) := fun h => hx0.ne' h.1
        simp [hne0, heq]
      · simp [hle]
    exact aOp_kCand_nonneg_of_kCand_zero hx0 hy0 (by simp [kCand, hsp0, hrad0])
  · refine checkOpBox_sound (i := (i : ℤ)) (j := (j : ℤ)) (ax := (i : ℤ)) (ay := (j : ℤ)) (dwx := 0) (dwy := 0) (lvl := 0)
      (by omega) (by omega) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ rfl (Or.inl rfl) rfl (Or.inl rfl)
      hbox0 hx0 hy0 hneR (by simpa using hx1) (by simpa using hx2) (by simpa using hy1) (by simpa using hy2)
  · rw [Bool.and_eq_true] at hchk
    let mid : ℝ := ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / 2
    rcases le_total (x / hVal) mid with hm | hm
    · refine checkOpRec_sound (i := (i : ℤ)) (j := (j : ℤ)) (by omega) (by omega) 11
        (ax := 2 * (i : ℤ)) (ay := (j : ℤ)) (dwx := 1) (dwy := 0) (lvl := 1)
        ⟨by simp; omega, by simp; omega⟩ ⟨by simp, by simp⟩ hchk.1 hy0 hyx hneR
        (by simp; linarith) (by simpa [mid] using hm) (by simpa using hy1) (by simpa using hy2)
    · refine checkOpRec_sound (i := (i : ℤ)) (j := (j : ℤ)) (by omega) (by omega) 11
        (ax := 2 * (i : ℤ) + 1) (ay := (j : ℤ)) (dwx := 1) (dwy := 0) (lvl := 1)
        ⟨by simp; omega, by simp; omega⟩ ⟨by simp, by simp⟩ hchk.2 hy0 hyx hneR
        (by simpa [mid] using hm) (by simp; linarith) (by simpa using hy1) (by simpa using hy2)

end C47aHardyLittlewoodUB

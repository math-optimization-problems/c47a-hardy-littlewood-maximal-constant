module

public import HardyLittlewoodMaximalUB.ObstacleCert


@[expose] public section

namespace C47aHardyLittlewoodUB

def checkCoeffNonnegRow (j : Nat) : Bool :=
  allRange (fun i =>
    if (48 ≤ i + j && i + j ≤ 77) || (103 ≤ i + j && i + j ≤ 132) then
      decide (0 ≤ coeffScaled (i : ℤ) (j : ℤ))
    else true) 9 j (133 - 2 * j)

private theorem coeff_nonneg_rows_0_22 : allRange checkCoeffNonnegRow 6 0 23 = true := by decide +kernel
private theorem coeff_nonneg_rows_23_44 : allRange checkCoeffNonnegRow 6 23 22 = true := by decide +kernel
private theorem coeff_nonneg_rows_45_66 : allRange checkCoeffNonnegRow 6 45 22 = true := by decide +kernel

private lemma coeffScaled_nonneg_of_band {m n : ℤ}
    (hband : (48 ≤ |m| + |n| ∧ |m| + |n| ≤ 77) ∨ 103 ≤ |m| + |n|) :
    0 ≤ coeffScaled m n := by
  let am : Nat := m.natAbs
  let an : Nat := n.natAbs
  let i : Nat := max am an
  let j : Nat := min am an
  have hsum : i + j = am + an := max_add_min am an
  have hji : j ≤ i := min_le_max
  have hsum_int : ((am + an : Nat) : ℤ) = |m| + |n| := by
    rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
  by_cases hgt : 132 < i + j
  · have h0 : coeffScaled m n = 0 := coeffScaled_eq_zero_of_sum_gt (by dsimp [nSup]; omega)
    rw [h0]
  · have hle132 : i + j ≤ 132 := by omega
    have hj67 : j < 67 := by omega
    have hrow : checkCoeffNonnegRow j = true := by
      by_cases h1 : j < 23
      · exact allRange_spec checkCoeffNonnegRow 5 0 23 (by norm_num) coeff_nonneg_rows_0_22 j (Nat.zero_le _) h1
      · by_cases h2 : j < 45
        · exact allRange_spec checkCoeffNonnegRow 5 23 22 (by norm_num) coeff_nonneg_rows_23_44 j (by omega) h2
        · exact allRange_spec checkCoeffNonnegRow 5 45 22 (by norm_num) coeff_nonneg_rows_45_66 j (by omega) hj67
    have hcell := allRange_spec _ 8 j (133 - 2 * j) (by omega) hrow i hji (by omega)
    have hcond : ((48 ≤ i + j && i + j ≤ 77) || (103 ≤ i + j && i + j ≤ 132)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [hcond, ↓reduceIte] at hcell
    have hnn : 0 ≤ coeffScaled (i : ℤ) (j : ℤ) := of_decide_eq_true hcell
    have heq : coeffScaled m n = coeffScaled (i : ℤ) (j : ℤ) := by
      dsimp only [coeffScaled]
      simp only [Int.natAbs_natCast, max_eq_left hji, min_eq_right hji]
      rfl
    rw [heq]; exact hnn

private lemma kSpline_zero_of_sum_ge {x y : ℝ} (hsum : 136 * hVal ≤ |x| + |y|) :
    kSpline x y = 0 := by
  dsimp only [kSpline]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
  by_cases hm : 2 ≤ |x / hVal - m|
  · rw [bspline1D_zero_of_abs_ge_two hm, mul_zero, zero_mul]
  · by_cases hn : 2 ≤ |y / hVal - n|
    · rw [bspline1D_zero_of_abs_ge_two hn, mul_zero]
    · push Not at hm hn
      have h1 : |x| / hVal - |(m : ℝ)| < 2 := by
        have := abs_sub_abs_le_abs_sub (x / hVal) (m : ℝ)
        rw [abs_div, abs_of_pos hVal_pos] at this
        linarith [le_abs_self (|x| / hVal - |(m : ℝ)|)]
      have h2 : |y| / hVal - |(n : ℝ)| < 2 := by
        have := abs_sub_abs_le_abs_sub (y / hVal) (n : ℝ)
        rw [abs_div, abs_of_pos hVal_pos] at this
        linarith [le_abs_self (|y| / hVal - |(n : ℝ)|)]
      have hdiv : 136 ≤ |x| / hVal + |y| / hVal := by
        rw [← add_div, le_div_iff₀ hVal_pos]; exact hsum
      have hmn : (132 : ℝ) < |(m : ℝ)| + |(n : ℝ)| := by linarith
      have hmnZ : (nSup : ℤ) < |m| + |n| := by
        dsimp [nSup]; exact_mod_cast hmn
      rw [coeffScaled_eq_zero_of_sum_gt hmnZ, Int.cast_zero, zero_div, zero_mul, zero_mul]

def checkC2Cell (i j : Nat) : Bool :=
  let allNN : Bool :=
    allRange (fun m => allRange (fun n =>
      decide (0 ≤ coeffScaled ((i : ℤ) + (m : ℤ) - 1) ((j : ℤ) + (n : ℤ) - 1))) 3 0 4) 3 0 4
  if allNN then true
  else checkSqRec 12 (i : ℤ) (j : ℤ) 0 1 1 0 1 1 0 true

def checkC2BandRow (j : Nat) : Bool :=
  let lo := max j (74 - j)
  let hi := 105 - j
  if hi ≤ lo then true
  else allRange (fun i => checkC2Cell i j) 7 lo (hi - lo)

private theorem c2_band_rows_0_26 : allRange checkC2BandRow 6 0 27 = true := by decide +kernel
private theorem c2_band_rows_27_52 : allRange checkC2BandRow 6 27 26 = true := by decide +kernel

private lemma kRad_nonneg' (x y : ℝ) : 0 ≤ kRad x y := by
  dsimp only [kRad]
  split_ifs with h1 h2
  · exact le_rfl
  · have hpos : 0 < |x| + |y| := by
      rcases not_and_or.mp h2 with hx | hy
      · linarith [abs_pos.mpr hx, abs_nonneg y]
      · linarith [abs_pos.mpr hy, abs_nonneg x]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith [alphaVal_pos]))
  · exact le_rfl

private lemma kCand_nonneg_of_cell_allNN {i j : ℤ} {x y : ℝ}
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

private lemma kCand_nonneg_octant_gt1 {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hgt1 : 1 < x + y) :
    0 ≤ kCand x y := by
  have hx0 : 0 ≤ x := le_trans hy0 hyx
  by_cases hout : 136 * hVal ≤ |x| + |y|
  · dsimp only [kCand]
    rw [kSpline_zero_of_sum_ge hout, zero_add]
    exact mul_nonneg (by dsimp [cRadNum, coeffDen]; positivity) (kRad_nonneg' x y)
  · push Not at hout
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hout
    let i : Nat := ⌊x / hVal⌋₊
    let j : Nat := ⌊y / hVal⌋₊
    have hi1 : (i : ℝ) ≤ x / hVal := Nat.floor_le (div_nonneg hx0 hVal_pos.le)
    have hi2 : x / hVal ≤ (i : ℝ) + 1 := (Nat.lt_floor_add_one (x / hVal)).le
    have hj1 : (j : ℝ) ≤ y / hVal := Nat.floor_le (div_nonneg hy0 hVal_pos.le)
    have hj2 : y / hVal ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one (y / hVal)).le
    have hji : j ≤ i := Nat.floor_mono (div_le_div_of_nonneg_right hyx hVal_pos.le)
    have hxy64 : 64 < x / hVal + y / hVal := by
      have hh : hVal = 1 / 64 := by norm_num [hVal, hInv]
      rw [hh]; linarith
    have hij_ge : 62 ≤ i + j := by
      have h1 : (62 : ℝ) < ((i + j + 1 : Nat) : ℝ) := by push_cast; linarith
      have h2 : 62 < i + j + 1 := by exact_mod_cast h1
      omega
    have hij_lt : i + j < 136 := by
      have : ((i + j : Nat) : ℝ) < 136 := by
        have h1 : x / hVal + y / hVal < 136 := by
          rw [← add_div, div_lt_iff₀ hVal_pos]; exact hout
        push_cast; linarith
      exact_mod_cast this
    by_cases hband : 74 ≤ i + j ∧ i + j ≤ 104
    · have hj53 : j < 53 := by omega
      have hrow : checkC2BandRow j = true := by
        by_cases h1 : j < 27
        · exact allRange_spec checkC2BandRow 5 0 27 (by norm_num) c2_band_rows_0_26 j (Nat.zero_le _) h1
        · exact allRange_spec checkC2BandRow 5 27 26 (by norm_num) c2_band_rows_27_52 j (by omega) hj53
      unfold checkC2BandRow at hrow
      have hlo_lt : max j (74 - j) < 105 - j := by omega
      dsimp only at hrow
      rw [ite_eq_right (not_le_of_gt hlo_lt)] at hrow
      have hcell := allRange_spec (fun i => checkC2Cell i j) 6 (max j (74 - j)) (105 - j - max j (74 - j))
        (by omega) hrow i (by omega) (by omega)
      unfold checkC2Cell at hcell
      dsimp only at hcell
      split_ifs at hcell with hall
      · refine kCand_nonneg_of_cell_allNN (i := (i : ℤ)) (j := (j : ℤ))
          (by exact_mod_cast hi1) (by exact_mod_cast hi2) (by exact_mod_cast hj1) (by exact_mod_cast hj2)
          fun m n => by
            have h1 := allRange_spec _ 2 0 4 (by norm_num) hall m.1 (Nat.zero_le _) m.2
            exact of_decide_eq_true (allRange_spec _ 2 0 4 (by norm_num) h1 n.1 (Nat.zero_le _) n.2)
      · have hres := checkSqRec_sound 12 (i := (i : ℤ)) (j := (j : ℤ))
          (ax := 0) (wx := 1) (Dx := 1) (ay := 0) (wy := 1) (Dy := 1) (target := 0) (splOk := true)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hcell hy0 hyx (by linarith) (by simpa using hi1) (by simpa using hi2)
          (by simpa using hj1) (by simpa using hj2)
        simpa using hres
    · refine kCand_nonneg_of_cell_allNN (i := (i : ℤ)) (j := (j : ℤ))
        (by exact_mod_cast hi1) (by exact_mod_cast hi2) (by exact_mod_cast hj1) (by exact_mod_cast hj2) fun m n => ?_
      refine coeffScaled_nonneg_of_band ?_
      have hm_lt : (m : ℕ) ≤ 3 := Nat.le_of_lt_succ m.2
      have hn_lt : (n : ℕ) ≤ 3 := Nat.le_of_lt_succ n.2
      have h1_lo : (i : ℤ) - 1 ≤ |(i : ℤ) + (m : ℕ) - 1| :=
        le_trans (by omega) (le_abs_self _)
      have h1_hi : |(i : ℤ) + (m : ℕ) - 1| ≤ (i : ℤ) + 2 := abs_le.mpr ⟨by omega, by omega⟩
      have h2_lo : (j : ℤ) - 1 ≤ |(j : ℤ) + (n : ℕ) - 1| :=
        le_trans (by omega) (le_abs_self _)
      have h2_hi : |(j : ℤ) + (n : ℕ) - 1| ≤ (j : ℤ) + 2 := abs_le.mpr ⟨by omega, by omega⟩
      by_cases hlt74 : i + j < 74
      · left; omega
      · right; omega

theorem kCand_cert_C2 :
    ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 ≤ kCand x y := by
  intro x y hne
  by_cases h1 : |x| + |y| ≤ 1
  · have hmem : (x, y) ∈ diamondBall (0 : ℝ × ℝ) 1 := by
      simpa [diamondBall] using h1
    linarith [kCand_cert_C4 x y hmem hne]
  · push Not at h1
    have habs_eq : kCand x y = kCand |x| |y| := by
      rcases abs_choice x with hx | hx <;> rcases abs_choice y with hy | hy
      · rw [hx, hy]
      · rw [hx, hy, kCand_neg_snd]
      · rw [hx, hy, kCand_neg_fst]
      · rw [hx, hy, kCand_neg_fst, kCand_neg_snd]
    rw [habs_eq]
    rcases le_total |y| |x| with hle | hle
    · exact kCand_nonneg_octant_gt1 (abs_nonneg y) hle h1
    · rw [← kCand_swap]
      exact kCand_nonneg_octant_gt1 (abs_nonneg x) hle (by linarith)

end C47aHardyLittlewoodUB

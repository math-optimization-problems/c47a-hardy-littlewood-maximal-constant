module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
public import HardyLittlewoodMaximalUB.OperatorShard0
public import HardyLittlewoodMaximalUB.OperatorShard1
public import HardyLittlewoodMaximalUB.OperatorShard2
public import HardyLittlewoodMaximalUB.OperatorShard3
public import HardyLittlewoodMaximalUB.OperatorShard4
public import HardyLittlewoodMaximalUB.OperatorShard5
public import HardyLittlewoodMaximalUB.OperatorShard6
public import HardyLittlewoodMaximalUB.OperatorShard7
public import HardyLittlewoodMaximalUB.OperatorShard8
public import HardyLittlewoodMaximalUB.OperatorShard9
public import HardyLittlewoodMaximalUB.OperatorShard10
public import HardyLittlewoodMaximalUB.OperatorShard11
public import HardyLittlewoodMaximalUB.OperatorShard12
public import HardyLittlewoodMaximalUB.OperatorShard13
public import HardyLittlewoodMaximalUB.OperatorShard14
public import HardyLittlewoodMaximalUB.OperatorShard15


@[expose] public section

namespace C47aHardyLittlewoodUB

private lemma checkOpFlatPlan_all_valid {idx : Nat} (hidx : idx < 4692) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 37
  · exact opShard0_valid idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 61
    · exact opShard1_valid idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 214
      · exact opShard2_valid idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 462
        · exact opShard3_valid idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 754
          · exact opShard4_valid idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 1050
            · exact opShard5_valid idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 1167
              · exact opShard6_valid idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 1577
                · exact opShard7_valid idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 2043
                  · exact opShard8_valid idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 2404
                    · exact opShard9_valid idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 2894
                      · exact opShard10_valid idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 3312
                        · exact opShard11_valid idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 3706
                          · exact opShard12_valid idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 3940
                            · exact opShard13_valid idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 4148
                              · exact opShard14_valid idx (by omega) (by omega)
                              ·
                                exact opShard15_valid idx (by omega) (by omega)

private lemma checkOpCellPlan_all_valid {i j : Nat} (hji : j ≤ i) (hsum : i + j < 136) :
    checkOpCellPlan i j = true := by
  have hlt : cellFlat i j < 4692 := by
    unfold cellFlat
    have hj68 : j < 68 := by omega
    zify [show j ≤ 137 by omega, hji]
    nlinarith
  have hf := checkOpFlatPlan_all_valid hlt
  unfold checkOpFlatPlan at hf
  rw [cellOfFlat_cellFlat hji hsum] at hf
  exact hf

private lemma aOp_kCand_nonneg_octant {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hneR : x + y ≠ rVal) :
    0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  by_cases hout : 136 * hVal ≤ x + y
  · have hsp0 : kSpline x y = 0 := by
      have h1 : 136 * hVal ≤ |x| + |y| := by rw [abs_of_pos hx0, abs_of_pos hy0]; exact hout
      dsimp only [kSpline]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      by_cases hm : 2 ≤ |x / hVal - m|
      · rw [bspline1D_zero_of_abs_ge_two hm, mul_zero, zero_mul]
      · by_cases hn : 2 ≤ |y / hVal - n|
        · rw [bspline1D_zero_of_abs_ge_two hn, mul_zero]
        · push Not at hm hn
          have h1x : |x| / hVal - |(m : ℝ)| < 2 := by
            have := abs_sub_abs_le_abs_sub (x / hVal) (m : ℝ)
            rw [abs_div, abs_of_pos hVal_pos] at this
            linarith [le_abs_self (|x| / hVal - |(m : ℝ)|)]
          have h2y : |y| / hVal - |(n : ℝ)| < 2 := by
            have := abs_sub_abs_le_abs_sub (y / hVal) (n : ℝ)
            rw [abs_div, abs_of_pos hVal_pos] at this
            linarith [le_abs_self (|y| / hVal - |(n : ℝ)|)]
          have hdiv : 136 ≤ |x| / hVal + |y| / hVal := by
            rw [← add_div, le_div_iff₀ hVal_pos]; exact h1
          have hmn : (nSup : ℤ) < |m| + |n| := by
            dsimp [nSup]; exact_mod_cast (by linarith : (132 : ℝ) < |(m : ℝ)| + |(n : ℝ)|)
          rw [coeffScaled_eq_zero_of_sum_gt hmn, Int.cast_zero, zero_div, zero_mul, zero_mul]
    have hrad0 : kRad x y = 0 := by
      have hr : rVal < |x| + |y| := by
        rw [abs_of_pos hx0, abs_of_pos hy0]
        have : rVal < 136 * hVal := by norm_num [rVal, hVal, hInv]
        linarith
      dsimp only [kRad]; simp [not_le_of_gt hr]
    exact aOp_kCand_nonneg_of_kCand_zero hx0 hy0 (by simp [kCand, hsp0, hrad0])
  · push Not at hout
    let i : Nat := ⌊x / hVal⌋₊
    let j : Nat := ⌊y / hVal⌋₊
    have hi1 : (i : ℝ) ≤ x / hVal := Nat.floor_le (div_nonneg hx0.le hVal_pos.le)
    have hi2 : x / hVal ≤ (i : ℝ) + 1 := (Nat.lt_floor_add_one (x / hVal)).le
    have hj1 : (j : ℝ) ≤ y / hVal := Nat.floor_le (div_nonneg hy0.le hVal_pos.le)
    have hj2 : y / hVal ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one (y / hVal)).le
    have hji : j ≤ i := Nat.floor_mono (div_le_div_of_nonneg_right hyx hVal_pos.le)
    have hsum : i + j < 136 := by
      have h1 : x / hVal + y / hVal < 136 := by
        rw [← add_div, div_lt_iff₀ hVal_pos]; exact hout
      have h2 : ((i + j : Nat) : ℝ) < 136 := by push_cast; linarith
      exact_mod_cast h2
    exact checkOpCellPlan_sound hsum (checkOpCellPlan_all_valid hji hsum) hy0 hyx hneR hi1 hi2 hj1 hj2

theorem kCand_cert_C1 :
    ∀ x y : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  intro x y hx hy hneR
  rcases le_total y x with hle | hle
  · exact aOp_kCand_nonneg_octant hy hle hneR
  · have hswap : aOp (fun a => kCand a.1 a.2) y x = aOp (fun a => kCand a.1 a.2) x y := by
      dsimp only [aOp, hyOp, hxOp, hxIntegrand]
      simp_rw [kCand_swap]; ring
    rw [← hswap]
    exact aOp_kCand_nonneg_octant hx hle (fun h => hneR (by linarith))

end C47aHardyLittlewoodUB

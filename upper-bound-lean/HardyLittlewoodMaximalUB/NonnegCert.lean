module

public import HardyLittlewoodMaximalUB.NonnegShard0
public import HardyLittlewoodMaximalUB.NonnegShard1
public import HardyLittlewoodMaximalUB.NonnegShard2
public import HardyLittlewoodMaximalUB.NonnegShard3
public import HardyLittlewoodMaximalUB.NonnegShard4
public import HardyLittlewoodMaximalUB.NonnegShard5
public import HardyLittlewoodMaximalUB.NonnegShard6
public import HardyLittlewoodMaximalUB.NonnegShard7


@[expose] public section

namespace C47aHardyLittlewoodUB

def checkCoeffNonnegRow (j : Nat) : Bool :=
  allRange (fun i =>
    if (48 ≤ i + j && i + j ≤ 77) || (108 ≤ i + j && i + j ≤ 160) then
      decide (0 ≤ coeffScaled (i : ℤ) (j : ℤ))
    else true) 9 j (161 - 2 * j)

private theorem coeff_nonneg_rows_0_19 : allRange checkCoeffNonnegRow 6 0 20 = true := by decide +kernel
private theorem coeff_nonneg_rows_20_39 : allRange checkCoeffNonnegRow 6 20 20 = true := by decide +kernel
private theorem coeff_nonneg_rows_40_59 : allRange checkCoeffNonnegRow 6 40 20 = true := by decide +kernel
private theorem coeff_nonneg_rows_60_80 : allRange checkCoeffNonnegRow 6 60 21 = true := by decide +kernel

private lemma coeffScaled_nonneg_of_band {m n : ℤ}
    (hband : (48 ≤ |m| + |n| ∧ |m| + |n| ≤ 77) ∨ 108 ≤ |m| + |n|) :
    0 ≤ coeffScaled m n := by
  let am : Nat := m.natAbs
  let an : Nat := n.natAbs
  let i : Nat := max am an
  let j : Nat := min am an
  have hsum : i + j = am + an := max_add_min am an
  have hji : j ≤ i := min_le_max
  have hsum_int : ((am + an : Nat) : ℤ) = |m| + |n| := by
    rw [Nat.cast_add, Int.natCast_natAbs, Int.natCast_natAbs]
  by_cases hgt : 160 < i + j
  · have h0 : coeffScaled m n = 0 := coeffScaled_eq_zero_of_sum_gt (by dsimp [nSup]; omega)
    rw [h0]
  · have hle160 : i + j ≤ 160 := by omega
    have hj81 : j < 81 := by omega
    have hrow : checkCoeffNonnegRow j = true := by
      by_cases h1 : j < 20
      · exact allRange_spec checkCoeffNonnegRow 5 0 20 (by norm_num) coeff_nonneg_rows_0_19 j (Nat.zero_le _) h1
      · by_cases h2 : j < 40
        · exact allRange_spec checkCoeffNonnegRow 5 20 20 (by norm_num) coeff_nonneg_rows_20_39 j (by omega) h2
        · by_cases h3 : j < 60
          · exact allRange_spec checkCoeffNonnegRow 5 40 20 (by norm_num) coeff_nonneg_rows_40_59 j (by omega) h3
          · exact allRange_spec checkCoeffNonnegRow 5 60 21 (by norm_num) coeff_nonneg_rows_60_80 j (by omega) hj81
    have hcell := allRange_spec _ 8 j (161 - 2 * j) (by omega) hrow i hji (by omega)
    have hcond : ((48 ≤ i + j && i + j ≤ 77) || (108 ≤ i + j && i + j ≤ 160)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [hcond, ↓reduceIte] at hcell
    have hnn : 0 ≤ coeffScaled (i : ℤ) (j : ℤ) := of_decide_eq_true hcell
    have heq : coeffScaled m n = coeffScaled (i : ℤ) (j : ℤ) := by
      dsimp only [coeffScaled]
      simp only [Int.natAbs_natCast, max_eq_left hji, min_eq_right hji]
      rfl
    rw [heq]; exact hnn

private lemma kSpline_zero_of_sum_ge {x y : ℝ} (hsum : 164 * hVal ≤ |x| + |y|) :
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
      have hdiv : 164 ≤ |x| / hVal + |y| / hVal := by
        rw [← add_div, le_div_iff₀ hVal_pos]; exact hsum
      have hmn : (160 : ℝ) < |(m : ℝ)| + |(n : ℝ)| := by linarith
      have hmnZ : (nSup : ℤ) < |m| + |n| := by
        dsimp [nSup]; exact_mod_cast hmn
      rw [coeffScaled_eq_zero_of_sum_gt hmnZ, Int.cast_zero, zero_div, zero_mul, zero_mul]

private lemma kCand_nonneg_octant_gt1 {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hgt1 : 1 < x + y) :
    0 ≤ kCand x y := by
  have hx0 : 0 ≤ x := le_trans hy0 hyx
  by_cases hout : 164 * hVal ≤ |x| + |y|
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
    have hij_lt : i + j < 164 := by
      have : ((i + j : Nat) : ℝ) < 164 := by
        have h1 : x / hVal + y / hVal < 164 := by
          rw [← add_div, div_lt_iff₀ hVal_pos]; exact hout
        push_cast; linarith
      exact_mod_cast this
    by_cases hband : 74 ≤ i + j ∧ i + j ≤ 109
    · have hj55 : j < 55 := by omega
      by_cases hs0 : j < 1
      · exact nonnegShard0_valid j i (by omega) hs0 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
      ·
        by_cases hs1 : j < 3
        · exact nonnegShard1_valid j i (by omega) hs1 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
        ·
          by_cases hs2 : j < 5
          · exact nonnegShard2_valid j i (by omega) hs2 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
          ·
            by_cases hs3 : j < 9
            · exact nonnegShard3_valid j i (by omega) hs3 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
            ·
              by_cases hs4 : j < 35
              · exact nonnegShard4_valid j i (by omega) hs4 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
              ·
                by_cases hs5 : j < 49
                · exact nonnegShard5_valid j i (by omega) hs5 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
                ·
                  by_cases hs6 : j < 51
                  · exact nonnegShard6_valid j i (by omega) hs6 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
                  ·
                    exact nonnegShard7_valid j i (by omega) hj55 (by omega) (by omega) hy0 hyx (by linarith) hi1 hi2 hj1 hj2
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

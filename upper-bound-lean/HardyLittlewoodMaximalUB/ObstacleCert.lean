module

public import HardyLittlewoodMaximalUB.KernelCertEngine
public import HardyLittlewoodMaximalUB.WeakTypeVitali


@[expose] public section

namespace C47aHardyLittlewoodUB

def checkCell00 : Bool :=
  allRange (fun a => allRange (fun b =>
    let spl9 : ℤ := sum4 fun k => sum4 fun l =>
      m01Weight k (Fin.ofNat 4 a) * m01Weight l (Fin.ofNat 4 b) * splineNetInt 0 0 0 1 1 0 1 1 k l
    decide (0 ≤ spl9 * (pScale : ℤ) +
      9 * 36 * ((cRadNum : ℤ) * ((pLoVal 4 : ℤ) - (rCutHi : ℤ)) - (coeffDen : ℤ) * (pScale : ℤ)))) 3 0 4) 3 0 4

private theorem checkCell00_valid : checkCell00 = true := by decide +kernel

private lemma kCand_ge_one_cell00 {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx1 : x / hVal ≤ 1) (hy1 : y / hVal ≤ 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    1 ≤ kCand x y := by
  have hx_ge : (0 : ℝ) ≤ x / hVal := div_nonneg hx0 hVal_pos.le
  have hy_ge : (0 : ℝ) ≤ y / hVal := div_nonneg hy0 hVal_pos.le
  have hxy_pos : 0 < x + y := by
    rcases hne with hx | hy
    · linarith [lt_of_le_of_ne hx0 hx.symm]
    · linarith [lt_of_le_of_ne hy0 hy.symm]
  have hxy_le : x + y ≤ (4 : ℝ) / 128 := by
    have hh : hVal = 1 / 64 := by norm_num [hVal, hInv]
    have h1 : x ≤ hVal := (div_le_one hVal_pos).mp hx1
    have h2 : y ≤ hVal := (div_le_one hVal_pos).mp hy1
    rw [hh] at h1 h2; linarith
  have hrad_lb : ((pLoVal 4 : ℝ) - (rCutHi : ℝ)) / pScale ≤ kRad x y := by
    rw [kRad_eq_max_of_ne hne, abs_of_nonneg hx0, abs_of_nonneg hy0]
    refine le_trans ?_ (le_max_left _ _)
    have hmono : ((4 : ℝ) / 128) ^ (-alphaVal) ≤ (x + y) ^ (-alphaVal) :=
      Real.rpow_le_rpow_of_nonpos hxy_pos hxy_le (by linarith [alphaVal_pos])
    have hp4 := pLoVal_le_rpow_neg_alpha (m := 4) (by norm_num) (by norm_num)
    have hrc := rVal_rpow_neg_alpha_le
    rw [sub_div]; linarith
  let s : ℝ := x / hVal
  let t : ℝ := y / hVal
  have hspl_eq : 36 * (coeffDen : ℝ) * kSpline x y =
      ∑ k : Fin 4, ∑ l : Fin 4, (splineNetInt 0 0 0 1 1 0 1 1 k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) := by
    have hloc := kSpline_local_eq (i := 0) (j := 0) (by simpa using hx_ge) (by simpa using hx1)
      (by simpa using hy_ge) (by simpa using hy1)
    simp only [Int.cast_zero, sub_zero, zero_add] at hloc
    rw [hloc]
    change 36 * (coeffDen : ℝ) * ∑ m : Fin 4, ∑ n : Fin 4,
        ((coeffScaled (0 + (m : ℕ) - 1) (0 + (n : ℕ) - 1) : ℝ) / coeffDen) *
          cubicBSplinePiece m s * cubicBSplinePiece n t = _
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have hterm : ∀ m n : Fin 4,
        36 * (coeffDen : ℝ) * (((coeffScaled (0 + (m : ℕ) - 1) (0 + (n : ℕ) - 1) : ℝ) / coeffDen) *
            cubicBSplinePiece m s * cubicBSplinePiece n t) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          ((coeffScaled (0 + (m : ℕ) - 1) (0 + (n : ℕ) - 1) : ℝ) *
            (splineMonoScaled m 0 1 1 k : ℝ) * (splineMonoScaled n 0 1 1 l : ℝ)) *
            s ^ (k : ℕ) * t ^ (l : ℕ) := fun m n => by
      have h1 := splineMonoScaled_eq m 0 1 1 (by norm_num) s
      have h2 := splineMonoScaled_eq n 0 1 1 (by norm_num) t
      simp only [Int.cast_zero, Int.cast_one, one_pow, mul_one, zero_add, one_mul, div_one] at h1 h2
      have hmul : 36 * (coeffDen : ℝ) * (((coeffScaled (0 + (m : ℕ) - 1) (0 + (n : ℕ) - 1) : ℝ) / coeffDen) *
            cubicBSplinePiece m s * cubicBSplinePiece n t) =
          (coeffScaled (0 + (m : ℕ) - 1) (0 + (n : ℕ) - 1) : ℝ) *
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
  let Cconst : ℤ := (cRadNum : ℤ) * ((pLoVal 4 : ℤ) - (rCutHi : ℤ)) - (coeffDen : ℤ) * (pScale : ℤ)
  let M : Fin 4 → Fin 4 → ℤ := fun k l =>
    splineNetInt 0 0 0 1 1 0 1 1 k l * (pScale : ℤ) +
      if k.1 == 0 && l.1 == 0 then 36 * Cconst else 0
  have hctrl : ∀ a b : Fin 4, 0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, m01Weight k a * m01Weight l b * M k l := by
    intro a b
    have h1 := allRange_spec _ 2 0 4 (by norm_num) checkCell00_valid a.1 (Nat.zero_le _) a.2
    have h2 := of_decide_eq_true (allRange_spec _ 2 0 4 (by norm_num) h1 b.1 (Nat.zero_le _) b.2)
    have ha : Fin.ofNat 4 a.1 = a := Fin.ext (Nat.mod_eq_of_lt a.2)
    have hb : Fin.ofNat 4 b.1 = b := Fin.ext (Nat.mod_eq_of_lt b.2)
    rw [ha, hb] at h2
    simp only [sum4_eq_sum] at h2
    have hsplit : (∑ k : Fin 4, ∑ l : Fin 4, m01Weight k a * m01Weight l b * M k l) =
        (∑ k : Fin 4, ∑ l : Fin 4, m01Weight k a * m01Weight l b * splineNetInt 0 0 0 1 1 0 1 1 k l) * (pScale : ℤ) +
        9 * 36 * Cconst := by
      fin_cases a <;> fin_cases b <;> (simp [Fin.sum_univ_four, M, m01Weight]; ring)
    rw [hsplit]; exact h2
  have hnn := bern2d_nonneg_of_controls M hctrl hx_ge hx1 hy_ge hy1
  have hMeq : (∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
      (pScale : ℝ) * (36 * (coeffDen : ℝ) * kSpline x y) + 36 * (Cconst : ℝ) := by
    rw [hspl_eq]
    have hpt : ∀ k l : Fin 4, (M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) =
        (pScale : ℝ) * ((splineNetInt 0 0 0 1 1 0 1 1 k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) +
        (if k = 0 ∧ l = 0 then 36 * (Cconst : ℝ) else 0) := fun k l => by
      fin_cases k <;> fin_cases l <;>
        simp [M, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hK : (∑ k : Fin 4, ∑ l : Fin 4, if k = 0 ∧ l = 0 then 36 * (Cconst : ℝ) else 0) = 36 * (Cconst : ℝ) := by
      simp [Fin.sum_univ_four]
    rw [hK]
  rw [hMeq] at hnn
  have hDpos : (0 : ℝ) < 36 * (coeffDen : ℝ) * (pScale : ℝ) := by dsimp [coeffDen, pScale]; positivity
  have hmul : 36 * (coeffDen : ℝ) * (pScale : ℝ) * (kCand x y - 1) ≥
      (pScale : ℝ) * (36 * (coeffDen : ℝ) * kSpline x y) + 36 * (Cconst : ℝ) := by
    dsimp only [kCand, Cconst]
    have hcr : (0 : ℝ) ≤ 36 * (cRadNum : ℝ) * (pScale : ℝ) := by dsimp [cRadNum, pScale]; positivity
    have hm := mul_le_mul_of_nonneg_left hrad_lb hcr
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have hps : (pScale : ℝ) ≠ 0 := by norm_num [pScale]
    have e1 : 36 * (coeffDen : ℝ) * (pScale : ℝ) * (kSpline x y + (cRadNum : ℝ) / coeffDen * kRad x y - 1) =
        (pScale : ℝ) * (36 * (coeffDen : ℝ) * kSpline x y) + (36 * (cRadNum : ℝ) * (pScale : ℝ)) * kRad x y -
        36 * ((coeffDen : ℝ) * (pScale : ℝ)) := by field_simp [hcd]
    have e2 : (36 * (cRadNum : ℝ) * (pScale : ℝ)) * (((pLoVal 4 : ℝ) - rCutHi) / pScale) -
        36 * ((coeffDen : ℝ) * (pScale : ℝ)) =
        36 * ((cRadNum : ℝ) * ((pLoVal 4 : ℝ) - rCutHi) - (coeffDen : ℝ) * (pScale : ℝ)) := by
      field_simp [hps]
    push_cast; linarith
  nlinarith

def checkC4Row (j : Nat) : Bool :=
  allRange (fun i =>
    if i == 0 && j == 0 then true
    else checkSqRec 14 (i : ℤ) (j : ℤ) 0 1 1 0 1 1 1 false) 7 j (63 - 2 * j)

private theorem c4_rows_0_7 : allRange checkC4Row 4 0 8 = true := by decide +kernel
private theorem c4_rows_8_15 : allRange checkC4Row 4 8 8 = true := by decide +kernel
private theorem c4_rows_16_23 : allRange checkC4Row 4 16 8 = true := by decide +kernel
private theorem c4_rows_24_31 : allRange checkC4Row 4 24 8 = true := by decide +kernel

private theorem c4_boundary_tris :
    allRange (fun j => checkTriBox ((63 - j : Nat) : ℤ) (j : ℤ) 127 1) 6 0 32 = true := by decide +kernel

private lemma kCand_ge_one_octant {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (hpos : 0 < x + y) (hsum : x + y ≤ 1) : 1 ≤ kCand x y := by
  have hh : hVal = 1 / 64 := by norm_num [hVal, hInv]
  have hx0 : 0 ≤ x := le_trans hy0 hyx
  have hxy64 : x / hVal + y / hVal ≤ 64 := by rw [hh]; linarith
  have hne : x ≠ 0 ∨ y ≠ 0 := by by_contra h; push Not at h; linarith [h.1, h.2]
  by_cases h64 : x / hVal = 64
  ·
    have hyz : y = 0 := by rw [hh] at h64; linarith
    have htri := allRange_spec _ 5 0 32 (by norm_num) c4_boundary_tris 0 (by norm_num) (by norm_num)
    have h1 := checkTriBox_sound (i := 63) (j := 0) (m₀ := 127) (target := 1) htri
      hx0 hy0 hpos (by linarith) (by simp [hyz]) (by linarith)
    simpa using h1
  · let i : Nat := ⌊x / hVal⌋₊
    let j : Nat := ⌊y / hVal⌋₊
    have hi1 : (i : ℝ) ≤ x / hVal := Nat.floor_le (div_nonneg hx0 hVal_pos.le)
    have hi2 : x / hVal ≤ (i : ℝ) + 1 := (Nat.lt_floor_add_one (x / hVal)).le
    have hj1 : (j : ℝ) ≤ y / hVal := Nat.floor_le (div_nonneg hy0 hVal_pos.le)
    have hj2 : y / hVal ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one (y / hVal)).le
    have hji : j ≤ i := Nat.floor_mono (div_le_div_of_nonneg_right hyx hVal_pos.le)
    have hij_le64 : i + j ≤ 64 := by
      have h1 : (i : ℝ) + j ≤ 64 := by linarith
      exact_mod_cast h1
    by_cases hij64 : i + j = 64
    · have hsum_eq : x / hVal + y / hVal = 64 := by
        have : ((i + j : Nat) : ℝ) = 64 := by exact_mod_cast hij64
        push_cast at this; linarith
      have hx_eq : x / hVal = i := by
        have : ((i + j : Nat) : ℝ) = 64 := by exact_mod_cast hij64
        push_cast at this; linarith
      have hy_eq : y / hVal = j := by
        have : ((i + j : Nat) : ℝ) = 64 := by exact_mod_cast hij64
        push_cast at this; linarith
      have hj0 : j ≠ 0 := by
        intro hz; rw [hz, Nat.add_zero] at hij64; rw [hij64] at hx_eq; exact h64 (by simpa using hx_eq)
      have hjm : j - 1 < 32 := by omega
      have htri := allRange_spec _ 5 0 32 (by norm_num) c4_boundary_tris (j - 1) (Nat.zero_le _) hjm
      have h63 : 63 - (j - 1) = i := by omega
      rw [h63] at htri
      have hres := checkTriBox_sound (i := (i : ℤ)) (j := ((j - 1 : Nat) : ℤ)) (m₀ := 127) (target := 1) htri
        hx0 hy0 hpos (by exact_mod_cast hx_eq.ge) (by
          have : (((j - 1 : Nat) : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
          linarith) (by
          have : ((i : ℤ) : ℝ) + (((j - 1 : Nat) : ℤ) : ℝ) + 1 = 64 := by
            have : i + (j - 1) + 1 = 64 := by omega
            exact_mod_cast this
          linarith)
      simpa using hres
    · have hij_lt : i + j ≤ 63 := by omega
      by_cases hij63 : i + j = 63
      · have hj32 : j < 32 := by omega
        have htri := allRange_spec _ 5 0 32 (by norm_num) c4_boundary_tris j (Nat.zero_le _) hj32
        have h63 : 63 - j = i := by omega
        rw [h63] at htri
        have hres := checkTriBox_sound (i := (i : ℤ)) (j := (j : ℤ)) (m₀ := 127) (target := 1) htri
          hx0 hy0 hpos (by exact_mod_cast hi1) (by exact_mod_cast hj1) (by
            have : ((i : ℤ) : ℝ) + ((j : ℤ) : ℝ) + 1 = 64 := by exact_mod_cast (by omega : i + j + 1 = 64)
            linarith)
        simpa using hres
      · by_cases h00 : i = 0 ∧ j = 0
        · exact kCand_ge_one_cell00 hx0 hy0 (by simpa [h00.1] using hi2) (by simpa [h00.2] using hj2) hne
        · have hj32 : j < 32 := by omega
          have hrow : checkC4Row j = true := by
            by_cases h1 : j < 8
            · exact allRange_spec checkC4Row 3 0 8 (by norm_num) c4_rows_0_7 j (Nat.zero_le _) h1
            · by_cases h2 : j < 16
              · exact allRange_spec checkC4Row 3 8 8 (by norm_num) c4_rows_8_15 j (by omega) h2
              · by_cases h3 : j < 24
                · exact allRange_spec checkC4Row 3 16 8 (by norm_num) c4_rows_16_23 j (by omega) h3
                · exact allRange_spec checkC4Row 3 24 8 (by norm_num) c4_rows_24_31 j (by omega) hj32
          have hcell := allRange_spec _ 6 j (63 - 2 * j) (by omega) hrow i hji (by omega)
          have hne00 : ¬(i == 0 && j == 0) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; exact h00
          simp only [hne00, Bool.false_eq_true, ↓reduceIte] at hcell
          have hres := checkSqRec_sound 14 (i := (i : ℤ)) (j := (j : ℤ))
            (ax := 0) (wx := 1) (Dx := 1) (ay := 0) (wy := 1) (Dy := 1) (target := 1) (splOk := false)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hcell hy0 hyx hpos (by simpa using hi1) (by simpa using hi2)
            (by simpa using hj1) (by simpa using hj2)
          simpa using hres

theorem kCand_cert_C4 :
    ∀ x y : ℝ, (x, y) ∈ diamondBall (0 : ℝ × ℝ) 1 → (x ≠ 0 ∨ y ≠ 0) → 1 ≤ kCand x y := by
  intro x y hmem hne
  rw [diamondBall, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero] at hmem
  have hpos : 0 < |x| + |y| := by
    rcases hne with hx | hy
    · linarith [abs_pos.mpr hx, abs_nonneg y]
    · linarith [abs_pos.mpr hy, abs_nonneg x]
  have habs_eq : kCand x y = kCand |x| |y| := by
    rcases abs_choice x with hx | hx <;> rcases abs_choice y with hy | hy
    · rw [hx, hy]
    · rw [hx, hy, kCand_neg_snd]
    · rw [hx, hy, kCand_neg_fst]
    · rw [hx, hy, kCand_neg_fst, kCand_neg_snd]
  rw [habs_eq]
  rcases le_total |y| |x| with hle | hle
  · exact kCand_ge_one_octant (abs_nonneg y) hle hpos hmem
  · rw [← kCand_swap]
    exact kCand_ge_one_octant (abs_nonneg x) hle (by linarith) (by linarith)

end C47aHardyLittlewoodUB

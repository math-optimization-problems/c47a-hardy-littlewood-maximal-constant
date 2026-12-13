module

public import HardyLittlewoodMaximalUB.OperatorSplineConv


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma ivMul_sound {aLo aHi bLo bHi divBy : ℤ} (hdiv : 0 < divBy) {a b : ℝ}
    (ha1 : (aLo : ℝ) ≤ a) (ha2 : a ≤ (aHi : ℝ)) (hb1 : (bLo : ℝ) ≤ b) (hb2 : b ≤ (bHi : ℝ)) :
    ((ivMul aLo aHi bLo bHi divBy).1 : ℝ) ≤ a * b / (divBy : ℝ) ∧
      a * b / (divBy : ℝ) ≤ ((ivMul aLo aHi bLo bHi divBy).2 : ℝ) := by
  have hdR : (0 : ℝ) < divBy := Int.cast_pos.mpr hdiv
  have hprod_lo : ((min (min (aLo * bLo) (aLo * bHi)) (min (aHi * bLo) (aHi * bHi)) : ℤ) : ℝ) ≤ a * b := by
    have h1 : (min (min (aLo * bLo : ℝ) (aLo * bHi)) (min (aHi * bLo) (aHi * bHi))) ≤ a * b := by
      rcases le_total 0 b with hb | hb
      · have hmul : (aLo : ℝ) * b ≤ a * b := mul_le_mul_of_nonneg_right ha1 hb
        rcases le_total 0 (aLo : ℝ) with ha | ha
        · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_left hb1 ha) hmul))
        · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_left hb2 ha) hmul))
      · have hmul : (aHi : ℝ) * b ≤ a * b := mul_le_mul_of_nonpos_right ha2 hb
        rcases le_total 0 (aHi : ℝ) with ha | ha
        · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_left hb1 ha) hmul))
        · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_left hb2 ha) hmul))
    simpa only [Int.cast_min, Int.cast_mul] using h1
  have hprod_hi : a * b ≤ ((max (max (aLo * bLo) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi)) : ℤ) : ℝ) := by
    have h1 : a * b ≤ (max (max (aLo * bLo : ℝ) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi))) := by
      rcases le_total 0 b with hb | hb
      · have hmul : a * b ≤ (aHi : ℝ) * b := mul_le_mul_of_nonneg_right ha2 hb
        rcases le_total 0 (aHi : ℝ) with ha | ha
        · exact le_trans hmul (le_trans (mul_le_mul_of_nonneg_left hb2 ha) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · exact le_trans hmul (le_trans (mul_le_mul_of_nonpos_left hb1 ha) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · have hmul : a * b ≤ (aLo : ℝ) * b := mul_le_mul_of_nonpos_right ha1 hb
        rcases le_total 0 (aLo : ℝ) with ha | ha
        · exact le_trans hmul (le_trans (mul_le_mul_of_nonneg_left hb2 ha) (le_trans (le_max_right _ _) (le_max_left _ _)))
        · exact le_trans hmul (le_trans (mul_le_mul_of_nonpos_left hb1 ha) (le_trans (le_max_left _ _) (le_max_left _ _)))
    simpa only [Int.cast_max, Int.cast_mul] using h1
  unfold ivMul; dsimp only
  constructor
  · exact le_trans (int_ediv_le_real _ _ hdiv) (div_le_div_of_nonneg_right hprod_lo hdR.le)
  · exact le_trans (div_le_div_of_nonneg_right hprod_hi hdR.le) (real_le_neg_int_ediv _ _ hdiv)

private noncomputable def modeU (i : ℤ) (mode : Nat) (s : ℝ) : ℝ :=
  if mode = 0 then (i : ℝ) + (1 + s) / 2
  else if mode = 1 then (i : ℝ) + (1 + s) / 4
  else (i : ℝ) + (3 + s) / 4

private lemma knotHUMode_sound_modeU (mode : Nat) (i k : ℤ) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    evalCubicInt (knotHUMode mode i k).1 s / (4 * opScale) ≤ |modeU i mode s - k| ^ (3 - alphaVal) ∧
      |modeU i mode s - k| ^ (3 - alphaVal) ≤ evalCubicInt (knotHUMode mode i k).2 s / (4 * opScale) := by
  have h := knotHUMode_sound mode i k hs1 hs2
  rcases mode with _ | _ | mode <;> simpa [modeU] using h

private lemma farConvLoop_sound (n i : ℤ) (mode : Nat) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    ∀ (cnt : Nat) (k0 : ℤ) (acc : Cubic4),
      (evalCubicInt (farConvLoop n i mode k0 cnt acc) s - evalCubicInt acc s) / (4 * opScale) ≤
        ∑ k ∈ Finset.Ico k0 (k0 + cnt),
          if isNearKnot i k then 0 else (fourthDiffWeight n k : ℝ) * |modeU i mode s - k| ^ (3 - alphaVal)
  | 0, k0, acc => by simp [farConvLoop]
  | cnt + 1, k0, acc => by
      dsimp only [farConvLoop]
      have hsplit : Finset.Ico k0 (k0 + ((cnt + 1 : Nat) : ℤ)) =
          insert k0 (Finset.Ico (k0 + 1) ((k0 + 1) + (cnt : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k0 ∉ Finset.Ico (k0 + 1) ((k0 + 1) + (cnt : ℤ)) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      set acc' : Cubic4 :=
        if isNearKnot i k0 then acc
        else
          let w := fourthDiffWeight n k0
          if w == 0 then acc
          else
            let (hC, uC) := knotHUMode mode i k0
            addScaledCubic acc (if w > 0 then hC else uC) w
      have ih := farConvLoop_sound n i mode hs1 hs2 cnt (k0 + 1) acc'
      have hstep : (evalCubicInt acc' s - evalCubicInt acc s) / (4 * opScale) ≤
          if isNearKnot i k0 then 0 else (fourthDiffWeight n k0 : ℝ) * |modeU i mode s - k0| ^ (3 - alphaVal) := by
        dsimp only [acc']
        by_cases hnear : isNearKnot i k0 = true
        · simp only [hnear, ↓reduceIte, sub_self, zero_div, le_rfl]
        · have hnf : isNearKnot i k0 = false := Bool.eq_false_iff.mpr hnear
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          by_cases hw0 : fourthDiffWeight n k0 = 0
          · simp only [hw0, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, sub_self, zero_div, le_rfl]
          · have hwb : (fourthDiffWeight n k0 == 0) = false := by simp [hw0]
            simp only [hwb, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hH, hU⟩ := knotHUMode_sound_modeU mode i k0 hs1 hs2
            rw [evalCubicInt_addScaled, add_sub_cancel_left, mul_div_assoc]
            split_ifs with hwp
            · exact mul_le_mul_of_nonneg_left hH (by exact_mod_cast le_of_lt hwp)
            · have hwn : (fourthDiffWeight n k0 : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hwp
              exact mul_le_mul_of_nonpos_left hU hwn
      have hadd : (evalCubicInt (farConvLoop n i mode (k0 + 1) cnt acc') s - evalCubicInt acc s) / (4 * opScale) =
          (evalCubicInt (farConvLoop n i mode (k0 + 1) cnt acc') s - evalCubicInt acc' s) / (4 * opScale) +
            (evalCubicInt acc' s - evalCubicInt acc s) / (4 * opScale) := by ring
      rw [hadd]; linarith

private lemma nearConvRange_sound (n aNum : ℤ) (dw : Nat) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
    ∀ (cnt : Nat) (k0 : ℤ) (acc : Cubic4),
      (evalCubicInt (nearConvRange n aNum dw k0 cnt acc) s - evalCubicInt acc s) / (4 * opScale) ≤
        ∑ k ∈ Finset.Ico k0 (k0 + cnt), (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal)
  | 0, k0, acc => by simp [nearConvRange]
  | cnt + 1, k0, acc => by
      dsimp only [nearConvRange]
      have hsplit : Finset.Ico k0 (k0 + ((cnt + 1 : Nat) : ℤ)) =
          insert k0 (Finset.Ico (k0 + 1) ((k0 + 1) + (cnt : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k0 ∉ Finset.Ico (k0 + 1) ((k0 + 1) + (cnt : ℤ)) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      set acc' : Cubic4 :=
        let w := fourthDiffWeight n k0
        if w == 0 then acc
        else
          let (hC, uC) := knotHU aNum k0 dw
          addScaledCubic acc (if w > 0 then hC else uC) w
      have ih := nearConvRange_sound n aNum dw hs1 hs2 cnt (k0 + 1) acc'
      have hstep : (evalCubicInt acc' s - evalCubicInt acc s) / (4 * opScale) ≤
          (fourthDiffWeight n k0 : ℝ) *
            |((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ) - k0| ^ (3 - alphaVal) := by
        dsimp only [acc']
        by_cases hw0 : fourthDiffWeight n k0 = 0
        · simp only [hw0, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, sub_self, zero_div, le_rfl]
        · have hwb : (fourthDiffWeight n k0 == 0) = false := by simp [hw0]
          simp only [hwb, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hH, hU⟩ := knotHU_sound aNum k0 dw hs1 hs2
          rw [evalCubicInt_addScaled, add_sub_cancel_left, mul_div_assoc]
          split_ifs with hwp
          · exact mul_le_mul_of_nonneg_left hH (by exact_mod_cast le_of_lt hwp)
          · have hwn : (fourthDiffWeight n k0 : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hwp
            exact mul_le_mul_of_nonpos_left hU hwn
      have hadd : (evalCubicInt (nearConvRange n aNum dw (k0 + 1) cnt acc') s - evalCubicInt acc s) / (4 * opScale) =
          (evalCubicInt (nearConvRange n aNum dw (k0 + 1) cnt acc') s - evalCubicInt acc' s) / (4 * opScale) +
            (evalCubicInt acc' s - evalCubicInt acc s) / (4 * opScale) := by ring
      rw [hadd]; linarith

lemma farConv_sound (n i : ℤ) (mode : Nat) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := match mode with
      | 0 => (i : ℝ) + (1 + s) / 2
      | 1 => (i : ℝ) + (1 + s) / 4
      | _ => (i : ℝ) + (3 + s) / 4
    evalCubicInt (farConv n i mode) s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
        if isNearKnot i k then 0 else (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
  unfold farConv; dsimp only
  split_ifs with hgt
  · have hz : ∀ k ∈ Finset.Icc (-134 : ℤ) 134, fourthDiffWeight n k = 0 := fun k _ =>
      fourthDiffWeight_eq_zero_of_gt (by dsimp [nSup]; rw [← Int.natCast_natAbs]; exact_mod_cast hgt)
    rw [Finset.sum_eq_zero fun k hk => by simp [hz k hk]]; simp [evalCubicInt]
  · have hloop := farConvLoop_sound n i mode hs1 hs2 (2 * (134 - n.natAbs) + 1) (-((134 - n.natAbs : Nat) : ℤ)) (0, 0, 0, 0)
    have hz0 : evalCubicInt (0, 0, 0, 0) s = 0 := by simp [evalCubicInt]
    rw [hz0, sub_zero] at hloop
    refine le_trans hloop (le_of_eq ?_)
    have hsub : (∑ k ∈ Finset.Ico (-((134 - n.natAbs : Nat) : ℤ))
          (-((134 - n.natAbs : Nat) : ℤ) + ((2 * (134 - n.natAbs) + 1 : Nat) : ℤ)),
        if isNearKnot i k then (0 : ℝ) else (fourthDiffWeight n k : ℝ) * |modeU i mode s - k| ^ (3 - alphaVal)) =
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
        if isNearKnot i k then (0 : ℝ) else (fourthDiffWeight n k : ℝ) * |modeU i mode s - k| ^ (3 - alphaVal) := by
      refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
      · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Ico] at hk
        have hgt134 : 134 < |n| + |k| := by
          have hn : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
          have : (134 - n.natAbs : ℤ) < |k| := by rw [lt_abs]; omega
          omega
        simp [fourthDiffWeight_eq_zero_of_sum_gt hgt134]
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases mode with _ | _ | mode <;> simp [modeU]

lemma nearConv_sound (n i aNum : ℤ) (dw : Nat) (hi0 : 0 ≤ i) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
    evalCubicInt (nearConv n i aNum dw) s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
        if isNearKnot i k then (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) else 0 := by
  unfold nearConv; dsimp only
  by_cases hgt : n.natAbs > 132
  · rw [ite_eq_left hgt]
    have hz : ∀ k ∈ Finset.Icc (-134 : ℤ) 134, fourthDiffWeight n k = 0 := fun k _ =>
      fourthDiffWeight_eq_zero_of_gt (by dsimp [nSup]; rw [← Int.natCast_natAbs]; exact_mod_cast hgt)
    rw [Finset.sum_eq_zero fun k hk => by simp [hz k hk]]; simp [evalCubicInt]
  · rw [ite_eq_right hgt]
    set u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
    set f : ℤ → ℝ := fun k => (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal)
    have h1 := nearConvRange_sound n aNum dw hs1 hs2 13 (-6) (0, 0, 0, 0)
    have hz0 : evalCubicInt (0, 0, 0, 0) s = 0 := by simp [evalCubicInt]
    rw [hz0, sub_zero] at h1
    have hzero_out : ∀ k : ℤ, k ∉ Finset.Icc (-134 : ℤ) 134 → f k = 0 := fun k hk => by
      have hgt134 : 134 < |n| + |k| := by
        rw [Finset.mem_Icc] at hk
        have : 134 < |k| := by rw [lt_abs]; omega
        linarith [abs_nonneg n]
      dsimp [f]; simp [fourthDiffWeight_eq_zero_of_sum_gt hgt134]
    set a1 := nearConvRange n aNum dw (-6) 13 (0, 0, 0, 0)
    by_cases hlt : i + 4 < max 7 (i - 3)
    · rw [ite_eq_left hlt]
      refine le_trans h1 (le_of_eq ?_)
      have hsub : Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)) =
          (Finset.Icc (-134 : ℤ) 134).filter (fun k => isNearKnot i k = true) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc, isNearKnot, decide_eq_true_eq]
        omega
      rw [hsub, Finset.sum_filter]
    · rw [ite_eq_right hlt]
      have h2 := nearConvRange_sound n aNum dw hs1 hs2 ((i + 4 - max 7 (i - 3) + 1).toNat) (max 7 (i - 3)) a1
      have hsum_le : evalCubicInt (nearConvRange n aNum dw (max 7 (i - 3)) ((i + 4 - max 7 (i - 3) + 1).toNat) a1) s /
            (4 * opScale) ≤
          (∑ k ∈ Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)), f k) +
            ∑ k ∈ Finset.Ico (max 7 (i - 3)) (max 7 (i - 3) + ((i + 4 - max 7 (i - 3) + 1).toNat : ℤ)), f k := by
        have halg : evalCubicInt (nearConvRange n aNum dw (max 7 (i - 3)) ((i + 4 - max 7 (i - 3) + 1).toNat) a1) s / (4 * opScale) =
            (evalCubicInt (nearConvRange n aNum dw (max 7 (i - 3)) ((i + 4 - max 7 (i - 3) + 1).toNat) a1) s - evalCubicInt a1 s) / (4 * opScale) +
            evalCubicInt a1 s / (4 * opScale) := by ring
        rw [halg]; linarith
      refine le_trans hsum_le (le_of_eq ?_)
      have hdisj : Disjoint (Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)))
          (Finset.Ico (max 7 (i - 3)) (max 7 (i - 3) + ((i + 4 - max 7 (i - 3) + 1).toNat : ℤ))) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Ico] at hk1 hk2; omega
      rw [← Finset.sum_union hdisj]
      have hunion_eq : (∑ k ∈ Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)) ∪
            Finset.Ico (max 7 (i - 3)) (max 7 (i - 3) + ((i + 4 - max 7 (i - 3) + 1).toNat : ℤ)), f k) =
          ∑ k ∈ (Finset.Icc (-134 : ℤ) 134).filter (fun k => isNearKnot i k = true), f k := by
        let U := Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)) ∪
          Finset.Ico (max 7 (i - 3)) (max 7 (i - 3) + ((i + 4 - max 7 (i - 3) + 1).toNat : ℤ))
        let V := (Finset.Icc (-134 : ℤ) 134).filter (fun k => isNearKnot i k = true)
        have hV_sub : V ⊆ U := by
          intro k hk
          simp only [V, U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
            isNearKnot, decide_eq_true_eq] at hk ⊢
          omega
        refine (Finset.sum_subset hV_sub fun k hkU hkV => ?_).symm
        refine hzero_out k fun hk134 => hkV ?_
        simp only [V, U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
          isNearKnot, decide_eq_true_eq] at hkU hk134 ⊢
        refine ⟨hk134, ?_⟩; omega
      rw [hunion_eq, Finset.sum_filter]

lemma exactConv_sound (n aNum : ℤ) (dw : Nat) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
    evalCubicInt (exactConv n aNum dw) s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
  unfold exactConv; dsimp only
  split_ifs with hgt
  · have hz : ∀ k ∈ Finset.Icc (-134 : ℤ) 134, fourthDiffWeight n k = 0 := fun k _ =>
      fourthDiffWeight_eq_zero_of_gt (by dsimp [nSup]; rw [← Int.natCast_natAbs]; exact_mod_cast hgt)
    rw [Finset.sum_eq_zero fun k hk => by simp [hz k hk]]; simp [evalCubicInt]
  · have hloop := nearConvRange_sound n aNum dw hs1 hs2 (2 * (134 - n.natAbs) + 1) (-((134 - n.natAbs : Nat) : ℤ)) (0, 0, 0, 0)
    have hz0 : evalCubicInt (0, 0, 0, 0) s = 0 := by simp [evalCubicInt]
    rw [hz0, sub_zero] at hloop
    refine le_trans hloop (le_of_eq ?_)
    refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
    · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Ico] at hk
      have hgt134 : 134 < |n| + |k| := by
        have hn : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
        have : (134 - n.natAbs : ℤ) < |k| := by rw [lt_abs]; omega
        omega
      simp [fourthDiffWeight_eq_zero_of_sum_gt hgt134]

def Row4Valid (j0 aNum : ℤ) (dw : Nat) (r : Row4Iv) : Prop :=
  ∀ b : Fin 4, ∃ q : Fin 4 → ℝ,
    (∀ k : Fin 4, (cubicGet (row4Get r b).1 k : ℝ) ≤ q k ∧ q k ≤ (cubicGet (row4Get r b).2 k : ℝ)) ∧
    ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
      let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
      (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) ≤
        (1 / (coeffDen : ℝ)) * ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
          (fourthDiffWeight (j0 + (b : ℕ) - 1) k : ℝ) * |u - k| ^ (3 - alphaVal)

private lemma divCoeffDenIv_valid {lo hi : Cubic4} {q0 q1 q2 q3 : ℝ}
    (h0 : (lo.1 : ℝ) ≤ q0 ∧ q0 ≤ (hi.1 : ℝ))
    (h1 : (lo.2.1 : ℝ) ≤ q1 ∧ q1 ≤ (hi.2.1 : ℝ))
    (h2 : (lo.2.2.1 : ℝ) ≤ q2 ∧ q2 ≤ (hi.2.2.1 : ℝ))
    (h3 : (lo.2.2.2 : ℝ) ≤ q3 ∧ q3 ≤ (hi.2.2.2 : ℝ)) :
    let iv := divCoeffDenIv lo hi
    let q : Fin 4 → ℝ := fun k => match k.1 with
      | 0 => q0 / coeffDen | 1 => q1 / coeffDen | 2 => q2 / coeffDen | _ => q3 / coeffDen
    ∀ k : Fin 4, (cubicGet iv.1 k : ℝ) ≤ q k ∧ q k ≤ (cubicGet iv.2 k : ℝ) := by
  have hcd : (0 : ℤ) < coeffDen := by norm_num [coeffDen]
  have hcdR : (0 : ℝ) < coeffDen := by norm_num [coeffDen]
  dsimp only
  intro k; fin_cases k <;> dsimp only [divCoeffDenIv, cubicGet]
  · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right h0.1 hcdR.le),
           le_trans (div_le_div_of_nonneg_right h0.2 hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
  · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right h1.1 hcdR.le),
           le_trans (div_le_div_of_nonneg_right h1.2 hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
  · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right h2.1 hcdR.le),
           le_trans (div_le_div_of_nonneg_right h2.2 hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
  · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right h3.1 hcdR.le),
           le_trans (div_le_div_of_nonneg_right h3.2 hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩

lemma exactRow4Iv_valid (j0 aNum : ℤ) (dw : Nat) :
    Row4Valid j0 aNum dw (exactRow4Iv j0 aNum dw) := by
  intro b
  have hrow : ∀ n : ℤ, ∃ q : Fin 4 → ℝ,
      (∀ k : Fin 4, (cubicGet (divCoeffDenIv (exactConv n aNum dw) (exactConv n aNum dw)).1 k : ℝ) ≤ q k ∧
        q k ≤ (cubicGet (divCoeffDenIv (exactConv n aNum dw) (exactConv n aNum dw)).2 k : ℝ)) ∧
      ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
        let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
        (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) ≤
          (1 / (coeffDen : ℝ)) * ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
    intro n
    set c := exactConv n aNum dw
    refine ⟨fun k => match k.1 with
      | 0 => (c.1 : ℝ) / coeffDen | 1 => (c.2.1 : ℝ) / coeffDen | 2 => (c.2.2.1 : ℝ) / coeffDen | _ => (c.2.2.2 : ℝ) / coeffDen,
      divCoeffDenIv_valid ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩, ?_⟩
    intro s hs1 hs2
    have he := exactConv_sound n aNum dw hs1 hs2
    have hsum_eq : (∑ k : Fin 4, (match k.1 with
          | 0 => (c.1 : ℝ) / coeffDen | 1 => (c.2.1 : ℝ) / coeffDen | 2 => (c.2.2.1 : ℝ) / coeffDen | _ => (c.2.2.2 : ℝ) / coeffDen) *
          s ^ (k : ℕ)) / (4 * opScale) =
        (1 / (coeffDen : ℝ)) * (evalCubicInt c s / (4 * opScale)) := by
      have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
      have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [Fin.sum_univ_four, evalCubicInt, h0, h1, h2, h3]; ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left he (by dsimp [coeffDen]; positivity)
  fin_cases b
  · simpa [exactRow4Iv, row4Get] using hrow (j0 - 1)
  · simpa [exactRow4Iv, row4Get] using hrow j0
  · dsimp only [exactRow4Iv, row4Get]
    simpa only [Fin.val_two, Nat.cast_ofNat, show j0 + (2 : ℤ) - 1 = j0 + 1 by omega] using hrow (j0 + 1)
  · dsimp only [exactRow4Iv, row4Get]
    simpa only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, show j0 + (3 : ℤ) - 1 = j0 + 2 by omega] using hrow (j0 + 2)

lemma row4IvFromFar_valid {j0 i0 aNum : ℤ} {dw mode : Nat} {shNum Dsh : ℤ}
    (hi0 : 0 ≤ i0) (hD : 0 < Dsh)
    (hmap : ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      -1 ≤ ((shNum : ℝ) + s) / Dsh ∧ ((shNum : ℝ) + s) / Dsh ≤ 1 ∧
      (match mode with
        | 0 => (i0 : ℝ) + (1 + ((shNum : ℝ) + s) / Dsh) / 2
        | 1 => (i0 : ℝ) + (1 + ((shNum : ℝ) + s) / Dsh) / 4
        | _ => (i0 : ℝ) + (3 + ((shNum : ℝ) + s) / Dsh) / 4) =
      ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)) :
    Row4Valid j0 aNum dw (row4IvFromFar j0 i0 aNum dw shNum Dsh (farRow4 j0 i0 mode)) := by
  intro b
  have hrow : ∀ n : ℤ, ∃ q : Fin 4 → ℝ,
      (∀ k : Fin 4,
        let (fLo, fHi) := restrictCubicIv (farConv n i0 mode) shNum Dsh
        let nc := nearConv n i0 aNum dw
        let iv := divCoeffDenIv (addCubic fLo nc) (addCubic fHi nc)
        (cubicGet iv.1 k : ℝ) ≤ q k ∧ q k ≤ (cubicGet iv.2 k : ℝ)) ∧
      ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
        let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
        (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) ≤
          (1 / (coeffDen : ℝ)) * ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
    intro n
    set fc := farConv n i0 mode
    set nc := nearConv n i0 aNum dw
    have hr0 := restrictCubicIv_sound fc shNum Dsh hD 0
    dsimp only at hr0
    let p0 : ℝ := (fc.1 : ℝ) + (fc.2.1 : ℝ) * ((shNum : ℝ) / Dsh) +
      (fc.2.2.1 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2 + (fc.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 3 + nc.1
    let p1 : ℝ := ((fc.2.1 : ℝ) + 2 * (fc.2.2.1 : ℝ) * ((shNum : ℝ) / Dsh) +
      3 * (fc.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2) / Dsh + nc.2.1
    let p2 : ℝ := ((fc.2.2.1 : ℝ) + 3 * (fc.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh)) / (Dsh : ℝ) ^ 2 + nc.2.2.1
    let p3 : ℝ := (fc.2.2.2 : ℝ) / (Dsh : ℝ) ^ 3 + nc.2.2.2
    have hb0 : (((addCubic (restrictCubicIv fc shNum Dsh).1 nc).1 : ℤ) : ℝ) ≤ p0 ∧
        p0 ≤ (((addCubic (restrictCubicIv fc shNum Dsh).2 nc).1 : ℤ) : ℝ) := by
      dsimp [addCubic, p0]; push_cast; exact ⟨by linarith [hr0.2.1.1], by linarith [hr0.2.1.2]⟩
    have hb1 : (((addCubic (restrictCubicIv fc shNum Dsh).1 nc).2.1 : ℤ) : ℝ) ≤ p1 ∧
        p1 ≤ (((addCubic (restrictCubicIv fc shNum Dsh).2 nc).2.1 : ℤ) : ℝ) := by
      dsimp [addCubic, p1]; push_cast; exact ⟨by linarith [hr0.2.2.1.1], by linarith [hr0.2.2.1.2]⟩
    have hb2 : (((addCubic (restrictCubicIv fc shNum Dsh).1 nc).2.2.1 : ℤ) : ℝ) ≤ p2 ∧
        p2 ≤ (((addCubic (restrictCubicIv fc shNum Dsh).2 nc).2.2.1 : ℤ) : ℝ) := by
      dsimp [addCubic, p2]; push_cast; exact ⟨by linarith [hr0.2.2.2.1.1], by linarith [hr0.2.2.2.1.2]⟩
    have hb3 : (((addCubic (restrictCubicIv fc shNum Dsh).1 nc).2.2.2 : ℤ) : ℝ) ≤ p3 ∧
        p3 ≤ (((addCubic (restrictCubicIv fc shNum Dsh).2 nc).2.2.2 : ℤ) : ℝ) := by
      dsimp [addCubic, p3]; push_cast; exact ⟨by linarith [hr0.2.2.2.2.1], by linarith [hr0.2.2.2.2.2]⟩
    refine ⟨fun k => match k.1 with
      | 0 => p0 / coeffDen | 1 => p1 / coeffDen | 2 => p2 / coeffDen | _ => p3 / coeffDen,
      divCoeffDenIv_valid hb0 hb1 hb2 hb3, ?_⟩
    intro s hs1 hs2
    obtain ⟨hst1, hst2, hu_eq⟩ := hmap s hs1 hs2
    have hfar := farConv_sound n i0 mode hst1 hst2
    have hnear := nearConv_sound n i0 aNum dw hi0 hs1 hs2
    have hrs := (restrictCubicIv_sound fc shNum Dsh hD s).1
    have hsum_eq : (∑ k : Fin 4, (match k.1 with
          | 0 => p0 / coeffDen | 1 => p1 / coeffDen | 2 => p2 / coeffDen | _ => p3 / coeffDen) *
          s ^ (k : ℕ)) / (4 * opScale) =
        (1 / (coeffDen : ℝ)) * (evalCubicInt fc (((shNum : ℝ) + s) / Dsh) / (4 * opScale) +
          evalCubicInt nc s / (4 * opScale)) := by
      have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
      have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [hrs]; simp only [Fin.sum_univ_four, evalCubicInt, p0, p1, p2, p3, h0, h1, h2, h3]; ring
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [coeffDen]; positivity)
    rw [hu_eq] at hfar
    have hcomb := add_le_add hfar hnear
    rw [← Finset.sum_add_distrib] at hcomb
    refine le_trans hcomb (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    by_cases hk : isNearKnot i0 k = true <;> simp [hk]
  fin_cases b
  · simpa [row4IvFromFar, farRow4, row4Get] using hrow (j0 - 1)
  · simpa [row4IvFromFar, farRow4, row4Get] using hrow j0
  · dsimp only [row4IvFromFar, farRow4, row4Get]
    simpa only [Fin.val_two, Nat.cast_ofNat, show j0 + (2 : ℤ) - 1 = j0 + 1 by omega] using hrow (j0 + 1)
  · dsimp only [row4IvFromFar, farRow4, row4Get]
    simpa only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, show j0 + (3 : ℤ) - 1 = j0 + 2 by omega] using hrow (j0 + 2)

end C47aHardyLittlewoodUB

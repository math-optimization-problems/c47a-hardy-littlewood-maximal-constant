module

public import HardyLittlewoodMaximalUB.OperatorKnotTableC


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma knotAbsRpowIv_sound (m : ℤ) (r : Nat) :
    let iv := knotAbsRpowIv m r
    let x : ℝ := (m : ℝ) / ((1 <<< r : Nat) : ℝ)
    let f : ℝ := |x| ^ ((3 : ℝ) - alphaVal)
    let d : ℝ := ((1 : ℝ) / ((1 <<< r : Nat) : ℝ)) * ((3 : ℝ) - alphaVal) * x * |x| ^ ((1 : ℝ) - alphaVal)
    (iv.1 : ℝ) / opScale ≤ f ∧ f ≤ (iv.2.1 : ℝ) / opScale ∧
      (iv.2.2.1 : ℝ) / opScale ≤ d ∧ d ≤ (iv.2.2.2 : ℝ) / opScale := by
  dsimp only
  by_cases hm0 : m = 0
  · subst hm0
    simp only [knotAbsRpowIv, beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_div, abs_zero,
      mul_zero, zero_mul]
    rw [Real.zero_rpow (by norm_num [alphaVal])]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · unfold knotAbsRpowIv
    have hmb : (m == 0) = false := by simp [hm0]
    simp only [hmb, Bool.false_eq_true, ↓reduceIte]
    have ham_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    have hp2_pos : 0 < (1 <<< r : Nat) := by rw [Nat.shiftLeft_eq, one_mul]; exact pow_pos (by norm_num) r
    have hax : |(m : ℝ) / ((1 <<< r : Nat) : ℝ)| = (m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ) := by
      rw [abs_div, show |(m : ℝ)| = (m.natAbs : ℝ) by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
        abs_of_pos (Nat.cast_pos.mpr hp2_pos)]
    have hax_pos : (0 : ℝ) < (m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ) := by positivity
    have hf_eq : |(m : ℝ) / ((1 <<< r : Nat) : ℝ)| ^ (3 - alphaVal) =
        (m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ) * ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) ^ ((33 : ℝ) / 40) := by
      rw [hax, show (3 - alphaVal : ℝ) = 1 + (33 : ℝ) / 40 by norm_num [alphaVal],
        Real.rpow_add hax_pos, Real.rpow_one]
    have hfb := rpow33ScaledIv_sound (num := m.natAbs) (den := 1 <<< r) (multNum := m.natAbs) (multDen := 1 <<< r)
      ham_pos hp2_pos hp2_pos
    have hdb := rpow33ScaledIv_sound (num := m.natAbs) (den := 1 <<< r) (multNum := 73) (multDen := 40 * (1 <<< r))
      ham_pos hp2_pos (Nat.mul_pos (by norm_num) hp2_pos)
    have hmag_eq : ((73 : Nat) : ℝ) / ((40 * (1 <<< r) : Nat) : ℝ) *
          ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) ^ ((33 : ℝ) / 40) =
        ((1 : ℝ) / ((1 <<< r : Nat) : ℝ)) * ((3 : ℝ) - alphaVal) *
          ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) *
          ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) ^ ((1 : ℝ) - alphaVal) := by
      have h1 : ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) *
          ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) ^ ((1 : ℝ) - alphaVal) =
          ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) ^ ((33 : ℝ) / 40) := by
        rw [show ((33 : ℝ) / 40) = 1 + ((1 : ℝ) - alphaVal) by norm_num [alphaVal],
          Real.rpow_add hax_pos, Real.rpow_one]
      rw [mul_assoc, mul_assoc, h1]; push_cast; norm_num [alphaVal]; ring
    rw [hf_eq]
    by_cases hmp : m > 0
    · rw [ite_eq_left hmp]
      have hmx : (m : ℝ) = (m.natAbs : ℝ) := by
        have h : m = (m.natAbs : ℤ) := by omega
        rw [h]; exact Int.cast_natCast m.natAbs
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.cast_natCast]; exact hfb.1
      · rw [Int.cast_natCast]; exact hfb.2
      · rw [Int.cast_natCast, hax, hmx, ← hmag_eq]; exact hdb.1
      · rw [Int.cast_natCast, hax, hmx, ← hmag_eq]; exact hdb.2
    · rw [ite_eq_right hmp]
      have hmn : m < 0 := lt_of_le_of_ne (not_lt.mp hmp) hm0
      have hmx : (m : ℝ) = -(m.natAbs : ℝ) := by
        have h : m = -(m.natAbs : ℤ) := by omega
        calc (m : ℝ) = ((-(m.natAbs : ℤ) : ℤ) : ℝ) := congrArg Int.cast h
          _ = -(m.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
      have hdneg : ((1 : ℝ) / ((1 <<< r : Nat) : ℝ)) * ((3 : ℝ) - alphaVal) * ((m : ℝ) / ((1 <<< r : Nat) : ℝ)) *
            |(m : ℝ) / ((1 <<< r : Nat) : ℝ)| ^ ((1 : ℝ) - alphaVal) =
          -(((73 : Nat) : ℝ) / ((40 * (1 <<< r) : Nat) : ℝ) *
            ((m.natAbs : ℝ) / ((1 <<< r : Nat) : ℝ)) ^ ((33 : ℝ) / 40)) := by
        rw [hax, hmx, neg_div, mul_neg, neg_mul, ← hmag_eq]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.cast_natCast]; exact hfb.1
      · rw [Int.cast_natCast]; exact hfb.2
      · rw [hdneg, Int.cast_neg, Int.cast_natCast, neg_div, neg_le_neg_iff]; exact hdb.2
      · rw [hdneg, Int.cast_neg, Int.cast_natCast, neg_div, neg_le_neg_iff]; exact hdb.1

noncomputable def evalCubicInt (c : ℤ × ℤ × ℤ × ℤ) (s : ℝ) : ℝ :=
  (c.1 : ℝ) + (c.2.1 : ℝ) * s + (c.2.2.1 : ℝ) * s ^ 2 + (c.2.2.2 : ℝ) * s ^ 3

lemma knotHU_sound (aNum k : ℤ) (dw : Nat) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) +
      s / ((1 <<< (dw + 1) : Nat) : ℝ)
    let hu := knotHU aNum k dw
    evalCubicInt hu.1 s / (4 * opScale) ≤ |u - k| ^ (3 - alphaVal) ∧
      |u - k| ^ (3 - alphaVal) ≤ evalCubicInt hu.2 s / (4 * opScale) := by
  dsimp only
  set r := dw + 1
  set pow2 : Nat := 1 <<< r
  set sh : ℤ := k * (pow2 : ℤ)
  have hp2_pos : (0 : ℝ) < (pow2 : ℝ) := by
    dsimp [pow2]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  set rad : ℝ := 1 / (pow2 : ℝ)
  set c : ℝ := ((2 * aNum + 1 - sh : ℤ) : ℝ) / (pow2 : ℝ)
  have hu_eq : ((2 * aNum + 1 : ℤ) : ℝ) / (pow2 : ℝ) + s / (pow2 : ℝ) - k = c + rad * s := by
    dsimp [c, rad, sh]; push_cast; field_simp [hp2_pos.ne']; ring
  rw [hu_eq]
  have hsign : 0 ≤ c - rad ∨ c + rad ≤ 0 := by
    have h1 : c - rad = ((2 * aNum - sh : ℤ) : ℝ) / (pow2 : ℝ) := by
      dsimp [c, rad]; push_cast; ring
    have h2 : c + rad = ((2 * aNum + 2 - sh : ℤ) : ℝ) / (pow2 : ℝ) := by
      dsimp [c, rad]; push_cast; ring
    rw [h1, h2]
    have htwo : (2 : ℤ) ∣ (2 * aNum - sh) := by
      have hp2 : (pow2 : ℤ) = 2 * (2 ^ dw : ℤ) := by
        have : pow2 = 2 * 2 ^ dw := by dsimp [pow2, r]; rw [Nat.shiftLeft_eq, one_mul, pow_succ']
        exact_mod_cast this
      exact ⟨aNum - k * (2 ^ dw : ℤ), by dsimp [sh]; rw [hp2]; ring⟩
    rcases le_or_gt (0 : ℤ) (2 * aNum - sh) with hge | hlt
    · left; exact div_nonneg (by exact_mod_cast hge) hp2_pos.le
    · right
      have hle2 : 2 * aNum + 2 - sh ≤ 0 := by rcases htwo with ⟨q, hq⟩; omega
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle2) hp2_pos.le
  obtain ⟨hH, hU⟩ := abs_rpow73_hermite_osculating (c := c) (r := rad) (by positivity) hsign hs1 hs2
  have hm_eq : c + rad * (-1) = ((2 * aNum - sh : ℤ) : ℝ) / (pow2 : ℝ) := by
    dsimp [c, rad]; push_cast; ring
  have h0_eq : c + rad * 0 = ((2 * aNum + 1 - sh : ℤ) : ℝ) / (pow2 : ℝ) := by
    dsimp [c, rad]; ring
  have hp_eq : c + rad * 1 = ((2 * aNum + 2 - sh : ℤ) : ℝ) / (pow2 : ℝ) := by
    dsimp [c, rad]; push_cast; ring
  have bm := knotAbsRpowIv_sound (2 * aNum - sh) r
  have b0 := knotAbsRpowIv_sound (2 * aNum + 1 - sh) r
  have bp := knotAbsRpowIv_sound (2 * aNum + 2 - sh) r
  dsimp only at bm b0 bp
  rw [← hm_eq] at bm; rw [← h0_eq] at b0; rw [← hp_eq] at bp
  have hsc_ne : (opScale : ℝ) ≠ 0 := by dsimp [opScale]; positivity
  set ivm := knotAbsRpowIv (2 * aNum - sh) r
  set iv0 := knotAbsRpowIv (2 * aNum + 1 - sh) r
  set ivp := knotAbsRpowIv (2 * aNum + 2 - sh) r
  have hH_mono := hermiteCubic_mono hs1 hs2 bm.1 bm.2.2.1 bp.1 bp.2.2.2
  have hU_mono := osculatingCubic_mono hs1 hs2 bm.2.1 b0.2.1 b0.2.2.1 b0.2.2.2 bp.2.1
  have hH_id : evalCubicInt (knotHU aNum k dw).1 s / (4 * opScale) =
      hermiteCubic ((ivm.1 : ℝ) / opScale) ((ivm.2.2.1 : ℝ) / opScale)
        ((ivp.1 : ℝ) / opScale) ((ivp.2.2.2 : ℝ) / opScale) s := by
    dsimp only [knotHU, evalCubicInt, hermiteCubic, ivm, ivp, r, pow2, sh]
    push_cast; field_simp [hsc_ne]; ring
  have hU_id : evalCubicInt (knotHU aNum k dw).2 s / (4 * opScale) =
      osculatingCubic ((ivm.2.1 : ℝ) / opScale) ((iv0.2.1 : ℝ) / opScale)
        (((iv0.2.2.1 : ℝ) / opScale + (iv0.2.2.2 : ℝ) / opScale) / 2)
        ((ivp.2.1 : ℝ) / opScale) s +
      ((iv0.2.2.2 : ℝ) / opScale - (iv0.2.2.1 : ℝ) / opScale) / 2 := by
    dsimp only [knotHU, evalCubicInt, osculatingCubic, ivm, iv0, ivp, r, pow2, sh]
    push_cast; field_simp [hsc_ne]; ring
  dsimp only [rad, pow2] at hH hU
  exact ⟨hH_id ▸ le_trans hH_mono hH, hU_id ▸ le_trans hU hU_mono⟩

def restrictCubicIv (c : ℤ × ℤ × ℤ × ℤ) (shNum Dsh : ℤ) :
    (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ × ℤ) :=
  let d1 := Dsh
  let d2 := Dsh * Dsh
  let d3 := d2 * Dsh
  let n0 := c.1 * d3 + c.2.1 * shNum * d2 + c.2.2.1 * shNum * shNum * d1 + c.2.2.2 * shNum * shNum * shNum
  let n1 := c.2.1 * d2 + 2 * c.2.2.1 * shNum * d1 + 3 * c.2.2.2 * shNum * shNum
  let n2 := c.2.2.1 * d1 + 3 * c.2.2.2 * shNum
  let n3 := c.2.2.2
  ((Int.ediv n0 d3, Int.ediv n1 d3, Int.ediv n2 d3, Int.ediv n3 d3),
   (-Int.ediv (-n0) d3, -Int.ediv (-n1) d3, -Int.ediv (-n2) d3, -Int.ediv (-n3) d3))

lemma int_ediv_le_real (a b : ℤ) (hb : 0 < b) : ((Int.ediv a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hbR : (0 : ℝ) < b := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h1 : Int.ediv a b * b ≤ a := by
    have hdm : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ Int.emod a b := Int.emod_nonneg a (ne_of_gt hb)
    nlinarith
  exact_mod_cast h1

lemma real_le_neg_int_ediv (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / b ≤ ((-Int.ediv (-a) b : ℤ) : ℝ) := by
  have h := int_ediv_le_real (-a) b hb
  rw [Int.cast_neg, neg_div] at h
  rw [Int.cast_neg]
  linarith

lemma restrictCubicIv_sound (c : ℤ × ℤ × ℤ × ℤ) (shNum Dsh : ℤ) (hD : 0 < Dsh) (s : ℝ) :
    let (lo, hi) := restrictCubicIv c shNum Dsh
    let q0 : ℝ := (c.1 : ℝ) + (c.2.1 : ℝ) * ((shNum : ℝ) / Dsh) +
      (c.2.2.1 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2 + (c.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 3
    let q1 : ℝ := ((c.2.1 : ℝ) + 2 * (c.2.2.1 : ℝ) * ((shNum : ℝ) / Dsh) +
      3 * (c.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2) / Dsh
    let q2 : ℝ := ((c.2.2.1 : ℝ) + 3 * (c.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh)) / (Dsh : ℝ) ^ 2
    let q3 : ℝ := (c.2.2.2 : ℝ) / (Dsh : ℝ) ^ 3
    evalCubicInt c (((shNum : ℝ) + s) / Dsh) = q0 + q1 * s + q2 * s ^ 2 + q3 * s ^ 3 ∧
      ((lo.1 : ℝ) ≤ q0 ∧ q0 ≤ (hi.1 : ℝ)) ∧
      ((lo.2.1 : ℝ) ≤ q1 ∧ q1 ≤ (hi.2.1 : ℝ)) ∧
      ((lo.2.2.1 : ℝ) ≤ q2 ∧ q2 ≤ (hi.2.2.1 : ℝ)) ∧
      ((lo.2.2.2 : ℝ) ≤ q3 ∧ q3 ≤ (hi.2.2.2 : ℝ)) := by
  rcases c with ⟨c0, c1, c2, c3⟩
  have hDR : (0 : ℝ) < Dsh := Int.cast_pos.mpr hD
  have hid : evalCubicInt (c0, c1, c2, c3) (((shNum : ℝ) + s) / Dsh) =
      ((c0 : ℝ) + (c1 : ℝ) * ((shNum : ℝ) / Dsh) +
        (c2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2 + (c3 : ℝ) * ((shNum : ℝ) / Dsh) ^ 3) +
      (((c1 : ℝ) + 2 * (c2 : ℝ) * ((shNum : ℝ) / Dsh) +
        3 * (c3 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2) / Dsh) * s +
      (((c2 : ℝ) + 3 * (c3 : ℝ) * ((shNum : ℝ) / Dsh)) / (Dsh : ℝ) ^ 2) * s ^ 2 +
      ((c3 : ℝ) / (Dsh : ℝ) ^ 3) * s ^ 3 := by
    dsimp [evalCubicInt]; field_simp [hDR.ne']; ring
  refine ⟨hid, ?_⟩
  have hd3 : 0 < Dsh * Dsh * Dsh := by nlinarith
  have e0 : (((c0 * (Dsh * Dsh * Dsh) + c1 * shNum * (Dsh * Dsh) +
      c2 * shNum * shNum * Dsh + c3 * shNum * shNum * shNum : ℤ) : ℝ) / ((Dsh * Dsh * Dsh : ℤ) : ℝ)) =
      (c0 : ℝ) + (c1 : ℝ) * ((shNum : ℝ) / Dsh) + (c2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2 +
        (c3 : ℝ) * ((shNum : ℝ) / Dsh) ^ 3 := by push_cast; field_simp [hDR.ne']
  have e1 : (((c1 * (Dsh * Dsh) + 2 * c2 * shNum * Dsh + 3 * c3 * shNum * shNum : ℤ) : ℝ) /
      ((Dsh * Dsh * Dsh : ℤ) : ℝ)) =
      ((c1 : ℝ) + 2 * (c2 : ℝ) * ((shNum : ℝ) / Dsh) + 3 * (c3 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2) / Dsh := by
    push_cast; field_simp [hDR.ne']
  have e2 : (((c2 * Dsh + 3 * c3 * shNum : ℤ) : ℝ) / ((Dsh * Dsh * Dsh : ℤ) : ℝ)) =
      ((c2 : ℝ) + 3 * (c3 : ℝ) * ((shNum : ℝ) / Dsh)) / (Dsh : ℝ) ^ 2 := by
    push_cast; field_simp [hDR.ne']
  have e3 : ((c3 : ℝ) / ((Dsh * Dsh * Dsh : ℤ) : ℝ)) = (c3 : ℝ) / (Dsh : ℝ) ^ 3 := by
    push_cast; ring
  dsimp only [restrictCubicIv]
  refine ⟨⟨e0 ▸ int_ediv_le_real _ _ hd3, e0 ▸ real_le_neg_int_ediv _ _ hd3⟩,
          ⟨e1 ▸ int_ediv_le_real _ _ hd3, e1 ▸ real_le_neg_int_ediv _ _ hd3⟩,
          ⟨e2 ▸ int_ediv_le_real _ _ hd3, e2 ▸ real_le_neg_int_ediv _ _ hd3⟩,
          ⟨e3 ▸ int_ediv_le_real _ _ hd3, e3 ▸ real_le_neg_int_ediv _ _ hd3⟩⟩

end C47aHardyLittlewoodUB

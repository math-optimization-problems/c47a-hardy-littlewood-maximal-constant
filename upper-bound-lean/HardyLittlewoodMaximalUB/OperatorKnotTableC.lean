module

public import HardyLittlewoodMaximalUB.OperatorKnotTableB


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma rpow33ScaledIv_sound {num den multNum multDen : Nat}
    (hn : 0 < num) (hd : 0 < den) (hmd : 0 < multDen) :
    ((rpow33ScaledIv num den multNum multDen).1 : ℝ) / opScale ≤
        (multNum : ℝ) / multDen * ((num : ℝ) / den) ^ ((33 : ℝ) / 40) ∧
      (multNum : ℝ) / multDen * ((num : ℝ) / den) ^ ((33 : ℝ) / 40) ≤
        ((rpow33ScaledIv num den multNum multDen).2 : ℝ) / opScale := by
  by_cases hmn : multNum = 0
  · subst hmn; unfold rpow33ScaledIv; simp
  · unfold rpow33ScaledIv
    have hcond : (num == 0 || multNum == 0) = false := by
      simp [Nat.ne_of_gt hn, hmn]
    rw [hcond]; dsimp only [ite_false]
    set bn : Int := (Nat.log2 num : Int)
    set bd : Int := (Nat.log2 den : Int)
    set diff : Int := bn - bd
    set k : Int :=
      if diff ≥ 0 then (if num ≥ (den <<< diff.toNat) then diff else diff - 1)
      else (if (num <<< (-diff).toNat) ≥ den then diff else diff - 1)
    set e : Int := k - 9
    set numP : Nat := if e ≥ 0 then num else num <<< (-e).toNat
    set denP : Nat := if e ≥ 0 then den <<< e.toNat else den
    set q : Nat := numP / denP
    set rem : Nat := numP % denP
    have hlog_n1 : 2 ^ Nat.log2 num ≤ num := Nat.log2_self_le hn.ne'
    have hlog_n2 : num < 2 ^ (Nat.log2 num + 1) := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
    have hlog_d1 : 2 ^ Nat.log2 den ≤ den := Nat.log2_self_le hd.ne'
    have hlog_d2 : den < 2 ^ (Nat.log2 den + 1) := (Nat.log2_lt hd.ne').mp (Nat.lt_succ_self _)
    have h2k_bounds : (2 : ℝ) ^ (k : ℝ) ≤ (num : ℝ) / den ∧ (num : ℝ) / den < (2 : ℝ) ^ ((k + 1 : Int) : ℝ) := by
      have h2r : ∀ z : Int, (2 : ℝ) ^ (z : ℝ) = (2 : ℝ) ^ z := fun z => Real.rpow_intCast 2 z
      have hnum_r1 : (2 : ℝ) ^ (Nat.log2 num : Int) ≤ num := by rw [zpow_natCast]; exact_mod_cast hlog_n1
      have hnum_r2 : (num : ℝ) < (2 : ℝ) ^ ((Nat.log2 num + 1 : Nat) : Int) := by rw [zpow_natCast]; exact_mod_cast hlog_n2
      have hden_r1 : (2 : ℝ) ^ (Nat.log2 den : Int) ≤ den := by rw [zpow_natCast]; exact_mod_cast hlog_d1
      have hden_r2 : (den : ℝ) < (2 : ℝ) ^ ((Nat.log2 den + 1 : Nat) : Int) := by rw [zpow_natCast]; exact_mod_cast hlog_d2
      have hdiff_lo : (2 : ℝ) ^ (diff - 1) < (num : ℝ) / den := by
        rw [lt_div_iff₀ (Nat.cast_pos.mpr hd)]
        calc (2 : ℝ) ^ (diff - 1) * den
            < (2 : ℝ) ^ (diff - 1) * (2 : ℝ) ^ ((Nat.log2 den + 1 : Nat) : Int) :=
              mul_lt_mul_of_pos_left hden_r2 (zpow_pos (by norm_num) _)
          _ = (2 : ℝ) ^ (Nat.log2 num : Int) := by
              rw [← zpow_add₀ (by norm_num)]; congr 1; dsimp [diff, bn, bd]; omega
          _ ≤ num := hnum_r1
      have hdiff_hi : (num : ℝ) / den < (2 : ℝ) ^ (diff + 1) := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hd)]
        calc (num : ℝ) < (2 : ℝ) ^ ((Nat.log2 num + 1 : Nat) : Int) := hnum_r2
          _ = (2 : ℝ) ^ (diff + 1) * (2 : ℝ) ^ (Nat.log2 den : Int) := by
              rw [← zpow_add₀ (by norm_num)]; congr 1; dsimp [diff, bn, bd]; omega
          _ ≤ (2 : ℝ) ^ (diff + 1) * den := mul_le_mul_of_nonneg_left hden_r1 (zpow_nonneg (by norm_num) _)
      rw [h2r, h2r]
      dsimp only [k]
      by_cases hdg : diff ≥ 0
      · rw [ite_eq_left hdg]
        have hsh : ((den <<< diff.toNat : Nat) : ℝ) = (den : ℝ) * (2 : ℝ) ^ diff := by
          rw [Nat.shiftLeft_eq]; push_cast
          rw [show (2 : ℝ) ^ diff.toNat = (2 : ℝ) ^ diff by rw [← zpow_natCast, Int.toNat_of_nonneg hdg]]
        by_cases hge : num ≥ den <<< diff.toNat
        · rw [ite_eq_left hge]
          have hge_r : (den : ℝ) * (2 : ℝ) ^ diff ≤ num := by rw [← hsh]; exact_mod_cast hge
          exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by linarith), hdiff_hi⟩
        · rw [ite_eq_right hge]
          have hlt_r : (num : ℝ) < (den : ℝ) * (2 : ℝ) ^ diff := by rw [← hsh]; exact_mod_cast lt_of_not_ge hge
          exact ⟨hdiff_lo.le, by rw [show diff - 1 + 1 = diff by omega]; exact (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr (by linarith)⟩
      · rw [ite_eq_right hdg]
        have hng : 0 ≤ -diff := by omega
        have hsh : ((num <<< (-diff).toNat : Nat) : ℝ) = (num : ℝ) * (2 : ℝ) ^ (-diff) := by
          rw [Nat.shiftLeft_eq]; push_cast
          rw [show (2 : ℝ) ^ (-diff).toNat = (2 : ℝ) ^ (-diff) by rw [← zpow_natCast, Int.toNat_of_nonneg hng]]
        by_cases hge : num <<< (-diff).toNat ≥ den
        · rw [ite_eq_left hge]
          have hge_r : (den : ℝ) ≤ (num : ℝ) * (2 : ℝ) ^ (-diff) := by rw [← hsh]; exact_mod_cast hge
          have h1 : (2 : ℝ) ^ diff * den ≤ num := by
            have := mul_le_mul_of_nonneg_left hge_r (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) diff)
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ diff) (num : ℝ), mul_assoc, ← zpow_add₀ (by norm_num),
              add_neg_cancel, zpow_zero, mul_one] at this
            exact this
          exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr (by linarith), hdiff_hi⟩
        · rw [ite_eq_right hge]
          have hlt_r : (num : ℝ) * (2 : ℝ) ^ (-diff) < den := by rw [← hsh]; exact_mod_cast lt_of_not_ge hge
          have h2 : (num : ℝ) < (2 : ℝ) ^ diff * den := by
            have := mul_lt_mul_of_pos_left hlt_r (zpow_pos (by norm_num : (0 : ℝ) < 2) diff)
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ diff) (num : ℝ), mul_assoc, ← zpow_add₀ (by norm_num),
              add_neg_cancel, zpow_zero, mul_one] at this
            exact this
          exact ⟨hdiff_lo.le, by rw [show diff - 1 + 1 = diff by omega]; exact (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr (by linarith)⟩
    have hdenP_pos : 0 < denP := by
      dsimp only [denP]; split_ifs
      · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd (pow_pos (by norm_num) _)
      · exact hd
    have hratio : ((numP : ℝ) / denP) = ((num : ℝ) / den) * (2 : ℝ) ^ (-e) := by
      dsimp only [numP, denP]
      by_cases he : e ≥ 0
      · rw [ite_eq_left he, ite_eq_left he, Nat.shiftLeft_eq]; push_cast
        rw [show (2 : ℝ) ^ e.toNat = (2 : ℝ) ^ e by rw [← zpow_natCast, Int.toNat_of_nonneg he],
          zpow_neg]; ring
      · rw [ite_eq_right he, ite_eq_right he, Nat.shiftLeft_eq]; push_cast
        rw [show (2 : ℝ) ^ (-e).toNat = (2 : ℝ) ^ (-e) by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
        ring
    have h512 : 512 ≤ q ∧ q ≤ 1023 := by
      have h1 : (512 : ℝ) ≤ (numP : ℝ) / denP := by
        rw [hratio]
        have hlo := h2k_bounds.1; rw [Real.rpow_intCast] at hlo
        calc (512 : ℝ) = (2 : ℝ) ^ (k : Int) * (2 : ℝ) ^ (-e) := by
              rw [← zpow_add₀ (by norm_num), show k + -e = (9 : Int) by omega]; norm_num
          _ ≤ (num : ℝ) / den * (2 : ℝ) ^ (-e) := mul_le_mul_of_nonneg_right hlo (zpow_nonneg (by norm_num) _)
      have h2 : (numP : ℝ) / denP < (1024 : ℝ) := by
        rw [hratio]
        have hhi := h2k_bounds.2; rw [Real.rpow_intCast] at hhi
        calc (num : ℝ) / den * (2 : ℝ) ^ (-e)
            < (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-e) := mul_lt_mul_of_pos_right hhi (zpow_pos (by norm_num) _)
          _ = (1024 : ℝ) := by
              rw [← zpow_add₀ (by norm_num), show k + 1 + -e = (10 : Int) by omega]; norm_num
      have h1n : 512 * denP ≤ numP := by
        have := (le_div_iff₀ (Nat.cast_pos.mpr hdenP_pos)).mp h1; exact_mod_cast this
      have h2n : numP < 1024 * denP := by
        have := (div_lt_iff₀ (Nat.cast_pos.mpr hdenP_pos)).mp h2; exact_mod_cast this
      exact ⟨(Nat.le_div_iff_mul_le hdenP_pos).mpr h1n, Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdenP_pos).mpr h2n)⟩
    have hrem_le : 512 * rem ≤ q * denP := by
      have hrl : rem < denP := Nat.mod_lt numP hdenP_pos
      nlinarith [h512.1]
    have hq_pos : 0 < q := by omega
    have hsplit : (num : ℝ) / den = (2 : ℝ) ^ (e : ℝ) * (q : ℝ) * (1 + (rem : ℝ) / ((q * denP : Nat) : ℝ)) := by
      have hnumP : (numP : ℝ) = (q : ℝ) * denP + rem := by
        have hdm := Nat.div_add_mod numP denP
        have : q * denP + rem = numP := by dsimp [q, rem]; rw [Nat.mul_comm]; exact hdm
        exact_mod_cast this.symm
      have h2e : (2 : ℝ) ^ (e : ℝ) = (2 : ℝ) ^ e := Real.rpow_intCast 2 e
      rw [h2e]
      have hnp : ((num : ℝ) / den) = ((numP : ℝ) / denP) * (2 : ℝ) ^ e := by
        rw [hratio, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
      rw [hnp, hnumP]; push_cast
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hdne : (denP : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenP_pos.ne'
      field_simp [hqne, hdne]
    set bigQ : Int := Int.ediv (33 * e) 40
    set rIdx : Nat := (Int.emod (33 * e) 40).toNat
    have hrIdx_lt : rIdx < 40 := by
      have h1 : 0 ≤ Int.emod (33 * e) 40 := Int.emod_nonneg _ (by norm_num)
      have h2 : Int.emod (33 * e) 40 < 40 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    have hpow_fac : ((num : ℝ) / den) ^ ((33 : ℝ) / 40) =
        (2 : ℝ) ^ bigQ * (2 : ℝ) ^ ((rIdx : ℝ) / 40) * (q : ℝ) ^ ((33 : ℝ) / 40) *
          (1 + (rem : ℝ) / ((q * denP : Nat) : ℝ)) ^ ((33 : ℝ) / 40) := by
      rw [hsplit, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h33e : (e : ℝ) * (33 / 40) = (bigQ : ℝ) + (rIdx : ℝ) / 40 := by
        have hdm := Int.mul_ediv_add_emod (33 * e) 40
        have hrnn : 0 ≤ Int.emod (33 * e) 40 := Int.emod_nonneg _ (by norm_num)
        have h1 : (40 : ℝ) * (bigQ : ℝ) + (rIdx : ℝ) = 33 * (e : ℝ) := by
          have : 40 * bigQ + (rIdx : Int) = 33 * e := by
            dsimp [bigQ, rIdx]; rw [Int.toNat_of_nonneg hrnn]; exact hdm
          exact_mod_cast this
        linarith
      rw [h33e, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
    obtain ⟨hbLo, hbHi⟩ := binom33Iv_sound (Nat.mul_pos hq_pos hdenP_pos) hrem_le
    obtain ⟨hrLo, hrHi⟩ := r33Lo_real_bounds (by omega : 1 ≤ q) (by omega : q ≤ 1024)
    obtain ⟨htLo, htHi⟩ := twoPow40_real_bounds hrIdx_lt
    set bPair := binom33Iv rem (q * denP)
    set pLo : Nat := multNum * r33Lo q * twoPow40Lo rIdx * bPair.1
    set pHi : Nat := multNum * (r33Lo q + 1) * twoPow40Hi rIdx * bPair.2
    set d0 : Nat := multDen * rpowBaseDiv
    have hd0_pos : 0 < d0 := Nat.mul_pos hmd (by dsimp [rpowBaseDiv, s33Scale, opScale, sBinScale]; positivity)
    have hbase_eq : (rpowBaseDiv : ℝ) * opScale = (s33Scale : ℝ) * s33Scale * sBinScale := by
      dsimp [rpowBaseDiv, s33Scale, opScale, sBinScale]; norm_num
    have hprod_lo : (pLo : ℝ) / (d0 : ℝ) / opScale ≤
        (multNum : ℝ) / multDen * ((2 : ℝ) ^ ((rIdx : ℝ) / 40) * (q : ℝ) ^ ((33 : ℝ) / 40) *
          (1 + (rem : ℝ) / ((q * denP : Nat) : ℝ)) ^ ((33 : ℝ) / 40)) := by
      have h1 : (pLo : ℝ) / (d0 : ℝ) / opScale =
          (multNum : ℝ) / multDen * (((twoPow40Lo rIdx : ℝ) / s33Scale) *
            ((r33Lo q : ℝ) / s33Scale) * ((bPair.1 : ℝ) / sBinScale)) := by
        dsimp only [pLo, d0]; push_cast
        have h1 : (s33Scale : ℝ) ≠ 0 := by dsimp [s33Scale]; positivity
        have h2 : (sBinScale : ℝ) ≠ 0 := by dsimp [sBinScale]; positivity
        have h4 : (multDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmd.ne'
        rw [div_div, show (multDen : ℝ) * rpowBaseDiv * opScale = multDen * (s33Scale * s33Scale * sBinScale) by
          rw [mul_assoc, hbase_eq]]
        field_simp [h1, h2, h4]
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul htLo hrLo (by positivity) (Real.rpow_nonneg (by norm_num) _))
          hbLo (by positivity) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (by positivity)
    have hprod_hi : (multNum : ℝ) / multDen * ((2 : ℝ) ^ ((rIdx : ℝ) / 40) * (q : ℝ) ^ ((33 : ℝ) / 40) *
          (1 + (rem : ℝ) / ((q * denP : Nat) : ℝ)) ^ ((33 : ℝ) / 40)) ≤
        (pHi : ℝ) / (d0 : ℝ) / opScale := by
      have h1 : (pHi : ℝ) / (d0 : ℝ) / opScale =
          (multNum : ℝ) / multDen * (((twoPow40Hi rIdx : ℝ) / s33Scale) *
            (((r33Lo q + 1 : Nat) : ℝ) / s33Scale) * ((bPair.2 : ℝ) / sBinScale)) := by
        dsimp only [pHi, d0]; push_cast
        have h1 : (s33Scale : ℝ) ≠ 0 := by dsimp [s33Scale]; positivity
        have h2 : (sBinScale : ℝ) ≠ 0 := by dsimp [sBinScale]; positivity
        have h4 : (multDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmd.ne'
        rw [div_div, show (multDen : ℝ) * rpowBaseDiv * opScale = multDen * (s33Scale * s33Scale * sBinScale) by
          rw [mul_assoc, hbase_eq]]
        field_simp [h1, h2, h4]
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul htHi hrHi (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
          hbHi (Real.rpow_nonneg (by positivity) _) (by positivity))
        (by positivity)
    rw [hpow_fac]
    have hreord : (multNum : ℝ) / multDen * ((2 : ℝ) ^ bigQ * (2 : ℝ) ^ ((rIdx : ℝ) / 40) *
        (q : ℝ) ^ ((33 : ℝ) / 40) * (1 + (rem : ℝ) / ((q * denP : Nat) : ℝ)) ^ ((33 : ℝ) / 40)) =
      (2 : ℝ) ^ bigQ * ((multNum : ℝ) / multDen * ((2 : ℝ) ^ ((rIdx : ℝ) / 40) *
        (q : ℝ) ^ ((33 : ℝ) / 40) * (1 + (rem : ℝ) / ((q * denP : Nat) : ℝ)) ^ ((33 : ℝ) / 40))) := by ring
    rw [hreord]
    by_cases hQ : bigQ ≥ 0
    · rw [ite_eq_left hQ]
      have h2Q : (2 : ℝ) ^ bigQ.toNat = (2 : ℝ) ^ bigQ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hQ]
      constructor
      · have hd1 := op_nat_div_le_real (pLo <<< bigQ.toNat) d0 hd0_pos
        have hsh : ((pLo <<< bigQ.toNat : Nat) : ℝ) = (pLo : ℝ) * (2 : ℝ) ^ bigQ := by
          rw [Nat.shiftLeft_eq]; push_cast; rw [h2Q]
        have h2 : (((pLo <<< bigQ.toNat) / d0 : Nat) : ℝ) / opScale ≤ (2 : ℝ) ^ bigQ * ((pLo : ℝ) / d0 / opScale) := by
          have := div_le_div_of_nonneg_right hd1 (by dsimp [opScale]; positivity : (0 : ℝ) ≤ opScale)
          rw [hsh] at this; linarith [show (pLo : ℝ) * (2 : ℝ) ^ bigQ / d0 / opScale =
            (2 : ℝ) ^ bigQ * ((pLo : ℝ) / d0 / opScale) by ring]
        exact le_trans h2 (mul_le_mul_of_nonneg_left hprod_lo (zpow_nonneg (by norm_num) _))
      · have hd2 := op_real_le_nat_ceil_div (pHi <<< bigQ.toNat) d0 hd0_pos
        have hsh : ((pHi <<< bigQ.toNat : Nat) : ℝ) = (pHi : ℝ) * (2 : ℝ) ^ bigQ := by
          rw [Nat.shiftLeft_eq]; push_cast; rw [h2Q]
        have h2 : (2 : ℝ) ^ bigQ * ((pHi : ℝ) / d0 / opScale) ≤
            ((((pHi <<< bigQ.toNat) + d0 - 1) / d0 : Nat) : ℝ) / opScale := by
          have := div_le_div_of_nonneg_right hd2 (by dsimp [opScale]; positivity : (0 : ℝ) ≤ opScale)
          rw [hsh] at this; linarith [show (pHi : ℝ) * (2 : ℝ) ^ bigQ / d0 / opScale =
            (2 : ℝ) ^ bigQ * ((pHi : ℝ) / d0 / opScale) by ring]
        exact le_trans (mul_le_mul_of_nonneg_left hprod_hi (zpow_nonneg (by norm_num) _)) h2
    · rw [ite_eq_right hQ]
      have hQneg : 0 ≤ -bigQ := by omega
      have hdv_pos : 0 < d0 <<< (-bigQ).toNat := by
        rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hd0_pos (pow_pos (by norm_num) _)
      have h2Q : (2 : ℝ) ^ (-bigQ).toNat = ((2 : ℝ) ^ bigQ)⁻¹ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hQneg, zpow_neg]
      have hdiv_eq : ∀ z : ℝ, z / ((d0 <<< (-bigQ).toNat : Nat) : ℝ) / opScale =
          (2 : ℝ) ^ bigQ * (z / d0 / opScale) := fun z => by
        rw [Nat.shiftLeft_eq]; push_cast; rw [h2Q]
        have h2ne : (2 : ℝ) ^ bigQ ≠ 0 := zpow_ne_zero _ (by norm_num)
        field_simp [h2ne]
      constructor
      · have hd1 := op_nat_div_le_real pLo (d0 <<< (-bigQ).toNat) hdv_pos
        have h2 := div_le_div_of_nonneg_right hd1 (by dsimp [opScale]; positivity : (0 : ℝ) ≤ opScale)
        rw [hdiv_eq] at h2
        exact le_trans h2 (mul_le_mul_of_nonneg_left hprod_lo (zpow_nonneg (by norm_num) _))
      · have hd2 := op_real_le_nat_ceil_div pHi (d0 <<< (-bigQ).toNat) hdv_pos
        have h2 := div_le_div_of_nonneg_right hd2 (by dsimp [opScale]; positivity : (0 : ℝ) ≤ opScale)
        rw [hdiv_eq] at h2
        exact le_trans (mul_le_mul_of_nonneg_left hprod_hi (zpow_nonneg (by norm_num) _)) h2

lemma powNeg47Iv_sound {num den : Nat} (k : Nat) (hn : 0 < num) (hd : 0 < den) :
    ((powNeg47Iv num den k).1 : ℝ) / opScale ≤ ((num : ℝ) / den) ^ (-alphaVal - k) ∧
      ((num : ℝ) / den) ^ (-alphaVal - k) ≤ ((powNeg47Iv num den k).2 : ℝ) / opScale := by
  have hx : (0 : ℝ) < (num : ℝ) / den := by positivity
  have heq : ((num : ℝ) / den) ^ (-alphaVal - (k : ℝ)) =
      ((den ^ (2 + k) : Nat) : ℝ) / ((num ^ (2 + k) : Nat) : ℝ) * ((num : ℝ) / den) ^ ((33 : ℝ) / 40) := by
    have h1 : ((den ^ (2 + k) : Nat) : ℝ) / ((num ^ (2 + k) : Nat) : ℝ) = ((num : ℝ) / den) ^ (-((2 + k : Nat) : ℝ)) := by
      rw [Real.rpow_neg hx.le, Real.rpow_natCast, div_pow, inv_div]; push_cast; rfl
    rw [h1, ← Real.rpow_add hx]; congr 1; push_cast; norm_num [alphaVal]; ring
  rw [heq]
  exact rpow33ScaledIv_sound hn hd (pow_pos hn (2 + k))

lemma powNeg2aIv_sound {num den : Nat} (k : Nat) (hn : 0 < num) (hd : 0 < den) :
    ((powNeg2aIv num den k).1 : ℝ) / opScale ≤ ((num : ℝ) / den) ^ (-2 * alphaVal - k) ∧
      ((num : ℝ) / den) ^ (-2 * alphaVal - k) ≤ ((powNeg2aIv num den k).2 : ℝ) / opScale := by
  have hx : (0 : ℝ) < (num : ℝ) / den := by positivity
  obtain ⟨haLo, haHi⟩ := powNeg47Iv_sound 0 hn hd
  simp only [Nat.cast_zero, sub_zero] at haLo haHi
  have hsq : ((num : ℝ) / den) ^ (-2 * alphaVal - (k : ℝ)) =
      (((num : ℝ) / den) ^ (-alphaVal)) * (((num : ℝ) / den) ^ (-alphaVal)) *
        (((den ^ k : Nat) : ℝ) / ((num ^ k : Nat) : ℝ)) := by
    have h1 : ((den ^ k : Nat) : ℝ) / ((num ^ k : Nat) : ℝ) = ((num : ℝ) / den) ^ (-(k : ℝ)) := by
      push_cast; rw [Real.rpow_neg hx.le, Real.rpow_natCast, div_pow, inv_div]
    rw [h1, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  unfold powNeg2aIv
  set a := powNeg47Iv num den 0
  set nm := num ^ k * opScale
  have hnm : 0 < nm := Nat.mul_pos (pow_pos hn k) (by dsimp [opScale]; positivity)
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  rw [hsq]
  constructor
  · have h1 := div_le_div_of_nonneg_right (op_nat_div_le_real (a.1 * a.1 * den ^ k) nm hnm) hsc.le
    refine le_trans h1 ?_
    have h2 : ((a.1 * a.1 * den ^ k : Nat) : ℝ) / (nm : ℝ) / opScale =
        ((a.1 : ℝ) / opScale) * ((a.1 : ℝ) / opScale) * (((den ^ k : Nat) : ℝ) / ((num ^ k : Nat) : ℝ)) := by
      dsimp only [nm]; push_cast; field_simp [hsc.ne', (Nat.cast_ne_zero.mpr (pow_pos hn k).ne')]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul haLo haLo (by positivity) (Real.rpow_nonneg hx.le _)) (by positivity)
  · have h1 := div_le_div_of_nonneg_right (op_real_le_nat_ceil_div (a.2 * a.2 * den ^ k) nm hnm) hsc.le
    refine le_trans ?_ h1
    have h2 : ((a.2 * a.2 * den ^ k : Nat) : ℝ) / (nm : ℝ) / opScale =
        ((a.2 : ℝ) / opScale) * ((a.2 : ℝ) / opScale) * (((den ^ k : Nat) : ℝ) / ((num ^ k : Nat) : ℝ)) := by
      dsimp only [nm]; push_cast; field_simp [hsc.ne', (Nat.cast_ne_zero.mpr (pow_pos hn k).ne')]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul haHi haHi (Real.rpow_nonneg hx.le _) (by positivity)) (by positivity)

end C47aHardyLittlewoodUB

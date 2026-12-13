module

public import HardyLittlewoodMaximalUB.OperatorCertIntSound
public import HardyLittlewoodMaximalUB.NonnegCert


@[expose] public section

open MeasureTheory Set

namespace C47aHardyLittlewoodUB

lemma aOp_kCand_nonneg_of_kCand_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hk0 : kCand x y = 0) :
    0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  have hxnn : 0 ≤ hxOp (fun a => kCand a.1 a.2) x y := by
    dsimp only [hxOp]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    dsimp only [hxIntegrand]
    rw [hk0, mul_zero, sub_zero]
    refine div_nonneg (add_nonneg (kCand_cert_C2 (x + s) y (Or.inr hy.ne'))
      (kCand_cert_C2 (x - s) y (Or.inr hy.ne'))) (Real.rpow_nonneg hs.le _)
  have hynn : 0 ≤ hyOp (fun a => kCand a.1 a.2) x y := by
    dsimp only [hyOp, hxOp]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    dsimp only [hxIntegrand]
    rw [hk0, mul_zero, sub_zero]
    refine div_nonneg (add_nonneg (kCand_cert_C2 x (y + s) (Or.inl hx.ne'))
      (kCand_cert_C2 x (y - s) (Or.inl hx.ne'))) (Real.rpow_nonneg hs.le _)
  dsimp only [aOp]; linarith

lemma checkOpNonInterior_sound {ax ay : ℤ} {dwx dwy : Nat} {splNet : Net4Iv} {C : Fin 4 → Fin 4 → ℝ}
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hC : ∀ k l : Fin 4, ((net4Get splNet k l).1 : ℝ) / opScale ≤ C k l ∧ C k l ≤ ((net4Get splNet k l).2 : ℝ) / opScale)
    (hchk : checkOpNonInterior ax dwx ay dwy splNet = true)
    {s t : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hx0 : (0 : ℝ) < (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal)
    (hy0 : (0 : ℝ) < (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal)
    (hneR : (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal +
            (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal ≠ rVal)
    (hspl : ∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ) ≤
      aOp (fun a => kSpline a.1 a.2)
        ((((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal)
        ((((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal)) :
    0 ≤ aOp (fun a => kCand a.1 a.2)
      ((((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal)
      ((((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal) := by
  unfold checkOpNonInterior at hchk
  dsimp only at hchk
  set dwM := max dwx dwy
  set sX : Nat := 1 <<< (dwM - dwx); set sY : Nat := 1 <<< (dwM - dwy)
  set den : Nat := 64 * (1 <<< dwM)
  set x0 : Nat := ax.toNat * sX; set x1 : Nat := (ax.toNat + 1) * sX
  set y0 : Nat := ay.toNat * sY; set y1 : Nat := (ay.toNat + 1) * sY
  set x : ℝ := (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal
  set y : ℝ := (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal
  have hden_pos : (0 : ℝ) < den := by dsimp [den]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  obtain ⟨_, _, ⟨hxLo, hxHi⟩, ⟨hyLo, hyHi⟩⟩ := box_coord_identities hax hay hs1 hs2 ht1 ht2
  have hspl_lb : (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) ≤ aOp (fun a => kSpline a.1 a.2) x y :=
    le_trans (bernCenteredMin9Int_sound splNet C hC hs1 hs2 ht1 ht2) hspl
  rw [aOp_kCand_eq hx0 hy0 hneR]
  by_cases hext : 33 * den ≤ 20 * (x0 + y0)
  · simp only [hext, ↓reduceIte] at hchk
    have hxy_ge : rVal ≤ x + y := by
      have h1 : ((33 * den : Nat) : ℝ) ≤ ((20 * (x0 + y0) : Nat) : ℝ) := Nat.cast_le.mpr hext
      dsimp [rVal]; push_cast at h1
      have : (33 : ℝ) / 20 ≤ ((x0 : ℝ) + y0) / den := by rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
      linarith [show (x0 : ℝ) / den + (y0 : ℝ) / den = ((x0 : ℝ) + y0) / den by ring]
    have hxy_gt : rVal < x + y := lt_of_le_of_ne hxy_ge hneR.symm
    by_cases hbm : 0 ≤ bernCenteredMin9Int splNet
    · have hbmR : (0 : ℝ) ≤ (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) :=
        div_nonneg (by exact_mod_cast hbm) (by positivity)
      have hrad_nn : 0 ≤ ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) x y := by
        rw [aOp_kRad_exterior hx0 hy0 hxy_gt]
        have hnn_line : ∀ u v : ℝ, 0 < u → 0 < v → rVal < u + v → 0 ≤ extLineIntegral u v := fun u v hu hv huv => by
          dsimp only [extLineIntegral]; split_ifs with hvR
          · refine intervalIntegral.integral_nonneg hvR.le fun z hz => ?_
            refine mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hv hz.1).le _) ?_
            exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith [hz.2]) (by linarith [hz.1]) (by linarith [alphaVal_pos]))
          · exact le_rfl
        exact mul_nonneg (by dsimp [cRadNum, coeffDen]; positivity)
          (by linarith [hnn_line x y hx0 hy0 hxy_gt, hnn_line y x hy0 hx0 (by linarith)])
      linarith
    · simp only [hbm, ↓reduceIte] at hchk
      set g : Nat := if 20 * (x1 + y1) < 34 * den then 512 else 32
      set eIdx := lookupExt ((x1 * g + den - 1) / den) g ((y1 * g + den - 1) / den) g
      by_cases hidx : eIdx < extCount
      · have hbi : (!(decide (eIdx < extCount))) = false := by simp [hidx]
        simp only [hbi, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
        rcases hchk with ⟨hxle, hyle, hsum⟩
        obtain ⟨hx1p, hy1p, _, _⟩ := extRow_sound hidx
        have helb := extRow_antitone_sound hidx hx0 hy0 hxy_gt
        generalize he_eq : extRow eIdx = er at *
        have hx1d : (0 : ℝ) < er.xd := by
          by_contra h; push Not at h; have : er.xd = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
          simp [this] at hx1p
        have hy1d : (0 : ℝ) < er.yd := by
          by_contra h; push Not at h; have : er.yd = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
          simp [this] at hy1p
        have hxr : x ≤ (er.xn : ℝ) / er.xd := by
          refine le_trans hxHi ?_; rw [div_le_div_iff₀ hden_pos hx1d]; exact_mod_cast hxle
        have hyr : y ≤ (er.yn : ℝ) / er.yd := by
          refine le_trans hyHi ?_; rw [div_le_div_iff₀ hden_pos hy1d]; exact_mod_cast hyle
        have helb' := helb hxr hyr
        have hsumR : (0 : ℝ) ≤ (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + ((er.lb : Nat) : ℝ) / opScale := by
          have h1 : (0 : ℝ) ≤ ((bernCenteredMin9Int splNet + 9 * (er.lb : ℤ) : ℤ) : ℝ) / (9 * opScale) :=
            div_nonneg (by exact_mod_cast hsum) (by positivity)
          push_cast at h1; linarith only [h1, show ((bernCenteredMin9Int splNet : ℝ) + 9 * ((er.lb : Nat) : ℝ)) / (9 * opScale) =
            (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + ((er.lb : Nat) : ℝ) / opScale by
            field_simp [hsc.ne']]
        linarith only [hspl_lb, helb', hsumR]
      · have hbi : (!(decide (eIdx < extCount))) = true := by simp [hidx]
        simp only [hbi, ↓reduceIte] at hchk
        exact absurd hchk (by decide)
  · simp only [hext, ↓reduceIte] at hchk
    set r1p := if 20 * (x1 + y1) ≤ 33 * den then (x1 + y1, den) else (33, 20)
    set sHiIdx := snapRadCeil r1p.1 r1p.2
    set t1Idx := snapTailCeil (33 * den - 20 * (x0 + y0)) (20 * den)
    set t2Idx := snapTailCeil (33 * den + 20 * x1 - 20 * y0) (20 * den)
    set t3Idx := snapTailCeil (33 * den + 20 * y1 - 20 * x0) (20 * den)
    by_cases hidx : sHiIdx < radCount ∧ t1Idx < tailCount ∧ t2Idx < tailCount ∧ t3Idx < tailCount
    · rcases hidx with ⟨hs_lt, ht1_lt, ht2_lt, ht3_lt⟩
      have hbi : (!(decide (sHiIdx < radCount) && decide (t1Idx < tailCount) &&
          decide (t2Idx < tailCount) && decide (t3Idx < tailCount))) = false := by
        simp [hs_lt, ht1_lt, ht2_lt, ht3_lt]
      simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨hrs0, hr0, _, _, _⟩ := radRow_sound hs_lt
      obtain ⟨ht10, h10, _, _, _⟩ := tailRow_sound ht1_lt
      obtain ⟨ht20, h20, _, _, _⟩ := tailRow_sound ht2_lt
      obtain ⟨ht30, h30, _, _, _⟩ := tailRow_sound ht3_lt
      generalize hrs_eq : radRow sHiIdx = rs at *
      generalize ht1_eq : tailRow t1Idx = t1 at *
      generalize ht2_eq : tailRow t2Idx = t2 at *
      generalize ht3_eq : tailRow t3Idx = t3 at *
      by_cases hanti : r1p.1 * rs.den ≤ rs.num * r1p.2 ∧
          (33 * den - 20 * (x0 + y0)) * t1.den ≤ t1.num * (20 * den) ∧
          (33 * den + 20 * x1 - 20 * y0) * t2.den ≤ t2.num * (20 * den) ∧
          (33 * den + 20 * y1 - 20 * x0) * t3.den ≤ t3.num * (20 * den) ∧
          20 * y0 ≤ 33 * den + 20 * x1 ∧
          20 * x0 ≤ 33 * den + 20 * y1
      · have hba : (!(decide (r1p.1 * rs.den ≤ rs.num * r1p.2 ∧
            (33 * den - 20 * (x0 + y0)) * t1.den ≤ t1.num * (20 * den) ∧
            (33 * den + 20 * x1 - 20 * y0) * t2.den ≤ t2.num * (20 * den) ∧
            (33 * den + 20 * y1 - 20 * x0) * t3.den ≤ t3.num * (20 * den) ∧
            20 * y0 ≤ 33 * den + 20 * x1 ∧
            20 * x0 ≤ 33 * den + 20 * y1))) = false := by simp [hanti]
        simp only [hba, Bool.false_eq_true, ↓reduceIte] at hchk
        rcases hanti with ⟨hs_le, ht1_le, ht2_le, ht3_le, hy0_le, hx0_le⟩
        set intLb : ℤ := Int.ediv ((cRadNum : ℤ) * (rs.v0Lo + 4 * t1.v0Lo + 2 * t2.v0Lo + 2 * t3.v0Lo)) (coeffDen : ℤ)
        have hint_rad : x + y < rVal → (intLb : ℝ) / opScale ≤ ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) x y := by
          intro hxy_lt
          rw [aOp_kRad_interior hx0 hy0 hxy_lt]
          have hrs_d : (0 : ℝ) < rs.den := by
            by_contra h; push Not at h; have : rs.den = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
            simp [this] at hrs0
          have ht1_d : (0 : ℝ) < t1.den := by
            by_contra h; push Not at h; have : t1.den = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
            simp [this] at ht10
          have ht2_d : (0 : ℝ) < t2.den := by
            by_contra h; push Not at h; have : t2.den = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
            simp [this] at ht20
          have ht3_d : (0 : ℝ) < t3.den := by
            by_contra h; push Not at h; have : t3.den = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
            simp [this] at ht30
          have hxy_le_s : x + y ≤ (rs.num : ℝ) / rs.den := by
            by_cases hleR : 20 * (x1 + y1) ≤ 33 * den
            · have hr1e : r1p = (x1 + y1, den) := by dsimp [r1p]; simp [hleR]
              rw [hr1e] at hs_le
              have hdiv : ((x1 : ℝ) + y1) / den ≤ (rs.num : ℝ) / rs.den := by
                rw [div_le_div_iff₀ hden_pos hrs_d]; exact_mod_cast hs_le
              linarith only [hxHi, hyHi, hdiv, show (x1 : ℝ) / den + (y1 : ℝ) / den = ((x1 : ℝ) + y1) / den by ring]
            · have hr1e : r1p = (33, 20) := by dsimp [r1p]; simp [hleR]
              rw [hr1e] at hs_le
              have hdiv : rVal ≤ (rs.num : ℝ) / rs.den := by
                dsimp [rVal]; rw [div_le_div_iff₀ (by norm_num) hrs_d]; exact_mod_cast hs_le
              linarith only [hxy_lt, hdiv]
          have hd1_le : rVal - x - y ≤ (t1.num : ℝ) / t1.den := by
            have hle1 : 20 * (x0 + y0) ≤ 33 * den := by omega
            have h1 : (((33 * den - 20 * (x0 + y0)) * t1.den : Nat) : ℝ) ≤ ((t1.num * (20 * den) : Nat) : ℝ) := Nat.cast_le.mpr ht1_le
            rw [Nat.cast_mul, Nat.cast_sub hle1] at h1; push_cast at h1
            have hdiv : (33 : ℝ) / 20 - (x0 : ℝ) / den - (y0 : ℝ) / den ≤ (t1.num : ℝ) / t1.den := by
              rw [show (33 : ℝ) / 20 - (x0 : ℝ) / den - (y0 : ℝ) / den = (33 * den - 20 * ((x0 : ℝ) + y0)) / (20 * den) by
                field_simp [hden_pos.ne']; ring, div_le_div_iff₀ (by positivity) ht1_d]; linarith only [h1]
            dsimp [rVal]; linarith only [hxLo, hyLo, hdiv]
          have hd2_le : rVal + x - y ≤ (t2.num : ℝ) / t2.den := by
            have h1 : (((33 * den + 20 * x1 - 20 * y0) * t2.den : Nat) : ℝ) ≤ ((t2.num * (20 * den) : Nat) : ℝ) := Nat.cast_le.mpr ht2_le
            rw [Nat.cast_mul, Nat.cast_sub hy0_le] at h1; push_cast at h1
            have hdiv : (33 : ℝ) / 20 + (x1 : ℝ) / den - (y0 : ℝ) / den ≤ (t2.num : ℝ) / t2.den := by
              rw [show (33 : ℝ) / 20 + (x1 : ℝ) / den - (y0 : ℝ) / den = (33 * den + 20 * x1 - 20 * y0) / (20 * den) by
                field_simp [hden_pos.ne'], div_le_div_iff₀ (by positivity) ht2_d]; linarith only [h1]
            dsimp [rVal]; linarith only [hxHi, hyLo, hdiv]
          have hd3_le : rVal + y - x ≤ (t3.num : ℝ) / t3.den := by
            have h1 : (((33 * den + 20 * y1 - 20 * x0) * t3.den : Nat) : ℝ) ≤ ((t3.num * (20 * den) : Nat) : ℝ) := Nat.cast_le.mpr ht3_le
            rw [Nat.cast_mul, Nat.cast_sub hx0_le] at h1; push_cast at h1
            have hdiv : (33 : ℝ) / 20 + (y1 : ℝ) / den - (x0 : ℝ) / den ≤ (t3.num : ℝ) / t3.den := by
              rw [show (33 : ℝ) / 20 + (y1 : ℝ) / den - (x0 : ℝ) / den = (33 * den + 20 * y1 - 20 * x0) / (20 * den) by
                field_simp [hden_pos.ne'], div_le_div_iff₀ (by positivity) ht3_d]; linarith only [h1]
            dsimp [rVal]; linarith only [hyHi, hxLo, hdiv]
          have ha0 : cHom * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal) ≤ cHom * (x + y) ^ (-2 * alphaVal) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith only [hx0, hy0]) hxy_le_s (by norm_num [alphaVal]))
              (by linarith [cHom_ge_4239185])
          have ha1 : tailIntegral ((t1.num : ℝ) / t1.den) ≤ tailIntegral (rVal - x - y) := by
            have h := tailDeriv_antitone_abs (k := 0) (by linarith only [hxy_lt]) hd1_le
            simpa [tailDeriv_zero] using h
          have ha2 : tailIntegral ((t2.num : ℝ) / t2.den) ≤ tailIntegral (rVal + x - y) := by
            have h := tailDeriv_antitone_abs (k := 0) (by linarith only [hx0, hy0, hxy_lt]) hd2_le
            simpa [tailDeriv_zero] using h
          have ha3 : tailIntegral ((t3.num : ℝ) / t3.den) ≤ tailIntegral (rVal + y - x) := by
            have h := tailDeriv_antitone_abs (k := 0) (by linarith only [hx0, hy0, hxy_lt]) hd3_le
            simpa [tailDeriv_zero] using h
          rw [tailDeriv_zero] at h10 h20 h30
          have hcd : (0 : ℤ) < coeffDen := by norm_num [coeffDen]
          refine le_trans (div_le_div_of_nonneg_right
            (int_ediv_le_real ((cRadNum : ℤ) * (rs.v0Lo + 4 * t1.v0Lo + 2 * t2.v0Lo + 2 * t3.v0Lo)) (coeffDen : ℤ) hcd) hsc.le) ?_
          rw [show (((cRadNum : ℤ) * (rs.v0Lo + 4 * t1.v0Lo + 2 * t2.v0Lo + 2 * t3.v0Lo) : ℤ) : ℝ) / (coeffDen : ℤ) / opScale =
              ((cRadNum : ℝ) / coeffDen) * ((rs.v0Lo : ℝ) / opScale + 4 * ((t1.v0Lo : ℝ) / opScale) +
                2 * ((t2.v0Lo : ℝ) / opScale) + 2 * ((t3.v0Lo : ℝ) / opScale)) by push_cast; ring]
          exact mul_le_mul_of_nonneg_left (by linarith only [hr0.1, h10.1, h20.1, h30.1, ha0, ha1, ha2, ha3])
            (by dsimp [cRadNum, coeffDen]; positivity)
        by_cases hleR : 20 * (x1 + y1) ≤ 33 * den
        · simp only [hleR, ↓reduceIte, decide_eq_true_eq] at hchk
          have hxy_leR : x + y ≤ rVal := by
            have h1 : ((20 * (x1 + y1) : Nat) : ℝ) ≤ ((33 * den : Nat) : ℝ) := Nat.cast_le.mpr hleR
            dsimp [rVal]; push_cast at h1
            have hdiv : ((x1 : ℝ) + y1) / den ≤ 33 / 20 := by rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith only [h1]
            linarith only [hxHi, hyHi, hdiv, show (x1 : ℝ) / den + (y1 : ℝ) / den = ((x1 : ℝ) + y1) / den by ring]
          have hxy_lt : x + y < rVal := lt_of_le_of_ne hxy_leR hneR
          have hsumR : (0 : ℝ) ≤ (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + (intLb : ℝ) / opScale := by
            have h1 : (0 : ℝ) ≤ ((bernCenteredMin9Int splNet + 9 * intLb : ℤ) : ℝ) / (9 * opScale) :=
              div_nonneg (by exact_mod_cast hchk) (by positivity)
            push_cast at h1; linarith only [h1, show ((bernCenteredMin9Int splNet : ℝ) + 9 * (intLb : ℝ)) / (9 * opScale) =
              (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + (intLb : ℝ) / opScale by field_simp [hsc.ne']]
          linarith only [hspl_lb, hint_rad hxy_lt, hsumR]
        · simp only [hleR, ↓reduceIte] at hchk
          set eIdx := lookupExt x1 den y1 den
          by_cases heIdx : eIdx < extCount
          · have hbe : (!(decide (eIdx < extCount))) = false := by simp [heIdx]
            simp only [hbe, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
            rcases hchk with ⟨hxle, hyle, hsum⟩
            have hmin1 : 0 ≤ bernCenteredMin9Int splNet + 9 * intLb := by omega
            have hmin2 : 0 ≤ bernCenteredMin9Int splNet + 9 * ((extRow eIdx).lb : ℤ) := by omega
            rcases lt_or_gt_of_ne hneR with hxy_lt | hxy_gt
            · have hsumR : (0 : ℝ) ≤ (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + (intLb : ℝ) / opScale := by
                have h1 : (0 : ℝ) ≤ ((bernCenteredMin9Int splNet + 9 * intLb : ℤ) : ℝ) / (9 * opScale) :=
                  div_nonneg (by exact_mod_cast hmin1) (by positivity)
                push_cast at h1; linarith only [h1, show ((bernCenteredMin9Int splNet : ℝ) + 9 * (intLb : ℝ)) / (9 * opScale) =
                  (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + (intLb : ℝ) / opScale by field_simp [hsc.ne']]
              linarith only [hspl_lb, hint_rad hxy_lt, hsumR]
            · obtain ⟨hx1p, hy1p, _, _⟩ := extRow_sound heIdx
              have helb := extRow_antitone_sound heIdx hx0 hy0 hxy_gt
              generalize he_eq : extRow eIdx = er at *
              have hx1d : (0 : ℝ) < er.xd := by
                by_contra h; push Not at h; have : er.xd = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
                simp [this] at hx1p
              have hy1d : (0 : ℝ) < er.yd := by
                by_contra h; push Not at h; have : er.yd = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
                simp [this] at hy1p
              have hxr : x ≤ (er.xn : ℝ) / er.xd := by
                refine le_trans hxHi ?_; rw [div_le_div_iff₀ hden_pos hx1d]; exact_mod_cast hxle
              have hyr : y ≤ (er.yn : ℝ) / er.yd := by
                refine le_trans hyHi ?_; rw [div_le_div_iff₀ hden_pos hy1d]; exact_mod_cast hyle
              have helb' := helb hxr hyr
              have hsumR : (0 : ℝ) ≤ (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + ((er.lb : Nat) : ℝ) / opScale := by
                have h1 : (0 : ℝ) ≤ ((bernCenteredMin9Int splNet + 9 * (er.lb : ℤ) : ℤ) : ℝ) / (9 * opScale) :=
                  div_nonneg (by exact_mod_cast hmin2) (by positivity)
                push_cast at h1; linarith only [h1, show ((bernCenteredMin9Int splNet : ℝ) + 9 * ((er.lb : Nat) : ℝ)) / (9 * opScale) =
                  (bernCenteredMin9Int splNet : ℝ) / (9 * opScale) + ((er.lb : Nat) : ℝ) / opScale by
                  field_simp [hsc.ne']]
              linarith only [hspl_lb, helb', hsumR]
          · have hbe : (!(decide (eIdx < extCount))) = true := by simp [heIdx]
            simp only [hbe, ↓reduceIte] at hchk
            exact absurd hchk (by decide)
      · have hba : (!(decide (r1p.1 * rs.den ≤ rs.num * r1p.2 ∧
            (33 * den - 20 * (x0 + y0)) * t1.den ≤ t1.num * (20 * den) ∧
            (33 * den + 20 * x1 - 20 * y0) * t2.den ≤ t2.num * (20 * den) ∧
            (33 * den + 20 * y1 - 20 * x0) * t3.den ≤ t3.num * (20 * den) ∧
            20 * y0 ≤ 33 * den + 20 * x1 ∧
            20 * x0 ≤ 33 * den + 20 * y1))) = true := by simp [hanti]
        simp only [hba, ↓reduceIte] at hchk
        exact absurd hchk (by decide)
    · have hbi : (!(decide (sHiIdx < radCount) && decide (t1Idx < tailCount) &&
          decide (t2Idx < tailCount) && decide (t3Idx < tailCount))) = true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rcases not_and_or.mp hidx with h1 | hrest
        · exact Or.inl (Or.inl (Or.inl h1))
        · rcases not_and_or.mp hrest with h2 | hrest2
          · exact Or.inl (Or.inl (Or.inr h2))
          · rcases not_and_or.mp hrest2 with h3 | h4
            · exact Or.inl (Or.inr h3)
            · exact Or.inr h4
      simp only [hbi, ↓reduceIte] at hchk
      exact absurd hchk (by decide)

end C47aHardyLittlewoodUB

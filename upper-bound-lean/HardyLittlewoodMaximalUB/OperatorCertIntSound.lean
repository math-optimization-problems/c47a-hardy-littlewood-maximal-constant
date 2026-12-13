module

public import HardyLittlewoodMaximalUB.OperatorCertEngine


@[expose] public section

namespace C47aHardyLittlewoodUB

private lemma rpow_neg2a_taylor3_lower {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s) (hs2 : s < 2 * s₀) :
    cHom * s₀ ^ (-2 * alphaVal) +
      (cHom * (-1 : ℝ) ^ 1 * ascPoch (2 * alphaVal) 1 * s₀ ^ (-2 * alphaVal - 1)) * (s - s₀) +
      (cHom * (-1 : ℝ) ^ 2 * ascPoch (2 * alphaVal) 2 * s₀ ^ (-2 * alphaVal - 2)) / 2 * (s - s₀) ^ 2 +
      (cHom * (-1 : ℝ) ^ 3 * ascPoch (2 * alphaVal) 3 * s₀ ^ (-2 * alphaVal - 3)) / 6 * (s - s₀) ^ 3 ≤
      cHom * s ^ (-2 * alphaVal) := by
  have h1 := rpow_neg_taylor3_lower (e := 2 * alphaVal) (by norm_num [alphaVal]) hs₀ hs hs2
  have hc0 : 0 ≤ cHom := by linarith [cHom_ge_4239185]
  have hmul := mul_le_mul_of_nonneg_left h1 hc0
  rw [show -(2 * alphaVal) = -2 * alphaVal by ring] at hmul
  refine le_trans (le_of_eq ?_) hmul
  have r1 : s₀ ^ (-2 * alphaVal - 1) = s₀ ^ (-2 * alphaVal) / s₀ := by
    rw [Real.rpow_sub hs₀, Real.rpow_one]
  have r2 : s₀ ^ (-2 * alphaVal - 2) = s₀ ^ (-2 * alphaVal) / s₀ ^ 2 := by
    rw [Real.rpow_sub hs₀, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have r3 : s₀ ^ (-2 * alphaVal - 3) = s₀ ^ (-2 * alphaVal) / s₀ ^ 3 := by
    rw [Real.rpow_sub hs₀, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [r1, r2, r3]
  simp only [ascPoch, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  field_simp [hs₀.ne']; ring

lemma box_coord_identities {ax ay : ℤ} {dwx dwy : Nat} (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    {s t : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    let dwM := max dwx dwy
    let sX : Nat := 1 <<< (dwM - dwx); let sY : Nat := 1 <<< (dwM - dwy)
    let den : Nat := 64 * (1 <<< dwM)
    let x0 : Nat := ax.toNat * sX; let x1 : Nat := (ax.toNat + 1) * sX
    let y0 : Nat := ay.toNat * sY; let y1 : Nat := (ay.toNat + 1) * sY
    let x : ℝ := (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal
    let y : ℝ := (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal
    x = ((x0 + x1 : Nat) : ℝ) / (2 * (den : ℝ)) + s / ((128 * (1 <<< dwx) : Nat) : ℝ) ∧
    y = ((y0 + y1 : Nat) : ℝ) / (2 * (den : ℝ)) + t / ((128 * (1 <<< dwy) : Nat) : ℝ) ∧
    ((x0 : ℝ) / den ≤ x ∧ x ≤ (x1 : ℝ) / den) ∧
    ((y0 : ℝ) / den ≤ y ∧ y ≤ (y1 : ℝ) / den) := by
  have hh : hVal = 1 / 64 := by norm_num [hVal, hInv]
  have hax_eq : (ax.toNat : ℝ) = (ax : ℝ) := by
    have : (ax.toNat : ℤ) = ax := Int.toNat_of_nonneg hax
    rw [← this]; exact (Int.cast_natCast _).symm
  have hay_eq : (ay.toNat : ℝ) = (ay : ℝ) := by
    have : (ay.toNat : ℤ) = ay := Int.toNat_of_nonneg hay
    rw [← this]; exact (Int.cast_natCast _).symm
  have hpow : ∀ a b : Nat, a ≤ b → ((1 <<< b : Nat) : ℝ) = ((1 <<< a : Nat) : ℝ) * ((1 <<< (b - a) : Nat) : ℝ) := by
    intro a b hab
    simp only [Nat.shiftLeft_eq, one_mul]
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hab]
  have hpX := hpow dwx (max dwx dwy) (le_max_left _ _)
  have hpY := hpow dwy (max dwx dwy) (le_max_right _ _)
  have hpX1 : ((1 <<< (dwx + 1) : Nat) : ℝ) = 2 * ((1 <<< dwx : Nat) : ℝ) := by
    simp only [Nat.shiftLeft_eq, one_mul, pow_succ']; push_cast; ring
  have hpY1 : ((1 <<< (dwy + 1) : Nat) : ℝ) = 2 * ((1 <<< dwy : Nat) : ℝ) := by
    simp only [Nat.shiftLeft_eq, one_mul, pow_succ']; push_cast; ring
  have hposX : (0 : ℝ) < ((1 <<< dwx : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hposY : (0 : ℝ) < ((1 <<< dwy : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hposSX : (0 : ℝ) < ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hposSY : (0 : ℝ) < ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  dsimp only
  have hxEq : (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal =
      ((ax.toNat * (1 <<< (max dwx dwy - dwx)) + (ax.toNat + 1) * (1 <<< (max dwx dwy - dwx)) : Nat) : ℝ) /
        (2 * ((64 * (1 <<< max dwx dwy) : Nat) : ℝ)) +
      s / ((128 * (1 <<< dwx) : Nat) : ℝ) := by
    rw [hh, hpX1]; push_cast; rw [hax_eq, hpX]; field_simp [hposX.ne', hposSX.ne']; ring
  have hyEq : (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal =
      ((ay.toNat * (1 <<< (max dwx dwy - dwy)) + (ay.toNat + 1) * (1 <<< (max dwx dwy - dwy)) : Nat) : ℝ) /
        (2 * ((64 * (1 <<< max dwx dwy) : Nat) : ℝ)) +
      t / ((128 * (1 <<< dwy) : Nat) : ℝ) := by
    rw [hh, hpY1]; push_cast; rw [hay_eq, hpY]; field_simp [hposY.ne', hposSY.ne']; ring
  refine ⟨hxEq, hyEq, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hxEq]; push_cast; rw [hpX]
    have hdiff : ((ax.toNat : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ) +
        ((ax.toNat : ℝ) + 1) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ)) /
        (2 * (64 * (((1 <<< dwx : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ)))) +
        s / (128 * ((1 <<< dwx : Nat) : ℝ)) -
        ((ax.toNat : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ)) /
        (64 * (((1 <<< dwx : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ))) =
        (s + 1) / (128 * ((1 <<< dwx : Nat) : ℝ)) := by field_simp [hposX.ne', hposSX.ne']; ring
    linarith [div_nonneg (by linarith : 0 ≤ s + 1) (by positivity : (0 : ℝ) ≤ 128 * ((1 <<< dwx : Nat) : ℝ))]
  · rw [hxEq]; push_cast; rw [hpX]
    have hdiff : (((ax.toNat : ℝ) + 1) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ)) /
        (64 * (((1 <<< dwx : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ))) -
        (((ax.toNat : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ) +
          ((ax.toNat : ℝ) + 1) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ)) /
        (2 * (64 * (((1 <<< dwx : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwx) : Nat) : ℝ)))) +
        s / (128 * ((1 <<< dwx : Nat) : ℝ))) =
        (1 - s) / (128 * ((1 <<< dwx : Nat) : ℝ)) := by field_simp [hposX.ne', hposSX.ne']; ring
    linarith [div_nonneg (by linarith : 0 ≤ 1 - s) (by positivity : (0 : ℝ) ≤ 128 * ((1 <<< dwx : Nat) : ℝ))]
  · rw [hyEq]; push_cast; rw [hpY]
    have hdiff : ((ay.toNat : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ) +
        ((ay.toNat : ℝ) + 1) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ)) /
        (2 * (64 * (((1 <<< dwy : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ)))) +
        t / (128 * ((1 <<< dwy : Nat) : ℝ)) -
        ((ay.toNat : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ)) /
        (64 * (((1 <<< dwy : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ))) =
        (t + 1) / (128 * ((1 <<< dwy : Nat) : ℝ)) := by field_simp [hposY.ne', hposSY.ne']; ring
    linarith [div_nonneg (by linarith : 0 ≤ t + 1) (by positivity : (0 : ℝ) ≤ 128 * ((1 <<< dwy : Nat) : ℝ))]
  · rw [hyEq]; push_cast; rw [hpY]
    have hdiff : (((ay.toNat : ℝ) + 1) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ)) /
        (64 * (((1 <<< dwy : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ))) -
        (((ay.toNat : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ) +
          ((ay.toNat : ℝ) + 1) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ)) /
        (2 * (64 * (((1 <<< dwy : Nat) : ℝ) * ((1 <<< (max dwx dwy - dwy) : Nat) : ℝ)))) +
        t / (128 * ((1 <<< dwy : Nat) : ℝ))) =
        (1 - t) / (128 * ((1 <<< dwy : Nat) : ℝ)) := by field_simp [hposY.ne', hposSY.ne']; ring
    linarith [div_nonneg (by linarith : 0 ≤ 1 - t) (by positivity : (0 : ℝ) ≤ 128 * ((1 <<< dwy : Nat) : ℝ))]

lemma checkOpInterior_sound {ax ay : ℤ} {dwx dwy : Nat} {splNet : Net4Iv} {C : Fin 4 → Fin 4 → ℝ}
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hC : ∀ k l : Fin 4, ((net4Get splNet k l).1 : ℝ) / opScale ≤ C k l ∧ C k l ≤ ((net4Get splNet k l).2 : ℝ) / opScale)
    (hchk : checkOpInterior ax dwx ay dwy splNet = true)
    {s t : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hx0 : (0 : ℝ) < (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal)
    (hy0 : (0 : ℝ) < (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal)
    (hspl : ∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ) ≤
      aOp (fun a => kSpline a.1 a.2)
        ((((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal)
        ((((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal)) :
    0 ≤ aOp (fun a => kCand a.1 a.2)
      ((((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal)
      ((((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal) := by
  unfold checkOpInterior at hchk
  dsimp only at hchk
  split_ifs at hchk with hbox hidx hdom
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hbox hidx hdom hchk
  rcases hbox with ⟨hxy_pos_n, hxy_lt_R⟩
  rcases hidx with ⟨⟨⟨hs0_lt, hd1_lt⟩, hd2_lt⟩, hd3_lt⟩
  rcases hdom with ⟨hd0, hd1, hd2p, hd2, hd3p, hd3⟩
  set dwM := max dwx dwy
  set sX : Nat := 1 <<< (dwM - dwx)
  set sY : Nat := 1 <<< (dwM - dwy)
  set den : Nat := 64 * (1 <<< dwM)
  set x0 : Nat := ax.toNat * sX; set x1 : Nat := (ax.toNat + 1) * sX
  set y0 : Nat := ay.toNat * sY; set y1 : Nat := (ay.toNat + 1) * sY
  set x : ℝ := (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal
  set y : ℝ := (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal
  have hden_pos : (0 : ℝ) < den := by dsimp [den]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  obtain ⟨hxEq, hyEq, ⟨hxLo, hxHi⟩, ⟨hyLo, hyHi⟩⟩ := box_coord_identities hax hay hs1 hs2 ht1 ht2
  have hxy_lt : x + y < rVal := by
    have h1 : ((20 * (x1 + y1) : Nat) : ℝ) < ((33 * den : Nat) : ℝ) := Nat.cast_lt.mpr hxy_lt_R
    dsimp [rVal]; push_cast at h1
    have : ((x1 : ℝ) + y1) / den < 33 / 20 := by rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
    linarith [show (x1 : ℝ) / den + (y1 : ℝ) / den = ((x1 : ℝ) + y1) / den by ring]
  rw [aOp_kCand_eq hx0 hy0 hxy_lt.ne, aOp_kRad_interior hx0 hy0 hxy_lt]
  obtain ⟨hrs0, hr0, hr1, hr2, hr3⟩ := radRow_sound hs0_lt
  obtain ⟨ht10, h10, h11, h12, h13⟩ := tailRow_sound hd1_lt
  obtain ⟨ht20, h20, h21, h22, h23⟩ := tailRow_sound hd2_lt
  obtain ⟨ht30, h30, h31, h32, h33⟩ := tailRow_sound hd3_lt
  generalize radRow (snapRad (x0 + x1 + y0 + y1) (2 * den)) = rs at *
  generalize tailRow (snapTail (66 * den - 20 * (x0 + x1 + y0 + y1)) (40 * den)) = t1 at *
  generalize tailRow (snapTail (66 * den + 20 * (x0 + x1) - 20 * (y0 + y1)) (40 * den)) = t2 at *
  generalize tailRow (snapTail (66 * den + 20 * (y0 + y1) - 20 * (x0 + x1)) (40 * den)) = t3 at *
  have hrs_den : 0 < rs.den := by
    by_contra h; push Not at h; have h0 : rs.den = 0 := by omega
    change (0 : ℝ) < (rs.num : ℝ) / rs.den at hrs0; simp [h0] at hrs0
  have ht1_den : 0 < t1.den := by
    by_contra h; push Not at h; have h0 : t1.den = 0 := by omega
    change (0 : ℝ) < (t1.num : ℝ) / t1.den at ht10; simp [h0] at ht10
  have ht2_den : 0 < t2.den := by
    by_contra h; push Not at h; have h0 : t2.den = 0 := by omega
    change (0 : ℝ) < (t2.num : ℝ) / t2.den at ht20; simp [h0] at ht20
  have ht3_den : 0 < t3.den := by
    by_contra h; push Not at h; have h0 : t3.den = 0 := by omega
    change (0 : ℝ) < (t3.num : ℝ) / t3.den at ht30; simp [h0] at ht30
  have hden_nat : 0 < den := by dsimp only [den]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hdenZ : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden_nat
  have hdxD : (0 : ℤ) < ((128 * (1 <<< dwx) : Nat) : ℤ) := Int.natCast_pos.mpr (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  have hdyD : (0 : ℤ) < ((128 * (1 <<< dwy) : Nat) : ℤ) := Int.natCast_pos.mpr (by rw [Nat.shiftLeft_eq, one_mul]; positivity)
  have hdel0D : (0 : ℤ) < 2 * (den : ℤ) * (rs.den : ℤ) := mul_pos (mul_pos (by norm_num) hdenZ) (Int.natCast_pos.mpr hrs_den)
  have hdel1D : (0 : ℤ) < 40 * (den : ℤ) * (t1.den : ℤ) := mul_pos (mul_pos (by norm_num) hdenZ) (Int.natCast_pos.mpr ht1_den)
  have hdel2D : (0 : ℤ) < 40 * (den : ℤ) * (t2.den : ℤ) := mul_pos (mul_pos (by norm_num) hdenZ) (Int.natCast_pos.mpr ht2_den)
  have hdel3D : (0 : ℤ) < 40 * (den : ℤ) * (t3.den : ℤ) := mul_pos (mul_pos (by norm_num) hdenZ) (Int.natCast_pos.mpr ht3_den)
  have hn1 := addT3Net_sound hC (iv0 := (rs.v0Lo, rs.v0Hi)) (iv1 := (rs.v1Lo, rs.v1Hi))
    (iv2 := (rs.v2Lo, rs.v2Hi)) (iv3 := (rs.v3Lo, rs.v3Hi)) hr0 hr1 hr2 hr3 hdel0D hdxD hdyD (w := 1)
    (delN := ((x0 + x1 + y0 + y1 : Nat) : ℤ) * (rs.den : ℤ) - 2 * (rs.num : ℤ) * (den : ℤ)) (dxN := 1) (dyN := 1)
  have hn2 := addT3Net_sound hn1 (iv0 := (t1.v0Lo, t1.v0Hi)) (iv1 := (t1.v1Lo, t1.v1Hi))
    (iv2 := (t1.v2Lo, t1.v2Hi)) (iv3 := (t1.v3Lo, t1.v3Hi)) h10 h11 h12 h13 hdel1D hdxD hdyD (w := 4)
    (delN := ((66 * den : Nat) : ℤ) * (t1.den : ℤ) - 20 * ((x0 + x1 + y0 + y1 : Nat) : ℤ) * (t1.den : ℤ) - 40 * (t1.num : ℤ) * (den : ℤ))
    (dxN := -1) (dyN := -1)
  have hn3 := addT3Net_sound hn2 (iv0 := (t2.v0Lo, t2.v0Hi)) (iv1 := (t2.v1Lo, t2.v1Hi))
    (iv2 := (t2.v2Lo, t2.v2Hi)) (iv3 := (t2.v3Lo, t2.v3Hi)) h20 h21 h22 h23 hdel2D hdxD hdyD (w := 2)
    (delN := ((66 * den : Nat) : ℤ) * (t2.den : ℤ) + 20 * (((x0 + x1 : Nat) : ℤ) - ((y0 + y1 : Nat) : ℤ)) * (t2.den : ℤ) - 40 * (t2.num : ℤ) * (den : ℤ))
    (dxN := 1) (dyN := -1)
  have hn4 := addT3Net_sound hn3 (iv0 := (t3.v0Lo, t3.v0Hi)) (iv1 := (t3.v1Lo, t3.v1Hi))
    (iv2 := (t3.v2Lo, t3.v2Hi)) (iv3 := (t3.v3Lo, t3.v3Hi)) h30 h31 h32 h33 hdel3D hdxD hdyD (w := 2)
    (delN := ((66 * den : Nat) : ℤ) * (t3.den : ℤ) + 20 * (((y0 + y1 : Nat) : ℤ) - ((x0 + x1 : Nat) : ℤ)) * (t3.den : ℤ) - 40 * (t3.num : ℤ) * (den : ℤ))
    (dxN := -1) (dyN := 1)
  set n4 := addT3Net
    (addT3Net
      (addT3Net
        (addT3Net splNet (rs.v0Lo, rs.v0Hi) (rs.v1Lo, rs.v1Hi) (rs.v2Lo, rs.v2Hi) (rs.v3Lo, rs.v3Hi)
          1 (((x0 + x1 + y0 + y1 : Nat) : ℤ) * (rs.den : ℤ) - 2 * (rs.num : ℤ) * (den : ℤ))
          (2 * (den : ℤ) * (rs.den : ℤ)) 1 ((128 * (1 <<< dwx) : Nat) : ℤ) 1 ((128 * (1 <<< dwy) : Nat) : ℤ))
        (t1.v0Lo, t1.v0Hi) (t1.v1Lo, t1.v1Hi) (t1.v2Lo, t1.v2Hi) (t1.v3Lo, t1.v3Hi)
        4 (((66 * den : Nat) : ℤ) * (t1.den : ℤ) - 20 * ((x0 + x1 + y0 + y1 : Nat) : ℤ) * (t1.den : ℤ) - 40 * (t1.num : ℤ) * (den : ℤ))
        (40 * (den : ℤ) * (t1.den : ℤ)) (-1) ((128 * (1 <<< dwx) : Nat) : ℤ) (-1) ((128 * (1 <<< dwy) : Nat) : ℤ))
      (t2.v0Lo, t2.v0Hi) (t2.v1Lo, t2.v1Hi) (t2.v2Lo, t2.v2Hi) (t2.v3Lo, t2.v3Hi)
      2 (((66 * den : Nat) : ℤ) * (t2.den : ℤ) + 20 * (((x0 + x1 : Nat) : ℤ) - ((y0 + y1 : Nat) : ℤ)) * (t2.den : ℤ) - 40 * (t2.num : ℤ) * (den : ℤ))
      (40 * (den : ℤ) * (t2.den : ℤ)) 1 ((128 * (1 <<< dwx) : Nat) : ℤ) (-1) ((128 * (1 <<< dwy) : Nat) : ℤ))
    (t3.v0Lo, t3.v0Hi) (t3.v1Lo, t3.v1Hi) (t3.v2Lo, t3.v2Hi) (t3.v3Lo, t3.v3Hi)
    2 (((66 * den : Nat) : ℤ) * (t3.den : ℤ) + 20 * (((y0 + y1 : Nat) : ℤ) - ((x0 + x1 : Nat) : ℤ)) * (t3.den : ℤ) - 40 * (t3.num : ℤ) * (den : ℤ))
    (40 * (den : ℤ) * (t3.den : ℤ)) (-1) ((128 * (1 <<< dwx) : Nat) : ℤ) 1 ((128 * (1 <<< dwy) : Nat) : ℤ)
  have hchk' : 0 ≤ bernCenteredMin9Int n4 := hchk
  have hbern := bernCenteredMin9Int_sound n4 _ hn4 hs1 hs2 ht1 ht2
  have hbern0 : (0 : ℝ) ≤ (bernCenteredMin9Int n4 : ℝ) / (9 * opScale) :=
    div_nonneg (by exact_mod_cast hchk') (by dsimp [opScale]; positivity)
  clear_value n4
  have hpoly_nn : 0 ≤ (∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ)) +
      (((1 : ℤ) : ℝ) * cRadNum / coeffDen) * (cHom * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal) +
        (cHom * (-1) ^ 1 * ascPoch (2 * alphaVal) 1 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 1)) * (x + y - (rs.num : ℝ) / rs.den) +
        (cHom * (-1) ^ 2 * ascPoch (2 * alphaVal) 2 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 2)) / 2 * (x + y - (rs.num : ℝ) / rs.den) ^ 2 +
        (cHom * (-1) ^ 3 * ascPoch (2 * alphaVal) 3 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 3)) / 6 * (x + y - (rs.num : ℝ) / rs.den) ^ 3) +
      (((4 : ℤ) : ℝ) * cRadNum / coeffDen) * (tailDeriv 0 ((t1.num : ℝ) / t1.den) +
        tailDeriv 1 ((t1.num : ℝ) / t1.den) * ((rVal - x - y) - (t1.num : ℝ) / t1.den) +
        tailDeriv 2 ((t1.num : ℝ) / t1.den) / 2 * ((rVal - x - y) - (t1.num : ℝ) / t1.den) ^ 2 +
        tailDeriv 3 ((t1.num : ℝ) / t1.den) / 6 * ((rVal - x - y) - (t1.num : ℝ) / t1.den) ^ 3) +
      (((2 : ℤ) : ℝ) * cRadNum / coeffDen) * (tailDeriv 0 ((t2.num : ℝ) / t2.den) +
        tailDeriv 1 ((t2.num : ℝ) / t2.den) * ((rVal + x - y) - (t2.num : ℝ) / t2.den) +
        tailDeriv 2 ((t2.num : ℝ) / t2.den) / 2 * ((rVal + x - y) - (t2.num : ℝ) / t2.den) ^ 2 +
        tailDeriv 3 ((t2.num : ℝ) / t2.den) / 6 * ((rVal + x - y) - (t2.num : ℝ) / t2.den) ^ 3) +
      (((2 : ℤ) : ℝ) * cRadNum / coeffDen) * (tailDeriv 0 ((t3.num : ℝ) / t3.den) +
        tailDeriv 1 ((t3.num : ℝ) / t3.den) * ((rVal + y - x) - (t3.num : ℝ) / t3.den) +
        tailDeriv 2 ((t3.num : ℝ) / t3.den) / 2 * ((rVal + y - x) - (t3.num : ℝ) / t3.den) ^ 2 +
        tailDeriv 3 ((t3.num : ℝ) / t3.den) / 6 * ((rVal + y - x) - (t3.num : ℝ) / t3.den) ^ 3) := by
    have hsplit2 : ∀ (A B : Fin 4 → Fin 4 → ℝ),
        (∑ k : Fin 4, ∑ l : Fin 4, (A k l + B k l) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
        (∑ k : Fin 4, ∑ l : Fin 4, A k l * s ^ (k : ℕ) * t ^ (l : ℕ)) +
        (∑ k : Fin 4, ∑ l : Fin 4, B k l * s ^ (k : ℕ) * t ^ (l : ℕ)) := fun A B => by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have htot := le_trans hbern0 hbern
    rw [hsplit2, hsplit2, hsplit2, hsplit2,
      t3PolyCoeff_sum_eq, t3PolyCoeff_sum_eq, t3PolyCoeff_sum_eq, t3PolyCoeff_sum_eq] at htot
    have hxEq' : x = ((x0 + x1 : Nat) : ℝ) / (2 * (den : ℝ)) + s / ((128 * (1 <<< dwx) : Nat) : ℝ) := by
      simpa only [x, x0, x1, den, sX, dwM, Nat.cast_ofNat] using hxEq
    have hyEq' : y = ((y0 + y1 : Nat) : ℝ) / (2 * (den : ℝ)) + t / ((128 * (1 <<< dwy) : Nat) : ℝ) := by
      simpa only [y, y0, y1, den, sY, dwM, Nat.cast_ofNat] using hyEq
    have hdxR : ((128 * (1 <<< dwx) : Nat) : ℝ) ≠ 0 := by exact_mod_cast hdxD.ne'
    have hdyR : ((128 * (1 <<< dwy) : Nat) : ℝ) ≠ 0 := by exact_mod_cast hdyD.ne'
    have e0 : (((((x0 + x1 + y0 + y1 : Nat) : ℤ) * (rs.den : ℤ) - 2 * (rs.num : ℤ) * (den : ℤ) : ℤ) : ℝ) /
          ((2 * (den : ℤ) * (rs.den : ℤ) : ℤ) : ℝ)) + ((1 : ℤ) : ℝ) / (((128 * (1 <<< dwx) : Nat) : ℤ) : ℝ) * s +
          ((1 : ℤ) : ℝ) / (((128 * (1 <<< dwy) : Nat) : ℤ) : ℝ) * t = x + y - (rs.num : ℝ) / rs.den := by
      rw [hxEq', hyEq']; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
      have h1 : (rs.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrs_den.ne'
      simp only [Nat.cast_add]
      field_simp [hden_pos.ne', h1, hdxR, hdyR]; ring
    have e1 : (((((66 * den : Nat) : ℤ) * (t1.den : ℤ) - 20 * ((x0 + x1 + y0 + y1 : Nat) : ℤ) * (t1.den : ℤ) - 40 * (t1.num : ℤ) * (den : ℤ) : ℤ) : ℝ) /
          ((40 * (den : ℤ) * (t1.den : ℤ) : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ) / (((128 * (1 <<< dwx) : Nat) : ℤ) : ℝ) * s +
          ((-1 : ℤ) : ℝ) / (((128 * (1 <<< dwy) : Nat) : ℤ) : ℝ) * t = rVal - x - y - (t1.num : ℝ) / t1.den := by
      rw [hxEq', hyEq']; dsimp only [rVal]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
      have h1 : (t1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht1_den.ne'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hden_pos.ne', h1, hdxR, hdyR]; ring
    have e2 : (((((66 * den : Nat) : ℤ) * (t2.den : ℤ) + 20 * (((x0 + x1 : Nat) : ℤ) - ((y0 + y1 : Nat) : ℤ)) * (t2.den : ℤ) - 40 * (t2.num : ℤ) * (den : ℤ) : ℤ) : ℝ) /
          ((40 * (den : ℤ) * (t2.den : ℤ) : ℤ) : ℝ)) + ((1 : ℤ) : ℝ) / (((128 * (1 <<< dwx) : Nat) : ℤ) : ℝ) * s +
          ((-1 : ℤ) : ℝ) / (((128 * (1 <<< dwy) : Nat) : ℤ) : ℝ) * t = rVal + x - y - (t2.num : ℝ) / t2.den := by
      rw [hxEq', hyEq']; dsimp only [rVal]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
      have h1 : (t2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht2_den.ne'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hden_pos.ne', h1, hdxR, hdyR]; ring
    have e3 : (((((66 * den : Nat) : ℤ) * (t3.den : ℤ) + 20 * (((y0 + y1 : Nat) : ℤ) - ((x0 + x1 : Nat) : ℤ)) * (t3.den : ℤ) - 40 * (t3.num : ℤ) * (den : ℤ) : ℤ) : ℝ) /
          ((40 * (den : ℤ) * (t3.den : ℤ) : ℤ) : ℝ)) + ((-1 : ℤ) : ℝ) / (((128 * (1 <<< dwx) : Nat) : ℤ) : ℝ) * s +
          ((1 : ℤ) : ℝ) / (((128 * (1 <<< dwy) : Nat) : ℤ) : ℝ) * t = rVal + y - x - (t3.num : ℝ) / t3.den := by
      rw [hxEq', hyEq']; dsimp only [rVal]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
      have h1 : (t3.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht3_den.ne'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hden_pos.ne', h1, hdxR, hdyR]; ring
    rw [e0, e1, e2, e3] at htot; exact htot
  have hxLo' : (x0 : ℝ) / den ≤ x := hxLo
  have hxHi' : x ≤ (x1 : ℝ) / den := hxHi
  have hyLo' : (y0 : ℝ) / den ≤ y := hyLo
  have hyHi' : y ≤ (y1 : ℝ) / den := hyHi
  have hx01 : x0 ≤ x1 := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hy01 : y0 ≤ y1 := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hs_lt2 : x + y < 2 * ((rs.num : ℝ) / rs.den) := by
    have h1 : (((x1 + y1) * rs.den : Nat) : ℝ) < ((2 * rs.num * den : Nat) : ℝ) := Nat.cast_lt.mpr hd0
    push_cast at h1
    have hlt : ((x1 : ℝ) + y1) / den < 2 * ((rs.num : ℝ) / rs.den) := by
      rw [show 2 * ((rs.num : ℝ) / rs.den) = (2 * rs.num) / rs.den by ring,
        div_lt_div_iff₀ hden_pos (Nat.cast_pos.mpr hrs_den)]; linarith only [h1]
    linarith only [hxHi', hyHi', hlt, show (x1 : ℝ) / den + (y1 : ℝ) / den = ((x1 : ℝ) + y1) / den by ring]
  have hd1_lt2 : rVal - x - y < 2 * ((t1.num : ℝ) / t1.den) := by
    have hle1 : 20 * (x0 + y0) ≤ 33 * den := by omega
    have h1 : (((33 * den - 20 * (x0 + y0)) * t1.den : Nat) : ℝ) < ((40 * t1.num * den : Nat) : ℝ) := Nat.cast_lt.mpr hd1
    rw [Nat.cast_mul, Nat.cast_sub hle1] at h1; push_cast at h1
    have hlt : (33 : ℝ) / 20 - (x0 : ℝ) / den - (y0 : ℝ) / den < 2 * ((t1.num : ℝ) / t1.den) := by
      have h1t : (0 : ℝ) < t1.den := Nat.cast_pos.mpr ht1_den
      rw [show (33 : ℝ) / 20 - (x0 : ℝ) / den - (y0 : ℝ) / den = (33 * den - 20 * ((x0 : ℝ) + y0)) / (20 * den) by
        field_simp [hden_pos.ne']; ring,
        show 2 * ((t1.num : ℝ) / t1.den) = (2 * t1.num) / t1.den by ring,
        div_lt_div_iff₀ (by positivity) h1t]; linarith only [h1]
    dsimp only [rVal]; linarith only [hxLo', hyLo', hlt]
  have hd2_lt2 : rVal + x - y < 2 * ((t2.num : ℝ) / t2.den) := by
    have hle2 : 20 * y0 ≤ 33 * den + 20 * x1 := by omega
    have h1 : (((33 * den + 20 * x1 - 20 * y0) * t2.den : Nat) : ℝ) < ((40 * t2.num * den : Nat) : ℝ) := Nat.cast_lt.mpr hd2
    rw [Nat.cast_mul, Nat.cast_sub hle2] at h1; push_cast at h1
    have hlt : (33 : ℝ) / 20 + (x1 : ℝ) / den - (y0 : ℝ) / den < 2 * ((t2.num : ℝ) / t2.den) := by
      have h2t : (0 : ℝ) < t2.den := Nat.cast_pos.mpr ht2_den
      rw [show (33 : ℝ) / 20 + (x1 : ℝ) / den - (y0 : ℝ) / den = (33 * den + 20 * x1 - 20 * y0) / (20 * den) by
        field_simp [hden_pos.ne'],
        show 2 * ((t2.num : ℝ) / t2.den) = (2 * t2.num) / t2.den by ring,
        div_lt_div_iff₀ (by positivity) h2t]; linarith only [h1]
    dsimp only [rVal]; linarith only [hxHi', hyLo', hlt]
  have hd3_lt2 : rVal + y - x < 2 * ((t3.num : ℝ) / t3.den) := by
    have hle3 : 20 * x0 ≤ 33 * den + 20 * y1 := by omega
    have h1 : (((33 * den + 20 * y1 - 20 * x0) * t3.den : Nat) : ℝ) < ((40 * t3.num * den : Nat) : ℝ) := Nat.cast_lt.mpr hd3
    rw [Nat.cast_mul, Nat.cast_sub hle3] at h1; push_cast at h1
    have hlt : (33 : ℝ) / 20 + (y1 : ℝ) / den - (x0 : ℝ) / den < 2 * ((t3.num : ℝ) / t3.den) := by
      have h3t : (0 : ℝ) < t3.den := Nat.cast_pos.mpr ht3_den
      rw [show (33 : ℝ) / 20 + (y1 : ℝ) / den - (x0 : ℝ) / den = (33 * den + 20 * y1 - 20 * x0) / (20 * den) by
        field_simp [hden_pos.ne'],
        show 2 * ((t3.num : ℝ) / t3.den) = (2 * t3.num) / t3.den by ring,
        div_lt_div_iff₀ (by positivity) h3t]; linarith only [h1]
    dsimp only [rVal]; linarith only [hxLo', hyHi', hlt]
  have hpos0 : 0 < x + y := add_pos hx0 hy0
  have hpos1 : 0 < rVal - x - y := by linarith only [hxy_lt]
  have hpos2 : 0 < rVal + x - y := by
    have h1 : ((20 * y1 : Nat) : ℝ) < ((33 * den + 20 * x0 : Nat) : ℝ) := Nat.cast_lt.mpr hd2p
    push_cast at h1
    have hlt : (y1 : ℝ) / den < (33 : ℝ) / 20 + (x0 : ℝ) / den := by
      rw [show (33 : ℝ) / 20 + (x0 : ℝ) / den = (33 * den + 20 * x0) / (20 * den) by field_simp [hden_pos.ne'],
        div_lt_div_iff₀ hden_pos (by positivity)]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_right h1 hden_pos
    dsimp only [rVal]; linarith only [hxLo', hyHi', hlt]
  have hpos3 : 0 < rVal + y - x := by
    have h1 : ((20 * x1 : Nat) : ℝ) < ((33 * den + 20 * y0 : Nat) : ℝ) := Nat.cast_lt.mpr hd3p
    push_cast at h1
    have hlt : (x1 : ℝ) / den < (33 : ℝ) / 20 + (y0 : ℝ) / den := by
      rw [show (33 : ℝ) / 20 + (y0 : ℝ) / den = (33 * den + 20 * y0) / (20 * den) by field_simp [hden_pos.ne'],
        div_lt_div_iff₀ hden_pos (by positivity)]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_right h1 hden_pos
    dsimp only [rVal]; linarith only [hxHi', hyLo', hlt]
  have ht0 := rpow_neg2a_taylor3_lower hrs0 hpos0 hs_lt2
  have ht1 := tailIntegral_taylor3_lower ht10 hpos1 hd1_lt2
  have ht2 := tailIntegral_taylor3_lower ht20 hpos2 hd2_lt2
  have ht3 := tailIntegral_taylor3_lower ht30 hpos3 hd3_lt2
  have hc_pos : (0 : ℝ) ≤ (cRadNum : ℝ) / coeffDen := by dsimp [cRadNum, coeffDen]; positivity
  have hmul0 := mul_le_mul_of_nonneg_left ht0 hc_pos
  have hmul1 := mul_le_mul_of_nonneg_left ht1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc_pos)
  have hmul2 := mul_le_mul_of_nonneg_left ht2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc_pos)
  have hmul3 := mul_le_mul_of_nonneg_left ht3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc_pos)
  have hsum : (∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ)) +
      ((cRadNum : ℝ) / coeffDen) * (cHom * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal) +
        (cHom * (-1) ^ 1 * ascPoch (2 * alphaVal) 1 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 1)) * (x + y - (rs.num : ℝ) / rs.den) +
        (cHom * (-1) ^ 2 * ascPoch (2 * alphaVal) 2 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 2)) / 2 * (x + y - (rs.num : ℝ) / rs.den) ^ 2 +
        (cHom * (-1) ^ 3 * ascPoch (2 * alphaVal) 3 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 3)) / 6 * (x + y - (rs.num : ℝ) / rs.den) ^ 3) +
      (4 * ((cRadNum : ℝ) / coeffDen)) * (tailDeriv 0 ((t1.num : ℝ) / t1.den) +
        tailDeriv 1 ((t1.num : ℝ) / t1.den) * ((rVal - x - y) - (t1.num : ℝ) / t1.den) +
        tailDeriv 2 ((t1.num : ℝ) / t1.den) / 2 * ((rVal - x - y) - (t1.num : ℝ) / t1.den) ^ 2 +
        tailDeriv 3 ((t1.num : ℝ) / t1.den) / 6 * ((rVal - x - y) - (t1.num : ℝ) / t1.den) ^ 3) +
      (2 * ((cRadNum : ℝ) / coeffDen)) * (tailDeriv 0 ((t2.num : ℝ) / t2.den) +
        tailDeriv 1 ((t2.num : ℝ) / t2.den) * ((rVal + x - y) - (t2.num : ℝ) / t2.den) +
        tailDeriv 2 ((t2.num : ℝ) / t2.den) / 2 * ((rVal + x - y) - (t2.num : ℝ) / t2.den) ^ 2 +
        tailDeriv 3 ((t2.num : ℝ) / t2.den) / 6 * ((rVal + x - y) - (t2.num : ℝ) / t2.den) ^ 3) +
      (2 * ((cRadNum : ℝ) / coeffDen)) * (tailDeriv 0 ((t3.num : ℝ) / t3.den) +
        tailDeriv 1 ((t3.num : ℝ) / t3.den) * ((rVal + y - x) - (t3.num : ℝ) / t3.den) +
        tailDeriv 2 ((t3.num : ℝ) / t3.den) / 2 * ((rVal + y - x) - (t3.num : ℝ) / t3.den) ^ 2 +
        tailDeriv 3 ((t3.num : ℝ) / t3.den) / 6 * ((rVal + y - x) - (t3.num : ℝ) / t3.den) ^ 3) ≤
      aOp (fun a => kSpline a.1 a.2) x y +
        ((cRadNum : ℝ) / coeffDen) * (cHom * (x + y) ^ (-2 * alphaVal)) +
        (4 * ((cRadNum : ℝ) / coeffDen)) * tailIntegral (rVal - x - y) +
        (2 * ((cRadNum : ℝ) / coeffDen)) * tailIntegral (rVal + x - y) +
        (2 * ((cRadNum : ℝ) / coeffDen)) * tailIntegral (rVal + y - x) :=
    add_le_add (add_le_add (add_le_add (add_le_add hspl hmul0) hmul1) hmul2) hmul3
  have hpoly' : 0 ≤ (∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ)) +
      ((cRadNum : ℝ) / coeffDen) * (cHom * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal) +
        (cHom * (-1) ^ 1 * ascPoch (2 * alphaVal) 1 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 1)) * (x + y - (rs.num : ℝ) / rs.den) +
        (cHom * (-1) ^ 2 * ascPoch (2 * alphaVal) 2 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 2)) / 2 * (x + y - (rs.num : ℝ) / rs.den) ^ 2 +
        (cHom * (-1) ^ 3 * ascPoch (2 * alphaVal) 3 * ((rs.num : ℝ) / rs.den) ^ (-2 * alphaVal - 3)) / 6 * (x + y - (rs.num : ℝ) / rs.den) ^ 3) +
      (4 * ((cRadNum : ℝ) / coeffDen)) * (tailDeriv 0 ((t1.num : ℝ) / t1.den) +
        tailDeriv 1 ((t1.num : ℝ) / t1.den) * ((rVal - x - y) - (t1.num : ℝ) / t1.den) +
        tailDeriv 2 ((t1.num : ℝ) / t1.den) / 2 * ((rVal - x - y) - (t1.num : ℝ) / t1.den) ^ 2 +
        tailDeriv 3 ((t1.num : ℝ) / t1.den) / 6 * ((rVal - x - y) - (t1.num : ℝ) / t1.den) ^ 3) +
      (2 * ((cRadNum : ℝ) / coeffDen)) * (tailDeriv 0 ((t2.num : ℝ) / t2.den) +
        tailDeriv 1 ((t2.num : ℝ) / t2.den) * ((rVal + x - y) - (t2.num : ℝ) / t2.den) +
        tailDeriv 2 ((t2.num : ℝ) / t2.den) / 2 * ((rVal + x - y) - (t2.num : ℝ) / t2.den) ^ 2 +
        tailDeriv 3 ((t2.num : ℝ) / t2.den) / 6 * ((rVal + x - y) - (t2.num : ℝ) / t2.den) ^ 3) +
      (2 * ((cRadNum : ℝ) / coeffDen)) * (tailDeriv 0 ((t3.num : ℝ) / t3.den) +
        tailDeriv 1 ((t3.num : ℝ) / t3.den) * ((rVal + y - x) - (t3.num : ℝ) / t3.den) +
        tailDeriv 2 ((t3.num : ℝ) / t3.den) / 2 * ((rVal + y - x) - (t3.num : ℝ) / t3.den) ^ 2 +
        tailDeriv 3 ((t3.num : ℝ) / t3.den) / 6 * ((rVal + y - x) - (t3.num : ℝ) / t3.den) ^ 3) := by
    simpa only [Int.cast_one, Int.cast_ofNat, one_mul, mul_div_assoc] using hpoly_nn
  have hrhs : aOp (fun a => kSpline a.1 a.2) x y +
      ((cRadNum : ℝ) / coeffDen) * (cHom * (x + y) ^ (-2 * alphaVal)) +
      (4 * ((cRadNum : ℝ) / coeffDen)) * tailIntegral (rVal - x - y) +
      (2 * ((cRadNum : ℝ) / coeffDen)) * tailIntegral (rVal + x - y) +
      (2 * ((cRadNum : ℝ) / coeffDen)) * tailIntegral (rVal + y - x) =
      aOp (fun a => kSpline a.1 a.2) x y +
        ((cRadNum : ℝ) / coeffDen) *
          (cHom * (x + y) ^ (-2 * alphaVal) + 4 * tailIntegral (rVal - x - y) +
            2 * tailIntegral (rVal + x - y) + 2 * tailIntegral (rVal + y - x)) := by ring
  rw [← hrhs]
  simpa only [Nat.cast_zero] using le_trans hpoly' hsum

end C47aHardyLittlewoodUB

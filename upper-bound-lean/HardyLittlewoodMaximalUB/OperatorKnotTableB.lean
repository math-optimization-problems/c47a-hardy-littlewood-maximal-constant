module

public import HardyLittlewoodMaximalUB.OperatorKnotTableA
public import HardyLittlewoodMaximalUB.OperatorKnotBase
public import HardyLittlewoodMaximalUB.RadialQuad


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma op_nat_div_le_real (a b : Nat) (hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma op_real_le_nat_ceil_div (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hq := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hq; omega
  exact_mod_cast h

lemma twoPow40_real_bounds {r : Nat} (hr : r < 40) :
    (twoPow40Lo r : ℝ) / s33Scale ≤ (2 : ℝ) ^ ((r : ℝ) / 40) ∧
      (2 : ℝ) ^ ((r : ℝ) / 40) ≤ (twoPow40Hi r : ℝ) / s33Scale := by
  obtain ⟨hlo, hhi⟩ := twoPow40_pow40_bounds hr
  have hs0 : (0 : ℝ) < s33Scale := by dsimp [s33Scale]; positivity
  have hsh : ((1 <<< r : Nat) : ℝ) = (2 : ℝ) ^ r := by
    rw [Nat.shiftLeft_eq, one_mul]; norm_cast
  have h1 : ((twoPow40Lo r : ℝ) / s33Scale) ^ (40 : ℕ) ≤ (2 : ℝ) ^ r := by
    rw [div_pow, div_le_iff₀ (pow_pos hs0 40), mul_comm]
    rw [← hsh]; exact_mod_cast hlo
  have h2 : (2 : ℝ) ^ r ≤ ((twoPow40Hi r : ℝ) / s33Scale) ^ (40 : ℕ) := by
    rw [div_pow, le_div_iff₀ (pow_pos hs0 40), mul_comm]
    rw [← hsh]; exact_mod_cast hhi
  have hr1 := Real.rpow_le_rpow (pow_nonneg (by positivity) 40) h1 (by norm_num : (0 : ℝ) ≤ 1 / 40)
  have hr2 := Real.rpow_le_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r) h2 (by norm_num : (0 : ℝ) ≤ 1 / 40)
  rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity),
    show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (r : ℝ) * (1 / 40) = (r : ℝ) / 40 by ring] at hr1
  rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity),
    show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (r : ℝ) * (1 / 40) = (r : ℝ) / 40 by ring] at hr2
  exact ⟨hr1, hr2⟩

lemma r33Lo_real_bounds {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 1024) :
    (r33Lo m : ℝ) / s33Scale ≤ (m : ℝ) ^ ((33 : ℝ) / 40) ∧
      (m : ℝ) ^ ((33 : ℝ) / 40) ≤ ((r33Lo m + 1 : Nat) : ℝ) / s33Scale := by
  obtain ⟨hlo, hhi⟩ := r33Lo_pow40_bounds hm1 hm2
  have hs0 : (0 : ℝ) < s33Scale := by dsimp [s33Scale]; positivity
  have h1 : ((r33Lo m : ℝ) / s33Scale) ^ (40 : ℕ) ≤ (m : ℝ) ^ (33 : ℕ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hs0 40), mul_comm]; exact_mod_cast hlo
  have h2 : (m : ℝ) ^ (33 : ℕ) ≤ (((r33Lo m + 1 : Nat) : ℝ) / s33Scale) ^ (40 : ℕ) := by
    rw [div_pow, le_div_iff₀ (pow_pos hs0 40), mul_comm]; exact_mod_cast hhi
  have hr1 := Real.rpow_le_rpow (pow_nonneg (by positivity) 40) h1 (by norm_num : (0 : ℝ) ≤ 1 / 40)
  have hr2 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) 33) h2 (by norm_num : (0 : ℝ) ≤ 1 / 40)
  rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity),
    show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (m : ℝ) 33, ← Real.rpow_mul (Nat.cast_nonneg m),
    show ((33 : ℕ) : ℝ) * (1 / 40) = (33 : ℝ) / 40 by norm_num] at hr1
  rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity),
    show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (m : ℝ) 33, ← Real.rpow_mul (Nat.cast_nonneg m),
    show ((33 : ℕ) : ℝ) * (1 / 40) = (33 : ℝ) / 40 by norm_num] at hr2
  exact ⟨hr1, hr2⟩

lemma facSpl_real_bounds :
    (facSplLo : ℝ) / facSplScale ≤
        2 * hVal ^ (-alphaVal) / (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) ∧
      2 * hVal ^ (-alphaVal) / (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) ≤
        (facSplHi : ℝ) / facSplScale := by
  have h2_1_20 : (two1_20Lo : ℝ) / 10000000000000 ≤ (2 : ℝ) ^ ((1 : ℝ) / 20) ∧
      (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (two1_20Hi : ℝ) / 10000000000000 := by
    obtain ⟨h1, h2⟩ := two1_20_valid
    have hp1 : ((two1_20Lo : ℝ) / 10000000000000) ^ (20 : ℕ) ≤ (2 : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast h1
    have hp2 : (2 : ℝ) ≤ ((two1_20Hi : ℝ) / 10000000000000) ^ (20 : ℕ) := by
      rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h2
    have hr1 := Real.rpow_le_rpow (pow_nonneg (by positivity) 20) hp1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have hr2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hp2 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity),
      show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one] at hr1 hr2
    exact ⟨hr1, hr2⟩
  have hval_eq : 2 * hVal ^ (-alphaVal) / (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) =
      (655360000 : ℝ) / 792561 * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
    have hh : hVal ^ (-alphaVal) = (128 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
      have h64 : hVal = (2 : ℝ) ^ (-6 : ℝ) := by
        rw [hVal, hInv, show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      rw [h64, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (-6 : ℝ) * -alphaVal = ((7 : ℕ) : ℝ) + (1 : ℝ) / 20 by norm_num [alphaVal],
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; norm_num
    rw [hh, alphaVal]; ring
  rw [hval_eq]
  obtain ⟨hf1, hf2⟩ := facSpl_valid
  have hf1r : (facSplLo : ℝ) / facSplScale ≤ (655360000 : ℝ) / 792561 * ((two1_20Lo : ℝ) / 10000000000000) := by
    rw [div_le_iff₀ (by dsimp [facSplScale]; positivity)]
    have hq : (facSplLo : ℝ) * (792561 * 10000000000000) ≤
        655360000 * (two1_20Lo : ℝ) * facSplScale := by exact_mod_cast hf1
    linarith [show (655360000 : ℝ) / 792561 * ((two1_20Lo : ℝ) / 10000000000000) * facSplScale =
      (655360000 * (two1_20Lo : ℝ) * facSplScale) / (792561 * 10000000000000) by ring,
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 792561 * 10000000000000)).mpr hq]
  have hf2r : (655360000 : ℝ) / 792561 * ((two1_20Hi : ℝ) / 10000000000000) ≤ (facSplHi : ℝ) / facSplScale := by
    rw [le_div_iff₀ (by dsimp [facSplScale]; positivity)]
    have hq : 655360000 * (two1_20Hi : ℝ) * facSplScale ≤
        (facSplHi : ℝ) * (792561 * 10000000000000) := by exact_mod_cast hf2
    linarith [show (655360000 : ℝ) / 792561 * ((two1_20Hi : ℝ) / 10000000000000) * facSplScale =
      (655360000 * (two1_20Hi : ℝ) * facSplScale) / (792561 * 10000000000000) by ring,
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 792561 * 10000000000000)).mpr hq]
  exact ⟨le_trans hf1r (mul_le_mul_of_nonneg_left h2_1_20.1 (by norm_num)),
    le_trans (mul_le_mul_of_nonneg_left h2_1_20.2 (by norm_num)) hf2r⟩

lemma binom33_real_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 512) :
    1 + 33 / 40 * δ - 231 / 3200 * δ ^ 2 + 3619 / 128000 * δ ^ 3 - 1 / 50 * δ ^ 4 ≤
        (1 + δ) ^ ((33 : ℝ) / 40) ∧
      (1 + δ) ^ ((33 : ℝ) / 40) ≤
        1 + 33 / 40 * δ - 231 / 3200 * δ ^ 2 + 3619 / 128000 * δ ^ 3 := by
  let p : ℝ := (33 : ℝ) / 40
  let g0 : ℝ → ℝ := fun x => -(1 + x) ^ p
  let g1 : ℝ → ℝ := fun x => -p * (1 + x) ^ (p - 1)
  let g2 : ℝ → ℝ := fun x => -(p * (p - 1)) * (1 + x) ^ (p - 2)
  let g3 : ℝ → ℝ := fun x => -(p * (p - 1) * (p - 2)) * (1 + x) ^ (p - 3)
  let g4 : ℝ → ℝ := fun x => -(p * (p - 1) * (p - 2) * (p - 3)) * (1 + x) ^ (p - 4)
  have hpos : ∀ x ∈ Set.Icc (0 - δ) (0 + δ), 0 < 1 + x := fun x hx => by linarith [hx.1, hδ1]
  have hd01 : ∀ x ∈ Set.Icc (0 - δ) (0 + δ), HasDerivAt g0 (g1 x) x := fun x hx =>
    (((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl (hpos x hx).ne')).neg.congr_deriv
      (by dsimp [g1]; ring)
  have hd12 : ∀ x ∈ Set.Icc (0 - δ) (0 + δ), HasDerivAt g1 (g2 x) x := fun x hx =>
    ((((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := p - 1) (Or.inl (hpos x hx).ne')).const_mul (-p)).congr_deriv
      (by dsimp [g2]; rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have hd23 : ∀ x ∈ Set.Icc (0 - δ) (0 + δ), HasDerivAt g2 (g3 x) x := fun x hx =>
    ((((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := p - 2) (Or.inl (hpos x hx).ne')).const_mul
      (-(p * (p - 1)))).congr_deriv (by dsimp [g3]; rw [show p - 2 - 1 = p - 3 by ring]; ring)
  have hd34 : ∀ x ∈ Set.Icc (0 - δ) (0 + δ), HasDerivAt g3 (g4 x) x := fun x hx =>
    ((((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const (p := p - 3) (Or.inl (hpos x hx).ne')).const_mul
      (-(p * (p - 1) * (p - 2)))).congr_deriv (by dsimp [g4]; rw [show p - 3 - 1 = p - 4 by ring]; ring)
  have hg4b : ∀ x ∈ Set.Icc (0 - δ) (0 + δ), 0 ≤ g4 x ∧ g4 x ≤ 24 / 50 := fun x hx => by
    have hcoeff : 0 ≤ -(p * (p - 1) * (p - 2) * (p - 3)) := by norm_num [p]
    have h1x : (511 : ℝ) / 512 ≤ 1 + x := by linarith [hx.1, hδ1]
    have hlow : 0 ≤ g4 x := mul_nonneg hcoeff (Real.rpow_nonneg (hpos x hx).le _)
    have hrp : (1 + x) ^ (p - 4) ≤ ((511 : ℝ) / 512) ^ (-4 : ℝ) := by
      calc (1 + x) ^ (p - 4)
          ≤ ((511 : ℝ) / 512) ^ (p - 4) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1x (by norm_num [p])
        _ ≤ ((511 : ℝ) / 512) ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [p])
    have hr4 : ((511 : ℝ) / 512) ^ (-4 : ℝ) = (512 / 511 : ℝ) ^ (4 : ℕ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]; norm_num
    have hhi : g4 x ≤ 24 / 50 := by
      dsimp only [g4]
      have h1 := mul_le_mul_of_nonneg_left hrp hcoeff
      rw [hr4] at h1
      norm_num [p] at h1 ⊢; linarith
    exact ⟨hlow, hhi⟩
  have htb := taylor4_bounds hδ0 hd01 hd12 hd23 hd34 hg4b δ ⟨by linarith, by linarith⟩
  have hev : g0 0 = -1 ∧ g1 0 = -(33 / 40) ∧ g2 0 = 231 / 1600 ∧ g3 0 = -(10857 / 64000) := by
    dsimp [g0, g1, g2, g3, p]; norm_num
  rcases htb with ⟨hlo, hhi⟩
  rw [hev.1, hev.2.1, hev.2.2.1, hev.2.2.2] at hlo hhi
  dsimp [g0, p] at hlo hhi
  constructor <;> linarith

lemma binom33Iv_sound {rem denom : Nat} (hd : 0 < denom) (hle : 512 * rem ≤ denom) :
    ((binom33Iv rem denom).1 : ℝ) / sBinScale ≤ (1 + (rem : ℝ) / denom) ^ ((33 : ℝ) / 40) ∧
      (1 + (rem : ℝ) / denom) ^ ((33 : ℝ) / 40) ≤ ((binom33Iv rem denom).2 : ℝ) / sBinScale := by
  by_cases hr0 : rem = 0
  · subst hr0; simp [binom33Iv, sBinScale]
  · have hδ0 : (0 : ℝ) ≤ (rem : ℝ) / denom := by positivity
    have hδ1 : (rem : ℝ) / denom ≤ 1 / 512 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num)]
      have : (rem : ℝ) * 512 ≤ denom := by exact_mod_cast (by omega : rem * 512 ≤ denom)
      linarith
    obtain ⟨hbLo, hbHi⟩ := binom33_real_bounds hδ0 hδ1
    unfold binom33Iv
    simp only [beq_iff_eq, hr0, ↓reduceIte]
    set t1Lo := (33 * sBinScale * rem) / (40 * denom)
    set t1Hi := (33 * sBinScale * rem + 40 * denom - 1) / (40 * denom)
    set r2 := rem * rem
    set d2 := denom * denom
    set t2Lo := (231 * sBinScale * r2) / (3200 * d2)
    set t2Hi := (231 * sBinScale * r2 + 3200 * d2 - 1) / (3200 * d2)
    set r3 := r2 * rem
    set d3 := d2 * denom
    set t3Lo := (3619 * sBinScale * r3) / (128000 * d3)
    set t3Hi := (3619 * sBinScale * r3 + 128000 * d3 - 1) / (128000 * d3)
    set r4 := r2 * r2
    set d4 := d2 * d2
    set t4Hi := (sBinScale * r4 + 50 * d4 - 1) / (50 * d4)
    have hd2 : 0 < d2 := Nat.mul_pos hd hd
    have hd3 : 0 < d3 := Nat.mul_pos hd2 hd
    have hd4 : 0 < d4 := Nat.mul_pos hd2 hd2
    have ht1l : (t1Lo : ℝ) ≤ sBinScale * (33 / 40 * ((rem : ℝ) / denom)) := by
      have := op_nat_div_le_real (33 * sBinScale * rem) (40 * denom) (by omega)
      push_cast at this; linarith [show (33 * (sBinScale : ℝ) * rem) / (40 * denom) =
        sBinScale * (33 / 40 * ((rem : ℝ) / denom)) by ring]
    have ht1h : sBinScale * (33 / 40 * ((rem : ℝ) / denom)) ≤ (t1Hi : ℝ) := by
      have := op_real_le_nat_ceil_div (33 * sBinScale * rem) (40 * denom) (by omega)
      push_cast at this; linarith [show (33 * (sBinScale : ℝ) * rem) / (40 * denom) =
        sBinScale * (33 / 40 * ((rem : ℝ) / denom)) by ring]
    have ht2l : (t2Lo : ℝ) ≤ sBinScale * (231 / 3200 * ((rem : ℝ) / denom) ^ 2) := by
      have := op_nat_div_le_real (231 * sBinScale * r2) (3200 * d2) (by omega)
      push_cast [r2, d2] at this; linarith [show (231 * (sBinScale : ℝ) * ((rem : ℝ) * rem)) / (3200 * ((denom : ℝ) * denom)) =
        sBinScale * (231 / 3200 * ((rem : ℝ) / denom) ^ 2) by ring]
    have ht2h : sBinScale * (231 / 3200 * ((rem : ℝ) / denom) ^ 2) ≤ (t2Hi : ℝ) := by
      have := op_real_le_nat_ceil_div (231 * sBinScale * r2) (3200 * d2) (by omega)
      push_cast [r2, d2] at this; linarith [show (231 * (sBinScale : ℝ) * ((rem : ℝ) * rem)) / (3200 * ((denom : ℝ) * denom)) =
        sBinScale * (231 / 3200 * ((rem : ℝ) / denom) ^ 2) by ring]
    have ht3l : (t3Lo : ℝ) ≤ sBinScale * (3619 / 128000 * ((rem : ℝ) / denom) ^ 3) := by
      have := op_nat_div_le_real (3619 * sBinScale * r3) (128000 * d3) (by omega)
      push_cast [r3, d3, r2, d2] at this; linarith [show (3619 * (sBinScale : ℝ) * ((rem : ℝ) * rem * rem)) / (128000 * ((denom : ℝ) * denom * denom)) =
        sBinScale * (3619 / 128000 * ((rem : ℝ) / denom) ^ 3) by ring]
    have ht3h : sBinScale * (3619 / 128000 * ((rem : ℝ) / denom) ^ 3) ≤ (t3Hi : ℝ) := by
      have := op_real_le_nat_ceil_div (3619 * sBinScale * r3) (128000 * d3) (by omega)
      push_cast [r3, d3, r2, d2] at this; linarith [show (3619 * (sBinScale : ℝ) * ((rem : ℝ) * rem * rem)) / (128000 * ((denom : ℝ) * denom * denom)) =
        sBinScale * (3619 / 128000 * ((rem : ℝ) / denom) ^ 3) by ring]
    have ht4h : sBinScale * (1 / 50 * ((rem : ℝ) / denom) ^ 4) ≤ (t4Hi : ℝ) := by
      have := op_real_le_nat_ceil_div (sBinScale * r4) (50 * d4) (by omega)
      push_cast [r4, d4, r2, d2] at this; linarith [show ((sBinScale : ℝ) * (((rem : ℝ) * rem) * ((rem : ℝ) * rem))) / (50 * (((denom : ℝ) * denom) * ((denom : ℝ) * denom))) =
        sBinScale * (1 / 50 * ((rem : ℝ) / denom) ^ 4) by ring]
    have h2le : 512 * 512 * r2 ≤ d2 := by dsimp [r2, d2]; nlinarith
    have h4le : 512 * 512 * 512 * 512 * r4 ≤ d4 := by dsimp [r4, d4]; nlinarith
    have ht2b : t2Hi ≤ 100000000000 := by
      dsimp only [t2Hi]
      refine Nat.div_le_of_le_mul (le_trans (Nat.sub_le _ _) ?_)
      have hsval : sBinScale = 100000000000000 := rfl
      rw [hsval]; nlinarith
    have ht4b : t4Hi ≤ 100000000000 := by
      dsimp only [t4Hi]
      refine Nat.div_le_of_le_mul (le_trans (Nat.sub_le _ _) ?_)
      have hsval : sBinScale = 100000000000000 := rfl
      rw [hsval]; nlinarith
    have hsval : sBinScale = 100000000000000 := rfl
    have hsub1 : t2Hi + t4Hi ≤ sBinScale := by rw [hsval]; omega
    have hsub2 : t2Lo ≤ sBinScale := by
      have h1 : t2Lo ≤ t2Hi := Nat.div_le_div_right (by omega)
      exact le_trans h1 (le_trans (Nat.le_add_right _ _) hsub1)
    have hsb0 : (0 : ℝ) < sBinScale := by dsimp [sBinScale]; positivity
    constructor
    · rw [div_le_iff₀ hsb0]
      have hge1 : t2Hi ≤ sBinScale + t1Lo + t3Lo :=
        le_trans (Nat.le_add_right _ _) (le_trans hsub1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      have hge2 : t4Hi ≤ sBinScale + t1Lo + t3Lo - t2Hi := by
        have htot : t2Hi + t4Hi ≤ sBinScale + t1Lo + t3Lo :=
          le_trans hsub1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        omega
      have hcast : ((sBinScale + t1Lo + t3Lo - t2Hi - t4Hi : Nat) : ℝ) =
          (sBinScale : ℝ) + t1Lo + t3Lo - t2Hi - t4Hi := by
        rw [Nat.cast_sub hge2, Nat.cast_sub hge1]; push_cast; ring
      rw [hcast]
      have hmul := mul_le_mul_of_nonneg_left hbLo hsb0.le
      linarith
    · rw [le_div_iff₀ hsb0]
      have hge3 : t2Lo ≤ sBinScale + t1Hi + t3Hi :=
        le_trans hsub2 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hcast : ((sBinScale + t1Hi + t3Hi - t2Lo : Nat) : ℝ) =
          (sBinScale : ℝ) + t1Hi + t3Hi - t2Lo := by
        rw [Nat.cast_sub hge3]; push_cast; ring
      rw [hcast]
      have hmul := mul_le_mul_of_nonneg_left hbHi hsb0.le
      linarith

end C47aHardyLittlewoodUB

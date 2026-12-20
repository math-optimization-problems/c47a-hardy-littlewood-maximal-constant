module

public import HardyLittlewoodMaximalUB.OperatorKnotBridge
public import HardyLittlewoodMaximalUB.RadialTailQuad
public import HardyLittlewoodMaximalUB.RadialCutoffExt


@[expose] public section

open MeasureTheory Set

namespace C47aHardyLittlewoodUB

def normFrac (n d : Nat) : Nat × Nat :=
  let g := Nat.gcd n d
  if g == 0 then (n, d) else (n / g, d / g)

def extFNegHi (xn xd yn yd zn zd : Nat) : Nat :=
  let q1 := (powNeg47Iv zn zd 1).2
  let vzN := xn * yd * zd + zn * xd * yd - yn * xd * zd
  let vzD := xd * yd * zd
  let q2 := (powNeg47Iv vzN vzD 0).2
  (q1 * q2 + opScale - 1) / opScale

def extFPosMidLo (xn xd yn yd an ad bn bd : Nat) : Nat :=
  let mn := an * bd + bn * ad
  let md := 2 * ad * bd
  let p1 := (powNeg47Iv mn md 1).1
  let umN := (xn * yd + yn * xd) * md - mn * xd * yd
  let umD := xd * yd * md
  let p2 := (powNeg47Iv umN umD 0).1
  (p1 * p2) / opScale

def extPanelLo (xn xd yn yd an ad bn bd : Nat) : Int :=
  let fp := extFPosMidLo xn xd yn yd an ad bn bd
  let fnA := extFNegHi xn xd yn yd an ad
  let fnB := extFNegHi xn xd yn yd bn bd
  let dzN : Int := ((bn * ad - an * bd : Nat) : Int)
  let dzD : Int := ((2 * ad * bd : Nat) : Int)
  Int.ediv (dzN * ((2 * fp : Int) - (fnA : Int) - (fnB : Int))) dzD

def extValidNodes (xn xd yn yd : Nat) (cur : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => decide (20 * cur.1 ≤ 33 * cur.2 ∧ 0 < cur.2)
  | z :: rest =>
      decide (0 < cur.2 ∧ 0 < z.2 ∧
        yn * cur.2 ≤ cur.1 * yd ∧
        cur.1 * z.2 ≤ z.1 * cur.2 ∧
        20 * z.1 ≤ 33 * z.2 ∧
        z.1 * xd * yd < (xn * yd + yn * xd) * z.2) &&
      extValidNodes xn xd yn yd z rest

def extFoldLo (xn xd yn yd : Nat) (acc : Int) (cur : Nat × Nat) : List (Nat × Nat) → Int
  | [] => acc
  | z :: rest =>
      let p := extPanelLo xn xd yn yd cur.1 cur.2 z.1 z.2
      extFoldLo xn xd yn yd (acc + p) z rest

def extNodesGen (xn xd yn yd : Nat) : List (Nat × Nat) :=
  if 33 * yd ≤ 20 * yn then []
  else
    let (mN, mD) := if 20 * xn ≤ 33 * xd then (xn, 5 * xd) else (33, 100)
    let (hN, hD) := (33 * yd + 20 * yn, 40 * yd)
    let (cN, cD) := if mN * hD ≤ hN * mD then (mN, mD) else (hN, hD)
    let (ycN, ycD) := if yn * cD ≥ cN * yd then normFrac yn yd else normFrac cN cD
    if 33 * ycD ≤ 20 * ycN then []
    else
      let mid := normFrac (33 * ycD + 20 * ycN) (40 * ycD)
      let lN := mid.1 * ycD - ycN * mid.2
      let lD := mid.2 * ycD
      let rec leftAux : List Nat → List (Nat × Nat) → List (Nat × Nat)
        | [], acc => acc
        | sh :: shs, acc =>
            let d := 1 <<< (sh + 2)
            let p4 := normFrac (ycN * lD * d + 4 * lN * ycD) (ycD * lD * d)
            let p5 := normFrac (ycN * lD * d + 5 * lN * ycD) (ycD * lD * d)
            let p6 := normFrac (ycN * lD * d + 6 * lN * ycD) (ycD * lD * d)
            let p7 := normFrac (ycN * lD * d + 7 * lN * ycD) (ycD * lD * d)
            leftAux shs (p7 :: p6 :: p5 :: p4 :: acc)
      let leftRev := leftAux [7, 6, 5, 4, 3, 2, 1] [(ycN, ycD)]
      let leftPts := (mid :: leftRev).reverse
      let epsN := 20 * (xn * yd + yn * xd) - 33 * xd * yd
      let epsD := 20 * xd * yd
      let uMidN := (xn * yd + yn * xd) * mid.2 - mid.1 * xd * yd
      let uMidD := xd * yd * mid.2
      let rec rightLoop : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
        | 0, _, _, acc => acc
        | fuel + 1, cNum, cDen, acc =>
            let a1 := normFrac (5 * cNum) (4 * cDen)
            let acc1 := if a1.1 * uMidD < uMidN * a1.2 then a1 :: acc else acc
            let a2 := normFrac (3 * cNum) (2 * cDen)
            let acc2 := if a2.1 * uMidD < uMidN * a2.2 then a2 :: acc1 else acc1
            let a3 := normFrac (7 * cNum) (4 * cDen)
            let acc3 := if a3.1 * uMidD < uMidN * a3.2 then a3 :: acc2 else acc2
            let a4 := normFrac (2 * cNum) cDen
            if a4.1 * uMidD < uMidN * a4.2 then rightLoop fuel a4.1 a4.2 (a4 :: acc3)
            else acc3
      let eps0 := normFrac epsN epsD
      let uList := rightLoop 20 eps0.1 eps0.2 [eps0]
      let rightPts := uList.map fun (un, ud) =>
        normFrac ((xn * yd + yn * xd) * ud - un * xd * yd) (xd * yd * ud)
      leftPts ++ rightPts

def extLineEval (xn xd yn yd : Nat) (zs : List (Nat × Nat)) : Nat :=
  match zs with
  | [] => 0
  | z0 :: rest =>
      let v := extFoldLo xn xd yn yd 0 z0 rest
      if v > 0 then v.toNat else 0

def extTotalCEval (xn xd yn yd : Nat) (zs1 zs2 : List (Nat × Nat)) : Nat :=
  let s1 := extLineEval xn xd yn yd zs1
  let s2 := extLineEval yn yd xn xd zs2
  (cRadNum * 2 * (s1 + s2)) / coeffDen

private lemma extFPosMidLo_sound {xn xd yn yd an ad bn bd : Nat}
    (_hx : 0 < xn) (hxd : 0 < xd) (hy : 0 < yn) (hyd : 0 < yd)
    (had : 0 < ad) (hbd : 0 < bd) (hyn : yn * ad ≤ an * yd)
    (hle : an * bd ≤ bn * ad) (hlt : bn * xd * yd < (xn * yd + yn * xd) * bd) :
    let x : ℝ := (xn : ℝ) / xd
    let y : ℝ := (yn : ℝ) / yd
    let zm : ℝ := ((an : ℝ) / ad + (bn : ℝ) / bd) / 2
    ((extFPosMidLo xn xd yn yd an ad bn bd : Nat) : ℝ) / opScale ≤ extPosIntegrand x y zm := by
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
  have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
  have hadR : (0 : ℝ) < ad := Nat.cast_pos.mpr had
  have hbdR : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have han : 0 < an := by nlinarith
  have hmn : 0 < an * bd + bn * ad := by positivity
  have hmd : 0 < 2 * ad * bd := by positivity
  have hlt_mid : (an * bd + bn * ad) * xd * yd < (xn * yd + yn * xd) * (2 * ad * bd) := by
    have h1 : an * bd * (xd * yd) ≤ bn * ad * (xd * yd) := Nat.mul_le_mul_right _ hle
    have h2 : bn * xd * yd * ad < (xn * yd + yn * xd) * bd * ad := Nat.mul_lt_mul_of_pos_right hlt had
    nlinarith
  have humN : 0 < (xn * yd + yn * xd) * (2 * ad * bd) - (an * bd + bn * ad) * xd * yd := by omega
  have humD : 0 < xd * yd * (2 * ad * bd) := by positivity
  have hzm_eq : ((an * bd + bn * ad : Nat) : ℝ) / ((2 * ad * bd : Nat) : ℝ) =
      ((an : ℝ) / ad + (bn : ℝ) / bd) / 2 := by
    push_cast; field_simp [hadR.ne', hbdR.ne']
  have hum_eq : (((xn * yd + yn * xd) * (2 * ad * bd) - (an * bd + bn * ad) * xd * yd : Nat) : ℝ) /
        ((xd * yd * (2 * ad * bd) : Nat) : ℝ) =
      (xn : ℝ) / xd + (yn : ℝ) / yd - ((an : ℝ) / ad + (bn : ℝ) / bd) / 2 := by
    rw [Nat.cast_sub hlt_mid.le]
    push_cast; field_simp [hxdR.ne', hydR.ne', hadR.ne', hbdR.ne']
  have b1 := (powNeg47Iv_sound 1 hmn hmd).1
  have b2 := (powNeg47Iv_sound 0 humN humD).1
  rw [hzm_eq, Nat.cast_one] at b1
  rw [hum_eq, Nat.cast_zero, sub_zero] at b2
  unfold extFPosMidLo extPosIntegrand
  dsimp only
  set p1 := (powNeg47Iv (an * bd + bn * ad) (2 * ad * bd) 1).1
  set p2 := (powNeg47Iv ((xn * yd + yn * xd) * (2 * ad * bd) - (an * bd + bn * ad) * xd * yd)
    (xd * yd * (2 * ad * bd)) 0).1
  refine le_trans (div_le_div_of_nonneg_right (op_nat_div_le_real (p1 * p2) opScale (by dsimp [opScale]; positivity)) hsc.le) ?_
  rw [show ((p1 * p2 : Nat) : ℝ) / opScale / opScale = ((p1 : ℝ) / opScale) * ((p2 : ℝ) / opScale) by
    push_cast; ring]
  exact mul_le_mul b1 b2 (by positivity) (Real.rpow_nonneg (by positivity) _)

private lemma extFNegHi_sound {xn xd yn yd zn zd : Nat}
    (hx : 0 < xn) (hxd : 0 < xd) (hy : 0 < yn) (hyd : 0 < yd)
    (hzd : 0 < zd) (hyn : yn * zd ≤ zn * yd) :
    let x : ℝ := (xn : ℝ) / xd
    let y : ℝ := (yn : ℝ) / yd
    let z : ℝ := (zn : ℝ) / zd
    extNegIntegrand x y z ≤ ((extFNegHi xn xd yn yd zn zd : Nat) : ℝ) / opScale := by
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
  have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
  have hzdR : (0 : ℝ) < zd := Nat.cast_pos.mpr hzd
  have hzn : 0 < zn := by nlinarith
  have hvz_le : yn * xd * zd ≤ xn * yd * zd + zn * xd * yd := by
    have h1 : yn * xd * zd ≤ zn * xd * yd := by
      calc yn * xd * zd = yn * zd * xd := by ring
        _ ≤ zn * yd * xd := Nat.mul_le_mul_right xd hyn
        _ = zn * xd * yd := by ring
    omega
  have hvzN : 0 < xn * yd * zd + zn * xd * yd - yn * xd * zd := by
    have h1 : 0 < xn * yd * zd := by positivity
    have h2 : yn * xd * zd ≤ zn * xd * yd := by
      calc yn * xd * zd = yn * zd * xd := by ring
        _ ≤ zn * yd * xd := Nat.mul_le_mul_right xd hyn
        _ = zn * xd * yd := by ring
    omega
  have hvzD : 0 < xd * yd * zd := by positivity
  have hvz_eq : ((xn * yd * zd + zn * xd * yd - yn * xd * zd : Nat) : ℝ) / ((xd * yd * zd : Nat) : ℝ) =
      (xn : ℝ) / xd - (yn : ℝ) / yd + (zn : ℝ) / zd := by
    rw [Nat.cast_sub hvz_le]
    push_cast; field_simp [hxdR.ne', hydR.ne', hzdR.ne']; ring
  have b1 := (powNeg47Iv_sound 1 hzn hzd).2
  have b2 := (powNeg47Iv_sound 0 hvzN hvzD).2
  rw [Nat.cast_one] at b1
  rw [hvz_eq, Nat.cast_zero, sub_zero] at b2
  unfold extFNegHi extNegIntegrand
  dsimp only
  set q1 := (powNeg47Iv zn zd 1).2
  set q2 := (powNeg47Iv (xn * yd * zd + zn * xd * yd - yn * xd * zd) (xd * yd * zd) 0).2
  refine le_trans ?_ (div_le_div_of_nonneg_right (op_real_le_nat_ceil_div (q1 * q2) opScale (by dsimp [opScale]; positivity)) hsc.le)
  rw [show ((q1 * q2 : Nat) : ℝ) / opScale / opScale = ((q1 : ℝ) / opScale) * ((q2 : ℝ) / opScale) by
    push_cast; ring]
  have hvz_pos : (0 : ℝ) < (xn : ℝ) / xd - (yn : ℝ) / yd + (zn : ℝ) / zd := by
    rw [← hvz_eq]; positivity
  exact mul_le_mul b1 b2 (Real.rpow_nonneg hvz_pos.le _) (by positivity)

private lemma extPanelLo_sound {xn xd yn yd an ad bn bd : Nat}
    (hx : 0 < xn) (hxd : 0 < xd) (hy : 0 < yn) (hyd : 0 < yd)
    (had : 0 < ad) (hbd : 0 < bd) (hyn : yn * ad ≤ an * yd)
    (hle : an * bd ≤ bn * ad) (hlt : bn * xd * yd < (xn * yd + yn * xd) * bd) :
    let x : ℝ := (xn : ℝ) / xd
    let y : ℝ := (yn : ℝ) / yd
    ((extPanelLo xn xd yn yd an ad bn bd : Int) : ℝ) / opScale ≤
      ∫ z in ((an : ℝ) / ad)..((bn : ℝ) / bd), extPosIntegrand x y z - extNegIntegrand x y z := by
  have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
  have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
  have hadR : (0 : ℝ) < ad := Nat.cast_pos.mpr had
  have hbdR : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hy0 : (0 : ℝ) < (yn : ℝ) / yd := by positivity
  have hay : (yn : ℝ) / yd ≤ (an : ℝ) / ad := by
    rw [div_le_div_iff₀ hydR hadR]; exact_mod_cast hyn
  have hab : (an : ℝ) / ad ≤ (bn : ℝ) / bd := by
    rw [div_le_div_iff₀ hadR hbdR]; exact_mod_cast hle
  have hbxy : (bn : ℝ) / bd < (xn : ℝ) / xd + (yn : ℝ) / yd := by
    have h1 : ((bn * xd * yd : Nat) : ℝ) < (((xn * yd + yn * xd) * bd : Nat) : ℝ) := by exact_mod_cast hlt
    have hsum : (xn : ℝ) / xd + (yn : ℝ) / yd = ((xn * yd + yn * xd : Nat) : ℝ) / ((xd * yd : Nat) : ℝ) := by
      push_cast; field_simp [hxdR.ne', hydR.ne']
    rw [hsum, div_lt_div_iff₀ hbdR (by positivity)]
    push_cast at h1 ⊢; linarith
  have hxmy : 0 < (xn : ℝ) / xd - (yn : ℝ) / yd + (an : ℝ) / ad := by
    have : (0 : ℝ) < (xn : ℝ) / xd := by positivity
    linarith
  have hsub := (extLine_subinterval_bounds hy0 hay hab hbxy hxmy).1
  have hyn_b : yn * bd ≤ bn * yd := by
    have : (yn : ℝ) / yd ≤ (bn : ℝ) / bd := le_trans hay hab
    rw [div_le_div_iff₀ hydR hbdR] at this; exact_mod_cast this
  have hfp := extFPosMidLo_sound hx hxd hy hyd had hbd hyn hle hlt
  have hfnA := extFNegHi_sound hx hxd hy hyd had hyn
  have hfnB := extFNegHi_sound hx hxd hy hyd hbd hyn_b
  unfold extPanelLo
  dsimp only
  have hdzD_pos : (0 : ℤ) < ((2 * ad * bd : Nat) : ℤ) := by positivity
  set fp := extFPosMidLo xn xd yn yd an ad bn bd
  set fnA := extFNegHi xn xd yn yd an ad
  set fnB := extFNegHi xn xd yn yd bn bd
  have h1 := div_le_div_of_nonneg_right
    (int_ediv_le_real (((bn * ad - an * bd : Nat) : ℤ) * ((2 * fp : ℤ) - (fnA : ℤ) - (fnB : ℤ)))
      ((2 * ad * bd : Nat) : ℤ) hdzD_pos) hsc.le
  refine le_trans h1 (le_trans ?_ hsub)
  have hdz_eq : (bn : ℝ) / bd - (an : ℝ) / ad = ((bn * ad - an * bd : Nat) : ℝ) / ((ad * bd : Nat) : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; field_simp [hadR.ne', hbdR.ne']
  rw [hdz_eq]
  have halg : ((((bn * ad - an * bd : Nat) : ℤ) * ((2 * fp : ℤ) - (fnA : ℤ) - (fnB : ℤ)) : ℤ) : ℝ) /
        (((2 * ad * bd : Nat) : ℤ) : ℝ) / opScale =
      (((bn * ad - an * bd : Nat) : ℝ) / ((ad * bd : Nat) : ℝ)) * ((fp : ℝ) / opScale) -
        (((bn * ad - an * bd : Nat) : ℝ) / ((ad * bd : Nat) : ℝ)) / 2 *
          ((fnA : ℝ) / opScale + (fnB : ℝ) / opScale) := by
    push_cast; field_simp [hadR.ne', hbdR.ne', hsc.ne']; ring
  rw [halg]
  have hdz_nn : (0 : ℝ) ≤ ((bn * ad - an * bd : Nat) : ℝ) / ((ad * bd : Nat) : ℝ) := by positivity
  have hp1 := mul_le_mul_of_nonneg_left hfp hdz_nn
  have hp2 := mul_le_mul_of_nonneg_left (add_le_add hfnA hfnB) (div_nonneg hdz_nn (by norm_num : (0 : ℝ) ≤ 2))
  linarith

private lemma extIntegrand_nonneg {x y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (hzxy : z < x + y) :
    0 ≤ extPosIntegrand x y z - extNegIntegrand x y z := by
  dsimp only [extPosIntegrand, extNegIntegrand]
  rw [← mul_sub]
  refine mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hy hyz).le _) ?_
  exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith [alphaVal_pos]))

private lemma extIntegrand_intervalIntegrable {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hay : y ≤ a) (hab : a ≤ b) (hbxy : b < x + y) :
    IntervalIntegrable (fun z => extPosIntegrand x y z - extNegIntegrand x y z) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro z hz
  have hz0 : 0 < z := lt_of_lt_of_le hy (le_trans hay hz.1)
  have h1 : 0 < x + y - z := by linarith [hz.2]
  have h2 : 0 < x - y + z := by linarith [hz.1]
  exact (((continuousAt_id.rpow_const (Or.inl hz0.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1.ne'))).sub
    ((continuousAt_id.rpow_const (Or.inl hz0.ne')).mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne')))).continuousWithinAt

private lemma extFoldLo_sound {xn xd yn yd : Nat}
    (hx : 0 < xn) (hxd : 0 < xd) (hy : 0 < yn) (hyd : 0 < yd)
    (hxy : 33 * xd * yd < 20 * (xn * yd + yn * xd)) :
    ∀ (zs : List (Nat × Nat)) (cur : Nat × Nat) (acc : Int),
      0 < cur.2 → yn * cur.2 ≤ cur.1 * yd → 20 * cur.1 ≤ 33 * cur.2 →
      extValidNodes xn xd yn yd cur zs = true →
      let x : ℝ := (xn : ℝ) / xd
      let y : ℝ := (yn : ℝ) / yd
      ((extFoldLo xn xd yn yd acc cur zs - acc : Int) : ℝ) / opScale ≤
        ∫ z in ((cur.1 : ℝ) / cur.2)..rVal, extPosIntegrand x y z - extNegIntegrand x y z
  | [], cur, acc, hcd, hyn, hcR, _ => by
      simp only [extFoldLo, sub_self, Int.cast_zero, zero_div]
      have hle : (cur.1 : ℝ) / cur.2 ≤ rVal := by
        dsimp [rVal]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hcd) (by norm_num)]
        have h := Nat.cast_le (α := ℝ).mpr hcR; push_cast at h; linarith
      have hay : (yn : ℝ) / yd ≤ (cur.1 : ℝ) / cur.2 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hyd) (Nat.cast_pos.mpr hcd)]; exact_mod_cast hyn
      have hrxy : rVal < (xn : ℝ) / xd + (yn : ℝ) / yd := by
        have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
        have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
        dsimp [rVal]
        have hsum : (xn : ℝ) / xd + (yn : ℝ) / yd = ((xn * yd + yn * xd : Nat) : ℝ) / ((xd * yd : Nat) : ℝ) := by
          push_cast; field_simp [hxdR.ne', hydR.ne']
        rw [hsum, div_lt_div_iff₀ (by norm_num) (by positivity)]
        have h := Nat.cast_lt (α := ℝ).mpr hxy; push_cast at h ⊢; linarith
      exact intervalIntegral.integral_nonneg hle fun z hz =>
        extIntegrand_nonneg (by positivity) (le_trans hay hz.1) (lt_of_le_of_lt hz.2 hrxy)
  | z :: rest, cur, acc, hcd, hyn, _, hv => by
      simp only [extValidNodes, Bool.and_eq_true, decide_eq_true_iff] at hv
      rcases hv with ⟨⟨_, hzd, _, hle, hzR, hzlt⟩, hrest⟩
      have hp := extPanelLo_sound hx hxd hy hyd hcd hzd hyn hle hzlt
      have hyn_z : yn * z.2 ≤ z.1 * yd := by
        have h1 : (yn : ℝ) / yd ≤ (cur.1 : ℝ) / cur.2 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hyd) (Nat.cast_pos.mpr hcd)]; exact_mod_cast hyn
        have h2 : (cur.1 : ℝ) / cur.2 ≤ (z.1 : ℝ) / z.2 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hcd) (Nat.cast_pos.mpr hzd)]; exact_mod_cast hle
        have h3 := le_trans h1 h2
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hyd) (Nat.cast_pos.mpr hzd)] at h3; exact_mod_cast h3
      set p := extPanelLo xn xd yn yd cur.1 cur.2 z.1 z.2
      have hr := extFoldLo_sound hx hxd hy hyd hxy rest z (acc + p) hzd hyn_z hzR hrest
      have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
      have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
      have hrxy : rVal < (xn : ℝ) / xd + (yn : ℝ) / yd := by
        dsimp [rVal]
        have hsum : (xn : ℝ) / xd + (yn : ℝ) / yd = ((xn * yd + yn * xd : Nat) : ℝ) / ((xd * yd : Nat) : ℝ) := by
          push_cast; field_simp [hxdR.ne', hydR.ne']
        rw [hsum, div_lt_div_iff₀ (by norm_num) (by positivity)]
        have h := Nat.cast_lt (α := ℝ).mpr hxy; push_cast at h ⊢; linarith
      have hcur_z : (cur.1 : ℝ) / cur.2 ≤ (z.1 : ℝ) / z.2 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hcd) (Nat.cast_pos.mpr hzd)]; exact_mod_cast hle
      have hz_R : (z.1 : ℝ) / z.2 ≤ rVal := by
        dsimp [rVal]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hzd) (by norm_num)]
        have h := Nat.cast_le (α := ℝ).mpr hzR; push_cast at h; linarith
      have hay : (yn : ℝ) / yd ≤ (cur.1 : ℝ) / cur.2 := by
        rw [div_le_div_iff₀ hydR (Nat.cast_pos.mpr hcd)]; exact_mod_cast hyn
      have hi1 := extIntegrand_intervalIntegrable (by positivity) (by positivity) hay hcur_z (lt_of_le_of_lt hz_R hrxy)
      have hi2 := extIntegrand_intervalIntegrable (by positivity) (by positivity) (le_trans hay hcur_z) hz_R hrxy
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      unfold extFoldLo
      dsimp only at hp hr ⊢
      rw [← hadd]
      set res := extFoldLo xn xd yn yd (acc + p) z rest
      have heq : ((res - acc : Int) : ℝ) / opScale = ((res - (acc + p) : Int) : ℝ) / opScale + (p : ℝ) / opScale := by
        push_cast; ring
      rw [heq]; linarith

def extListCheck (xn xd yn yd : Nat) (zs : List (Nat × Nat)) : Bool :=
  match zs with
  | [] => true
  | z0 :: rest =>
      decide (0 < z0.2 ∧ yn * z0.2 ≤ z0.1 * yd ∧ 20 * z0.1 ≤ 33 * z0.2) &&
        extValidNodes xn xd yn yd z0 rest

lemma extLineEval_sound {xn xd yn yd : Nat}
    (hx : 0 < xn) (hxd : 0 < xd) (hy : 0 < yn) (hyd : 0 < yd)
    (hxy : 33 * xd * yd < 20 * (xn * yd + yn * xd))
    (zs : List (Nat × Nat)) (hv : extListCheck xn xd yn yd zs = true) :
    ((extLineEval xn xd yn yd zs : Nat) : ℝ) / opScale ≤ extLineIntegral ((xn : ℝ) / xd) ((yn : ℝ) / yd) := by
  have hrxy : rVal < (xn : ℝ) / xd + (yn : ℝ) / yd := by
    have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
    have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
    dsimp [rVal]
    have hsum : (xn : ℝ) / xd + (yn : ℝ) / yd = ((xn * yd + yn * xd : Nat) : ℝ) / ((xd * yd : Nat) : ℝ) := by
      push_cast; field_simp [hxdR.ne', hydR.ne']
    rw [hsum, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h := Nat.cast_lt (α := ℝ).mpr hxy; push_cast at h ⊢; linarith
  have hext_nn : 0 ≤ extLineIntegral ((xn : ℝ) / xd) ((yn : ℝ) / yd) := by
    dsimp only [extLineIntegral]; split_ifs with hyR
    · refine intervalIntegral.integral_nonneg hyR.le fun z hz => ?_
      have h := extIntegrand_nonneg (x := (xn : ℝ) / xd) (y := (yn : ℝ) / yd) (by positivity) hz.1
        (lt_of_le_of_lt hz.2 hrxy)
      dsimp only [extPosIntegrand, extNegIntegrand] at h; linarith
    · exact le_rfl
  cases zs with
  | nil => simp only [extLineEval, Nat.cast_zero, zero_div]; exact hext_nn
  | cons z0 rest =>
      simp only [extListCheck, Bool.and_eq_true, decide_eq_true_iff] at hv
      rcases hv with ⟨⟨hz0d, hyn0, hz0R⟩, hvalid⟩
      unfold extLineEval; dsimp only
      split_ifs with hpos
      · have hfold := extFoldLo_sound hx hxd hy hyd hxy rest z0 0 hz0d hyn0 hz0R hvalid
        simp only [sub_zero] at hfold
        set v := extFoldLo xn xd yn yd 0 z0 rest
        have hcast : ((v.toNat : Nat) : ℝ) = (v : ℝ) := by
          have : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hpos)
          rw [← this]; exact (Int.cast_natCast _).symm
        rw [hcast]
        refine le_trans hfold ?_
        have hay : (yn : ℝ) / yd ≤ (z0.1 : ℝ) / z0.2 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hyd) (Nat.cast_pos.mpr hz0d)]; exact_mod_cast hyn0
        have hzR : (z0.1 : ℝ) / z0.2 ≤ rVal := by
          dsimp [rVal]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz0d) (by norm_num)]
          have h := Nat.cast_le (α := ℝ).mpr hz0R; push_cast at h; linarith
        dsimp only [extLineIntegral]
        by_cases hyR : (yn : ℝ) / yd < rVal
        · rw [ite_eq_left hyR]
          have hfeq : (fun z => z ^ (-alphaVal - 1) * (((xn : ℝ) / xd + (yn : ℝ) / yd - z) ^ (-alphaVal) -
                ((xn : ℝ) / xd - (yn : ℝ) / yd + z) ^ (-alphaVal))) =
              fun z => extPosIntegrand ((xn : ℝ) / xd) ((yn : ℝ) / yd) z -
                extNegIntegrand ((xn : ℝ) / xd) ((yn : ℝ) / yd) z :=
            funext fun z => by dsimp [extPosIntegrand, extNegIntegrand]; ring
          rw [hfeq]
          have hi1 := extIntegrand_intervalIntegrable (by positivity) (by positivity) le_rfl hay (lt_of_le_of_lt hzR hrxy)
          have hi2 := extIntegrand_intervalIntegrable (by positivity) (by positivity) hay hzR hrxy
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hp1 : 0 ≤ ∫ z in ((yn : ℝ) / yd)..((z0.1 : ℝ) / z0.2),
              extPosIntegrand ((xn : ℝ) / xd) ((yn : ℝ) / yd) z -
                extNegIntegrand ((xn : ℝ) / xd) ((yn : ℝ) / yd) z :=
            intervalIntegral.integral_nonneg hay fun z hz =>
              extIntegrand_nonneg (by positivity) hz.1 (lt_of_le_of_lt (le_trans hz.2 hzR) hrxy)
          linarith
        · rw [ite_eq_right hyR]
          have heq : (z0.1 : ℝ) / z0.2 = rVal := le_antisymm hzR (le_trans (not_lt.mp hyR) hay)
          rw [heq, intervalIntegral.integral_same]
      · simp only [Nat.cast_zero, zero_div]; exact hext_nn

lemma extTotalCEval_sound {xn xd yn yd : Nat}
    (hx : 0 < xn) (hxd : 0 < xd) (hy : 0 < yn) (hyd : 0 < yd)
    (hxy : 33 * xd * yd < 20 * (xn * yd + yn * xd))
    (zs1 zs2 : List (Nat × Nat))
    (hv1 : extListCheck xn xd yn yd zs1 = true) (hv2 : extListCheck yn yd xn xd zs2 = true) :
    ((extTotalCEval xn xd yn yd zs1 zs2 : Nat) : ℝ) / opScale ≤
      ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) ((xn : ℝ) / xd) ((yn : ℝ) / yd) := by
  have hxdR : (0 : ℝ) < xd := Nat.cast_pos.mpr hxd
  have hydR : (0 : ℝ) < yd := Nat.cast_pos.mpr hyd
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hrxy : rVal < (xn : ℝ) / xd + (yn : ℝ) / yd := by
    dsimp [rVal]
    have hsum : (xn : ℝ) / xd + (yn : ℝ) / yd = ((xn * yd + yn * xd : Nat) : ℝ) / ((xd * yd : Nat) : ℝ) := by
      push_cast; field_simp [hxdR.ne', hydR.ne']
    rw [hsum, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h := Nat.cast_lt (α := ℝ).mpr hxy; push_cast at h ⊢; linarith
  rw [aOp_kRad_exterior (by positivity) (by positivity) hrxy]
  have h1 := extLineEval_sound hx hxd hy hyd hxy zs1 hv1
  have h2 := extLineEval_sound hy hyd hx hxd (by nlinarith) zs2 hv2
  unfold extTotalCEval
  dsimp only
  set s1 := extLineEval xn xd yn yd zs1
  set s2 := extLineEval yn yd xn xd zs2
  have hcd_pos : 0 < coeffDen := by norm_num [coeffDen]
  refine le_trans (div_le_div_of_nonneg_right (op_nat_div_le_real (cRadNum * 2 * (s1 + s2)) coeffDen hcd_pos) hsc.le) ?_
  rw [show ((cRadNum * 2 * (s1 + s2) : Nat) : ℝ) / coeffDen / opScale =
      ((cRadNum : ℝ) / coeffDen) * (2 * ((s1 : ℝ) / opScale + (s2 : ℝ) / opScale)) by push_cast; ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [cRadNum, coeffDen]; positivity)

end C47aHardyLittlewoodUB

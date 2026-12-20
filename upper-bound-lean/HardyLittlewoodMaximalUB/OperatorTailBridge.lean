module

public import HardyLittlewoodMaximalUB.OperatorKnotBridge
public import HardyLittlewoodMaximalUB.OperatorRadialBase


@[expose] public section

open MeasureTheory

namespace C47aHardyLittlewoodUB

def tailWDen : Nat := 131072
def tailWMax : Nat := 67108864

def pochTailNum (k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => 47
  | 2 => 4089
  | _ => 519303

def pochTailDen (k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => 40
  | 2 => 1600
  | _ => 64000

def rem512Hi (k : Nat) : Nat :=
  match k with
  | 0 => 200000
  | _ => 1000

def tailF0Iv (dNum dDen wIdx k : Nat) : Nat × Nat :=
  let (rLo, rHi) := powNeg47Iv (1081344 + 5 * wIdx) 655360 1
  let (dLo, dHi) := powNeg47Iv (dNum * tailWDen + wIdx * dDen) (dDen * tailWDen) k
  ((rLo * dLo) / opScale, (rHi * dHi + opScale - 1) / opScale)

def tailAbsF1Iv (dNum dDen wIdx k : Nat) : Nat × Nat :=
  let (fLo, fHi) := tailF0Iv dNum dDen wIdx k
  let g1Num := 1425408
  let g1Den := 1081344 + 5 * wIdx
  let g2Num := (47 + 40 * k) * dDen * 32768
  let g2Den := 10 * (dNum * tailWDen + wIdx * dDen)
  ((fLo * g1Num) / g1Den + (fLo * g2Num) / g2Den,
   (fHi * g1Num + g1Den - 1) / g1Den + (fHi * g2Num + g2Den - 1) / g2Den)

def tailPanelCM4 (dNum dDen wa wb k : Nat) : Int × Int :=
  let wm := (wa + wb) / 2
  let h : Nat := wb - wa
  let (faLo, faHi) := tailF0Iv dNum dDen wa k
  let (fbLo, fbHi) := tailF0Iv dNum dDen wb k
  let (_fmLo, fmHi) := tailF0Iv dNum dDen wm k
  let (_gaLo, gaHi) := tailAbsF1Iv dNum dDen wa k
  let (gbLo, _gbHi) := tailAbsF1Iv dNum dDen wb k
  let numLo : Int := ((6 * h * tailWDen * (faLo + fbLo) : Nat) : Int) -
    ((h * h : Nat) : Int) * ((gaHi : Int) - (gbLo : Int))
  let lo : Int := Int.ediv numLo ((12 * tailWDen * tailWDen : Nat) : Int)
  let hi : Int := (((h * (faHi + 4 * fmHi + fbHi) + 6 * tailWDen - 1) / (6 * tailWDen) : Nat) : Int)
  (lo, hi)

def tailValidNodes (cur : Nat) : List Nat → Bool
  | [] => cur == tailWMax
  | w :: rest => decide (cur ≤ w ∧ (cur + w) % 2 = 0) && tailValidNodes w rest

def tailFoldCM4 (dNum dDen k : Nat) (accLo accHi : Int) (cur : Nat) : List Nat → Int × Int
  | [] => (accLo, accHi)
  | w :: rest =>
      let (pLo, pHi) := tailPanelCM4 dNum dDen cur w k
      tailFoldCM4 dNum dDen k (accLo + pLo) (accHi + pHi) w rest

def tailEvalDeriv (dNum dDen k : Nat) (ws : List Nat) : Int × Int :=
  let (iLo, iHi) := tailFoldCM4 dNum dDen k 0 (rem512Hi k : Int) 0 ws
  let pn : Int := (pochTailNum k : Int)
  let pd : Int := (pochTailDen k : Int)
  let tLo : Int := Int.ediv (iLo * pn) pd
  let tHi : Int := -Int.ediv (-(iHi * pn)) pd
  if k % 2 == 1 then (-tHi, -tLo) else (tLo, tHi)

def tailActiveWNodesAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => [tailWMax]
  | fuel + 1, cur, step =>
      if cur ≥ tailWMax then []
      else
        let w1 := min tailWMax (cur + step)
        let w2 := min tailWMax (w1 + step)
        let w3 := min tailWMax (w2 + step)
        let w4 := min tailWMax (w3 + step)
        let w5 := min tailWMax (w4 + step)
        let w6 := min tailWMax (w5 + step)
        let w7 := min tailWMax (w6 + step)
        let w8 := min tailWMax (w7 + step)
        let tail := if w8 ≥ tailWMax then [] else tailActiveWNodesAux fuel w8 (step * 2)
        if w1 ≥ tailWMax then [tailWMax]
        else if w2 ≥ tailWMax then [w1, tailWMax]
        else if w3 ≥ tailWMax then [w1, w2, tailWMax]
        else if w4 ≥ tailWMax then [w1, w2, w3, tailWMax]
        else if w5 ≥ tailWMax then [w1, w2, w3, w4, tailWMax]
        else if w6 ≥ tailWMax then [w1, w2, w3, w4, w5, tailWMax]
        else if w7 ≥ tailWMax then [w1, w2, w3, w4, w5, w6, tailWMax]
        else w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: tail

def tailActiveWNodes (dNum dDen : Nat) : List Nat :=
  let bn : Int := (Nat.log2 dNum : Int)
  let bd : Int := (Nat.log2 dDen : Int)
  let diff : Int := bn - bd
  let lg : Int :=
    if diff ≥ 0 then (if dNum ≥ (dDen <<< diff.toNat) then diff else diff - 1)
    else (if (dNum <<< (-diff).toNat) ≥ dDen then diff else diff - 1)
  let sExp : Int := max (-16) (min (-6) (lg - 4))
  let step : Nat := 1 <<< (17 + sExp).toNat
  tailActiveWNodesAux 44 0 step

private lemma tailF0Iv_sound {dNum dDen : Nat} (wIdx k : Nat) (hn : 0 < dNum) (hd : 0 < dDen) :
    let d : ℝ := (dNum : ℝ) / dDen
    let w : ℝ := (wIdx : ℝ) / tailWDen
    ((tailF0Iv dNum dDen wIdx k).1 : ℝ) / opScale ≤ tailWeight k d w ∧
      tailWeight k d w ≤ ((tailF0Iv dNum dDen wIdx k).2 : ℝ) / opScale := by
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hr_eq : ((1081344 + 5 * wIdx : Nat) : ℝ) / ((655360 : Nat) : ℝ) = rVal + (wIdx : ℝ) / tailWDen := by
    dsimp [rVal, tailWDen]; push_cast; ring
  have hd_eq : ((dNum * tailWDen + wIdx * dDen : Nat) : ℝ) / ((dDen * tailWDen : Nat) : ℝ) =
      (dNum : ℝ) / dDen + (wIdx : ℝ) / tailWDen := by
    have hdne : (dDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hwne : (tailWDen : ℝ) ≠ 0 := by dsimp [tailWDen]; positivity
    push_cast; field_simp [hdne, hwne]
  have hr_b := powNeg47Iv_sound 1 (by omega : 0 < 1081344 + 5 * wIdx) (by norm_num : 0 < 655360)
  have hd_b := powNeg47Iv_sound k (by dsimp [tailWDen]; positivity : 0 < dNum * tailWDen + wIdx * dDen)
    (by dsimp [tailWDen]; positivity : 0 < dDen * tailWDen)
  rw [hr_eq, Nat.cast_one] at hr_b
  rw [hd_eq] at hd_b
  unfold tailF0Iv tailWeight
  dsimp only
  set rIv := powNeg47Iv (1081344 + 5 * wIdx) 655360 1
  set dIv := powNeg47Iv (dNum * tailWDen + wIdx * dDen) (dDen * tailWDen) k
  constructor
  · have h1 := div_le_div_of_nonneg_right (op_nat_div_le_real (rIv.1 * dIv.1) opScale (by dsimp [opScale]; positivity)) hsc.le
    refine le_trans h1 ?_
    have h2 : ((rIv.1 * dIv.1 : Nat) : ℝ) / opScale / opScale = ((rIv.1 : ℝ) / opScale) * ((dIv.1 : ℝ) / opScale) := by
      push_cast; ring
    rw [h2]
    exact mul_le_mul hr_b.1 hd_b.1 (by positivity) (Real.rpow_nonneg (by dsimp [rVal, tailWDen]; positivity) _)
  · have h1 := div_le_div_of_nonneg_right (op_real_le_nat_ceil_div (rIv.2 * dIv.2) opScale (by dsimp [opScale]; positivity)) hsc.le
    refine le_trans ?_ h1
    have h2 : ((rIv.2 * dIv.2 : Nat) : ℝ) / opScale / opScale = ((rIv.2 : ℝ) / opScale) * ((dIv.2 : ℝ) / opScale) := by
      push_cast; ring
    rw [h2]
    exact mul_le_mul hr_b.2 hd_b.2 (Real.rpow_nonneg (by dsimp [tailWDen]; positivity) _) (by positivity)

private lemma tailAbsF1Iv_sound {dNum dDen : Nat} (wIdx k : Nat) (hn : 0 < dNum) (hd : 0 < dDen) :
    let d : ℝ := (dNum : ℝ) / dDen
    let w : ℝ := (wIdx : ℝ) / tailWDen
    ((tailAbsF1Iv dNum dDen wIdx k).1 : ℝ) / opScale ≤ -tailWeightWDeriv k 1 d w ∧
      -tailWeightWDeriv k 1 d w ≤ ((tailAbsF1Iv dNum dDen wIdx k).2 : ℝ) / opScale := by
  have hd_pos : (0 : ℝ) < (dNum : ℝ) / dDen := by positivity
  have hw_nn : (0 : ℝ) ≤ (wIdx : ℝ) / tailWDen := by positivity
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  obtain ⟨hfLo, hfHi⟩ := tailF0Iv_sound wIdx k hn hd
  have hderiv := tailWeightWDeriv_one_eq k hd_pos hw_nn
  have hneg : -tailWeightWDeriv k 1 ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) =
      tailWeight k ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) *
        ((alphaVal + 1) / (rVal + (wIdx : ℝ) / tailWDen)) +
      tailWeight k ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) *
        ((alphaVal + k) / ((dNum : ℝ) / dDen + (wIdx : ℝ) / tailWDen)) := by
    rw [hderiv]; ring
  have hg1 : (alphaVal + 1) / (rVal + (wIdx : ℝ) / tailWDen) = (1425408 : ℝ) / ((1081344 + 5 * wIdx : Nat) : ℝ) := by
    have hne : (1081344 + 5 * (wIdx : ℝ)) ≠ 0 := by positivity
    dsimp [alphaVal, rVal, tailWDen]; push_cast; field_simp [hne]; ring
  have hg2 : (alphaVal + k) / ((dNum : ℝ) / dDen + (wIdx : ℝ) / tailWDen) =
      (((47 + 40 * k) * dDen * 32768 : Nat) : ℝ) / ((10 * (dNum * tailWDen + wIdx * dDen) : Nat) : ℝ) := by
    have hdne : (dDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hne : (dNum : ℝ) * 131072 + wIdx * dDen ≠ 0 := by positivity
    dsimp [alphaVal, tailWDen]; push_cast; field_simp [hdne, hne]; ring
  dsimp only
  rw [hneg, hg1, hg2]
  unfold tailAbsF1Iv
  dsimp only
  set fIv := tailF0Iv dNum dDen wIdx k
  set g1Den := 1081344 + 5 * wIdx
  set g2Num := (47 + 40 * k) * dDen * 32768
  set g2Den := 10 * (dNum * tailWDen + wIdx * dDen)
  have hg1d : 0 < g1Den := by dsimp [g1Den]; omega
  have hg2d : 0 < g2Den := by dsimp [g2Den, tailWDen]; positivity
  constructor
  · push_cast; rw [add_div]
    have h1 : (((fIv.1 * 1425408) / g1Den : Nat) : ℝ) / opScale ≤
        tailWeight k ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) * ((1425408 : ℝ) / g1Den) := by
      refine le_trans (div_le_div_of_nonneg_right (op_nat_div_le_real _ _ hg1d) hsc.le) ?_
      rw [show ((fIv.1 * 1425408 : Nat) : ℝ) / g1Den / opScale = ((fIv.1 : ℝ) / opScale) * ((1425408 : ℝ) / g1Den) by
        push_cast; ring]
      exact mul_le_mul_of_nonneg_right hfLo (by positivity)
    have h2 : (((fIv.1 * g2Num) / g2Den : Nat) : ℝ) / opScale ≤
        tailWeight k ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) * ((g2Num : ℝ) / g2Den) := by
      refine le_trans (div_le_div_of_nonneg_right (op_nat_div_le_real _ _ hg2d) hsc.le) ?_
      rw [show ((fIv.1 * g2Num : Nat) : ℝ) / g2Den / opScale = ((fIv.1 : ℝ) / opScale) * ((g2Num : ℝ) / g2Den) by
        push_cast; ring]
      exact mul_le_mul_of_nonneg_right hfLo (by positivity)
    linarith
  · push_cast; rw [add_div]
    have h1 : tailWeight k ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) * ((1425408 : ℝ) / g1Den) ≤
        (((fIv.2 * 1425408 + g1Den - 1) / g1Den : Nat) : ℝ) / opScale := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (op_real_le_nat_ceil_div _ _ hg1d) hsc.le)
      rw [show ((fIv.2 * 1425408 : Nat) : ℝ) / g1Den / opScale = ((fIv.2 : ℝ) / opScale) * ((1425408 : ℝ) / g1Den) by
        push_cast; ring]
      exact mul_le_mul_of_nonneg_right hfHi (by positivity)
    have h2 : tailWeight k ((dNum : ℝ) / dDen) ((wIdx : ℝ) / tailWDen) * ((g2Num : ℝ) / g2Den) ≤
        (((fIv.2 * g2Num + g2Den - 1) / g2Den : Nat) : ℝ) / opScale := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (op_real_le_nat_ceil_div _ _ hg2d) hsc.le)
      rw [show ((fIv.2 * g2Num : Nat) : ℝ) / g2Den / opScale = ((fIv.2 : ℝ) / opScale) * ((g2Num : ℝ) / g2Den) by
        push_cast; ring]
      exact mul_le_mul_of_nonneg_right hfHi (by positivity)
    linarith

private lemma tailPanelCM4_sound {dNum dDen wa wb : Nat} (k : Nat)
    (hn : 0 < dNum) (hd : 0 < dDen) (hle : wa ≤ wb) (hev : (wa + wb) % 2 = 0) :
    let d : ℝ := (dNum : ℝ) / dDen
    let p := tailPanelCM4 dNum dDen wa wb k
    (p.1 : ℝ) / opScale ≤ (∫ w in ((wa : ℝ) / tailWDen)..((wb : ℝ) / tailWDen), tailWeight k d w) ∧
      (∫ w in ((wa : ℝ) / tailWDen)..((wb : ℝ) / tailWDen), tailWeight k d w) ≤ (p.2 : ℝ) / opScale := by
  have hd_pos : (0 : ℝ) < (dNum : ℝ) / dDen := by positivity
  have hwd : (0 : ℝ) < tailWDen := by dsimp [tailWDen]; positivity
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hab : (wa : ℝ) / tailWDen ≤ (wb : ℝ) / tailWDen := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hwd.le
  obtain ⟨hcm_lo, hcm_hi⟩ := tailWeight_subinterval_cm4 k hd_pos (by positivity) hab
  have hwm : (((wa + wb) / 2 : Nat) : ℝ) / tailWDen = ((wa : ℝ) / tailWDen + (wb : ℝ) / tailWDen) / 2 := by
    have h2 : 2 * ((wa + wb) / 2) = wa + wb := by omega
    have h2r : (2 : ℝ) * (((wa + wb) / 2 : Nat) : ℝ) = (wa : ℝ) + wb := by exact_mod_cast h2
    field_simp [hwd.ne']; linarith
  have hdiff : (wb : ℝ) / tailWDen - (wa : ℝ) / tailWDen = ((wb - wa : Nat) : ℝ) / tailWDen := by
    rw [Nat.cast_sub hle]; ring
  obtain ⟨faLo, faHi⟩ := tailF0Iv_sound wa k hn hd
  obtain ⟨fbLo, fbHi⟩ := tailF0Iv_sound wb k hn hd
  obtain ⟨_, fmHi⟩ := tailF0Iv_sound ((wa + wb) / 2) k hn hd
  obtain ⟨_, gaHi⟩ := tailAbsF1Iv_sound wa k hn hd
  obtain ⟨gbLo, _⟩ := tailAbsF1Iv_sound wb k hn hd
  rw [hwm] at fmHi
  unfold tailPanelCM4
  dsimp only
  set h : Nat := wb - wa
  set fa := tailF0Iv dNum dDen wa k
  set fb := tailF0Iv dNum dDen wb k
  set fm := tailF0Iv dNum dDen ((wa + wb) / 2) k
  set ga := tailAbsF1Iv dNum dDen wa k
  set gb := tailAbsF1Iv dNum dDen wb k
  constructor
  · have hd12 : (0 : ℤ) < (12 * tailWDen * tailWDen : Nat) := by dsimp [tailWDen]; positivity
    have h1 := div_le_div_of_nonneg_right
      (int_ediv_le_real (((6 * h * tailWDen * (fa.1 + fb.1) : Nat) : ℤ) -
        ((h * h : Nat) : ℤ) * ((ga.2 : ℤ) - (gb.1 : ℤ))) ((12 * tailWDen * tailWDen : Nat) : ℤ) hd12) hsc.le
    refine le_trans h1 (le_trans ?_ hcm_lo)
    rw [hdiff]
    have halg : (((((6 * h * tailWDen * (fa.1 + fb.1) : Nat) : ℤ) -
          ((h * h : Nat) : ℤ) * ((ga.2 : ℤ) - (gb.1 : ℤ)) : ℤ) : ℝ) /
          (((12 * tailWDen * tailWDen : Nat) : ℤ) : ℝ)) / opScale =
        ((h : ℝ) / tailWDen) / 2 * ((fa.1 : ℝ) / opScale + (fb.1 : ℝ) / opScale) -
          ((h : ℝ) / tailWDen) ^ 2 / 12 * ((ga.2 : ℝ) / opScale - (gb.1 : ℝ) / opScale) := by
      push_cast; field_simp [hwd.ne', hsc.ne']; ring
    rw [halg]
    have h1t : ((h : ℝ) / tailWDen) / 2 * ((fa.1 : ℝ) / opScale + (fb.1 : ℝ) / opScale) ≤
        ((h : ℝ) / tailWDen) / 2 * (tailWeight k ((dNum : ℝ) / dDen) ((wa : ℝ) / tailWDen) +
          tailWeight k ((dNum : ℝ) / dDen) ((wb : ℝ) / tailWDen)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2t : ((h : ℝ) / tailWDen) ^ 2 / 12 * (tailWeightWDeriv k 1 ((dNum : ℝ) / dDen) ((wb : ℝ) / tailWDen) -
          tailWeightWDeriv k 1 ((dNum : ℝ) / dDen) ((wa : ℝ) / tailWDen)) ≤
        ((h : ℝ) / tailWDen) ^ 2 / 12 * ((ga.2 : ℝ) / opScale - (gb.1 : ℝ) / opScale) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have h6d : 0 < 6 * tailWDen := by dsimp [tailWDen]; positivity
    have h1 := div_le_div_of_nonneg_right (op_real_le_nat_ceil_div (h * (fa.2 + 4 * fm.2 + fb.2)) (6 * tailWDen) h6d) hsc.le
    rw [Int.cast_natCast]
    refine le_trans (le_trans hcm_hi ?_) h1
    rw [hdiff]
    have halg : ((h * (fa.2 + 4 * fm.2 + fb.2) : Nat) : ℝ) / ((6 * tailWDen : Nat) : ℝ) / opScale =
        ((h : ℝ) / tailWDen) / 6 * ((fa.2 : ℝ) / opScale + 4 * ((fm.2 : ℝ) / opScale) + (fb.2 : ℝ) / opScale) := by
      push_cast; field_simp [hwd.ne', hsc.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma tailFoldCM4_sound {dNum dDen : Nat} (k : Nat) (hn : 0 < dNum) (hd : 0 < dDen) :
    ∀ (ws : List Nat) (cur : Nat) (accLo accHi : Int),
      tailValidNodes cur ws = true →
      let d : ℝ := (dNum : ℝ) / dDen
      let res := tailFoldCM4 dNum dDen k accLo accHi cur ws
      ((res.1 - accLo : ℤ) : ℝ) / opScale ≤ (∫ w in ((cur : ℝ) / tailWDen)..(512 : ℝ), tailWeight k d w) ∧
        (∫ w in ((cur : ℝ) / tailWDen)..(512 : ℝ), tailWeight k d w) ≤ ((res.2 - accHi : ℤ) : ℝ) / opScale
  | [], cur, accLo, accHi, hv => by
      simp only [tailValidNodes, beq_iff_eq] at hv
      subst hv
      have h512 : ((tailWMax : ℝ) / tailWDen) = 512 := by norm_num [tailWMax, tailWDen]
      simp only [tailFoldCM4, h512, intervalIntegral.integral_same, sub_self, Int.cast_zero, zero_div, le_rfl, and_self]
  | w :: rest, cur, accLo, accHi, hv => by
      simp only [tailValidNodes, Bool.and_eq_true, decide_eq_true_iff] at hv
      rcases hv with ⟨⟨hle, hev⟩, hrest⟩
      have hp := tailPanelCM4_sound k hn hd hle hev
      set p := tailPanelCM4 dNum dDen cur w k
      have hr := tailFoldCM4_sound k hn hd rest w (accLo + p.1) (accHi + p.2) hrest
      have hcont : ContinuousOn (tailWeight k ((dNum : ℝ) / dDen)) (Set.Ici (0 : ℝ)) := fun x hx =>
        (((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by linarith [rVal_pos, Set.mem_Ici.mp hx] : rVal + x ≠ 0))).mul
          ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by linarith [show (0 : ℝ) < (dNum : ℝ) / dDen by positivity, Set.mem_Ici.mp hx] :
              (dNum : ℝ) / dDen + x ≠ 0)))).continuousWithinAt
      have hhi : (w : ℝ) / tailWDen ≤ 512 := by
        have h512 : (tailWMax : ℝ) / tailWDen = 512 := by norm_num [tailWMax, tailWDen]
        have hle_max : ∀ (l : List Nat) (c : Nat), tailValidNodes c l = true → c ≤ tailWMax := by
          intro l; induction l with
          | nil => intro c hc; simp only [tailValidNodes, beq_iff_eq] at hc; omega
          | cons u t ih =>
              intro c hc; simp only [tailValidNodes, Bool.and_eq_true, decide_eq_true_iff] at hc
              exact le_trans hc.1.1 (ih u hc.2)
        rw [← h512]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle_max rest w hrest)) (by dsimp [tailWDen]; positivity)
      have h_i1 : IntervalIntegrable (tailWeight k ((dNum : ℝ) / dDen)) volume ((cur : ℝ) / tailWDen) ((w : ℝ) / tailWDen) :=
        (hcont.mono (fun x hx => by rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by dsimp [tailWDen]; positivity))] at hx; exact le_trans (by positivity) hx.1)).intervalIntegrable
      have h_i2 : IntervalIntegrable (tailWeight k ((dNum : ℝ) / dDen)) volume ((w : ℝ) / tailWDen) 512 :=
        (hcont.mono (fun x hx => by rw [Set.uIcc_of_le hhi] at hx; exact le_trans (by positivity) hx.1)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals h_i1 h_i2
      unfold tailFoldCM4
      dsimp only at hp hr ⊢
      rw [← hadd]
      set res := tailFoldCM4 dNum dDen k (accLo + p.1) (accHi + p.2) w rest
      have e1 : ((res.1 - accLo : ℤ) : ℝ) / opScale = ((res.1 - (accLo + p.1) : ℤ) : ℝ) / opScale + (p.1 : ℝ) / opScale := by
        push_cast; ring
      have e2 : ((res.2 - accHi : ℤ) : ℝ) / opScale = ((res.2 - (accHi + p.2) : ℤ) : ℝ) / opScale + (p.2 : ℝ) / opScale := by
        push_cast; ring
      rw [e1, e2]; constructor <;> linarith

private lemma rem512Hi_bound {k : Nat} (hk : k ≤ 3) :
    (2 * alphaVal + k)⁻¹ * (512 : ℝ) ^ (-2 * alphaVal - k) ≤ (rem512Hi k : ℝ) / opScale := by
  have h512_eq : (512 : ℝ) ^ (-2 * alphaVal) = (1 / 2097152 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) / 20) := by
    have h1 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (9 : ℝ) * (-2 * alphaVal) = (-21 : ℝ) + (-(3 : ℝ) / 20) by norm_num [alphaVal],
      Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have h2_neg3 : (2 : ℝ) ^ (-(3 : ℝ) / 20) ≤ 19 / 20 := by
    have hpow : ((2 : ℝ) ^ (-(3 : ℝ) / 20)) ^ (20 : ℕ) ≤ (19 / 20 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (-(3 : ℝ) / 20) * ((20 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    have hrt := Real.rpow_le_rpow (pow_nonneg (Real.rpow_nonneg (by norm_num) _) 20) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_natCast (19 / 20 : ℝ) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 19 / 20),
      show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hrt
    exact hrt
  have h512_base : (512 : ℝ) ^ (-2 * alphaVal) ≤ 19 / 41943040 := by rw [h512_eq]; linarith
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · simp only [Nat.cast_zero, add_zero, sub_zero, rem512Hi, opScale]
    have hα : (2 * alphaVal)⁻¹ = 20 / 47 := by norm_num [alphaVal]
    rw [hα]; linarith
  · rw [show (-2 * alphaVal - ((1 : Nat) : ℝ)) = -2 * alphaVal + (-1 : ℝ) by push_cast; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 512), Real.rpow_neg_one]
    have hα : (2 * alphaVal + ((1 : Nat) : ℝ))⁻¹ = 20 / 67 := by norm_num [alphaVal]
    rw [hα]; simp only [rem512Hi, opScale]; linarith
  · rw [show (-2 * alphaVal - ((2 : Nat) : ℝ)) = -2 * alphaVal + (-((2 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 512), Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hα : (2 * alphaVal + ((2 : Nat) : ℝ))⁻¹ = 20 / 87 := by norm_num [alphaVal]
    rw [hα]; simp only [rem512Hi, opScale]; linarith
  · rw [show (-2 * alphaVal - ((3 : Nat) : ℝ)) = -2 * alphaVal + (-((3 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 512), Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hα : (2 * alphaVal + ((3 : Nat) : ℝ))⁻¹ = 20 / 107 := by norm_num [alphaVal]
    rw [hα]; simp only [rem512Hi, opScale]; linarith

lemma tailEvalDeriv_sound {dNum dDen : Nat} (k : Nat) (hk : k ≤ 3) (hn : 0 < dNum) (hd : 0 < dDen)
    (ws : List Nat) (hv : tailValidNodes 0 ws = true) :
    let d : ℝ := (dNum : ℝ) / dDen
    let iv := tailEvalDeriv dNum dDen k ws
    (iv.1 : ℝ) / opScale ≤ tailDeriv k d ∧ tailDeriv k d ≤ (iv.2 : ℝ) / opScale := by
  have hd_pos : (0 : ℝ) < (dNum : ℝ) / dDen := by positivity
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hf := tailFoldCM4_sound k hn hd ws 0 0 (rem512Hi k : Int) hv
  have hsplit := tailWeight_split k hd_pos (by norm_num : (0 : ℝ) ≤ 512)
  have hrem := tailWeight_remainder_le k hd_pos (by norm_num : (0 : ℝ) < 512)
  have hrem_hi := rem512Hi_bound hk
  set fold := tailFoldCM4 dNum dDen k 0 (rem512Hi k : Int) 0 ws
  simp only [Nat.cast_zero, zero_div, sub_zero] at hf
  have hI_lo : (fold.1 : ℝ) / opScale ≤ ∫ w in Set.Ioi (0 : ℝ), tailWeight k ((dNum : ℝ) / dDen) w := by
    rw [hsplit]; linarith [hf.1, hrem.1]
  have hI_hi : (∫ w in Set.Ioi (0 : ℝ), tailWeight k ((dNum : ℝ) / dDen) w) ≤ (fold.2 : ℝ) / opScale := by
    rw [hsplit]
    have hsub : ((fold.2 - (rem512Hi k : ℤ) : ℤ) : ℝ) / opScale = (fold.2 : ℝ) / opScale - (rem512Hi k : ℝ) / opScale := by
      push_cast; ring
    rw [hsub] at hf; linarith [hf.2, hrem.2, hrem_hi]
  have hpoch : ascPoch alphaVal k = (pochTailNum k : ℝ) / pochTailDen k := by
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;> norm_num [ascPoch, pochTailNum, pochTailDen, alphaVal]
  have hpd_pos : (0 : ℤ) < pochTailDen k := by
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;> norm_num [pochTailDen]
  have htLo : ((Int.ediv (fold.1 * (pochTailNum k : ℤ)) (pochTailDen k : ℤ) : ℤ) : ℝ) / opScale ≤
      ascPoch alphaVal k * ∫ w in Set.Ioi (0 : ℝ), tailWeight k ((dNum : ℝ) / dDen) w := by
    have h1 := div_le_div_of_nonneg_right
      (int_ediv_le_real (fold.1 * (pochTailNum k : ℤ)) (pochTailDen k : ℤ) hpd_pos) hsc.le
    refine le_trans h1 ?_
    rw [Int.cast_natCast, hpoch, show ((fold.1 * (pochTailNum k : ℤ) : ℤ) : ℝ) / (pochTailDen k : ℝ) / opScale =
      ((pochTailNum k : ℝ) / pochTailDen k) * ((fold.1 : ℝ) / opScale) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left hI_lo (by positivity)
  have htHi : ascPoch alphaVal k * (∫ w in Set.Ioi (0 : ℝ), tailWeight k ((dNum : ℝ) / dDen) w) ≤
      ((-Int.ediv (-(fold.2 * (pochTailNum k : ℤ))) (pochTailDen k : ℤ) : ℤ) : ℝ) / opScale := by
    have h1 := div_le_div_of_nonneg_right
      (real_le_neg_int_ediv (fold.2 * (pochTailNum k : ℤ)) (pochTailDen k : ℤ) hpd_pos) hsc.le
    refine le_trans ?_ h1
    rw [Int.cast_natCast, hpoch, show ((fold.2 * (pochTailNum k : ℤ) : ℤ) : ℝ) / (pochTailDen k : ℝ) / opScale =
      ((pochTailNum k : ℝ) / pochTailDen k) * ((fold.2 : ℝ) / opScale) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left hI_hi (by positivity)
  unfold tailEvalDeriv tailDeriv
  dsimp only
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · simp only [Nat.zero_mod, beq_iff_eq, zero_ne_one, ↓reduceIte, pow_zero, one_mul]; exact ⟨htLo, htHi⟩
  · simp only [show (1 : Nat) % 2 = 1 by rfl, beq_self_eq_true, ↓reduceIte, pow_one, neg_mul, one_mul,
      Int.cast_neg, neg_div, neg_neg]
    simp only [Int.cast_neg, neg_div] at htHi
    constructor <;> linarith
  · simp only [show (2 : Nat) % 2 = 0 by rfl, beq_iff_eq, zero_ne_one, ↓reduceIte,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]; exact ⟨htLo, htHi⟩
  · simp only [show (3 : Nat) % 2 = 1 by rfl, beq_self_eq_true, ↓reduceIte,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_mul, one_mul, Int.cast_neg, neg_div, neg_neg]
    simp only [Int.cast_neg, neg_div] at htHi
    constructor <;> linarith

end C47aHardyLittlewoodUB

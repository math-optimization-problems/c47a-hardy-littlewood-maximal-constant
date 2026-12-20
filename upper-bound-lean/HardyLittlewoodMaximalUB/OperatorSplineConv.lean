module

public import HardyLittlewoodMaximalUB.OperatorKnotPosC
public import HardyLittlewoodMaximalUB.KernelCertSq


@[expose] public section

namespace C47aHardyLittlewoodUB

abbrev Cubic4 := ℤ × ℤ × ℤ × ℤ
abbrev Row4 := Cubic4 × Cubic4 × Cubic4 × Cubic4
abbrev CubicIv := Cubic4 × Cubic4
abbrev Row4Iv := CubicIv × CubicIv × CubicIv × CubicIv
abbrev Net4 := Fin 4 → Fin 4 → ℤ

def knotAbs2Fast (m : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if m == 0 then (0, 0, 0, 0)
  else
    let am := m.natAbs
    if am ≤ 1308 then
      let iv := knotPos2 am
      if m > 0 then ((iv.1 : ℤ), (iv.2.1 : ℤ), (iv.2.2.1 : ℤ), (iv.2.2.2 : ℤ))
      else ((iv.1 : ℤ), (iv.2.1 : ℤ), -(iv.2.2.2 : ℤ), -(iv.2.2.1 : ℤ))
    else knotAbsRpowIv m 2

def knotAbs1Fast (m : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if m == 0 then (0, 0, 0, 0)
  else
    let am2 := 2 * m.natAbs
    if am2 ≤ 1308 then
      let iv := knotPos2 am2
      if m > 0 then ((iv.1 : ℤ), (iv.2.1 : ℤ), 2 * (iv.2.2.1 : ℤ), 2 * (iv.2.2.2 : ℤ))
      else ((iv.1 : ℤ), (iv.2.1 : ℤ), -(2 * (iv.2.2.2 : ℤ)), -(2 * (iv.2.2.1 : ℤ)))
    else knotAbsRpowIv m 1

def huFromPts (ivm iv0 ivp : ℤ × ℤ × ℤ × ℤ) : Cubic4 × Cubic4 :=
  let (fmL, _fmH, dmL, _dmH) := ivm
  let (_f0L, f0H, d0L, d0H) := iv0
  let (fpL, _fpH, _dpL, dpH) := ivp
  let hc0 := 2 * (fpL + fmL) - (dpH - dmL)
  let hc1 := 3 * (fpL - fmL) - (dpH + dmL)
  let hc2 := dpH - dmL
  let hc3 := (dpH + dmL) - (fpL - fmL)
  let d0Sum := d0L + d0H
  let d0Gap := d0H - d0L
  let uc0 := 4 * f0H + 2 * d0Gap
  let uc1 := 2 * d0Sum
  let uc2 := 2 * (ivp.2.1 + ivm.2.1) - 4 * f0H
  let uc3 := 2 * (ivp.2.1 - ivm.2.1) - 2 * d0Sum
  ((hc0, hc1, hc2, hc3), (uc0, uc1, uc2, uc3))

def knotHUMode (mode : Nat) (i k : ℤ) : Cubic4 × Cubic4 :=
  let d := i - k
  match mode with
  | 0 => huFromPts (knotAbs1Fast (2 * d)) (knotAbs1Fast (2 * d + 1)) (knotAbs1Fast (2 * d + 2))
  | 1 => huFromPts (knotAbs2Fast (4 * d)) (knotAbs2Fast (4 * d + 1)) (knotAbs2Fast (4 * d + 2))
  | _ => huFromPts (knotAbs2Fast (4 * d + 2)) (knotAbs2Fast (4 * d + 3)) (knotAbs2Fast (4 * d + 4))

def isNearKnot (i k : ℤ) : Bool :=
  decide ((i - 3 ≤ k ∧ k ≤ i + 4) ∨ (-6 ≤ k ∧ k ≤ 6))

def addScaledCubic (acc c : Cubic4) (w : ℤ) : Cubic4 :=
  (acc.1 + w * c.1, acc.2.1 + w * c.2.1, acc.2.2.1 + w * c.2.2.1, acc.2.2.2 + w * c.2.2.2)

def addCubic (a b : Cubic4) : Cubic4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def divCoeffDenIv (lo hi : Cubic4) : CubicIv :=
  let cd : ℤ := (coeffDen : ℤ)
  ((Int.ediv lo.1 cd, Int.ediv lo.2.1 cd, Int.ediv lo.2.2.1 cd, Int.ediv lo.2.2.2 cd),
   (-Int.ediv (-hi.1) cd, -Int.ediv (-hi.2.1) cd, -Int.ediv (-hi.2.2.1) cd, -Int.ediv (-hi.2.2.2) cd))

def farConvLoop (n i : ℤ) (mode : Nat) (k : ℤ) : Nat → Cubic4 → Cubic4
  | 0, acc => acc
  | cnt + 1, acc =>
      let acc' :=
        if isNearKnot i k then acc
        else
          let w := fourthDiffWeight n k
          if w == 0 then acc
          else
            let (hC, uC) := knotHUMode mode i k
            addScaledCubic acc (if w > 0 then hC else uC) w
      farConvLoop n i mode (k + 1) cnt acc'

def farConv (n i : ℤ) (mode : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 160 then (0, 0, 0, 0)
  else
    let kMax := 162 - an
    farConvLoop n i mode (-(kMax : ℤ)) (2 * kMax + 1) (0, 0, 0, 0)

def farRow4 (j0 i0 : ℤ) (mode : Nat) : Row4 :=
  (farConv (j0 - 1) i0 mode, farConv j0 i0 mode, farConv (j0 + 1) i0 mode, farConv (j0 + 2) i0 mode)

def nearConvRange (n aNum : ℤ) (dw : Nat) (k : ℤ) : Nat → Cubic4 → Cubic4
  | 0, acc => acc
  | cnt + 1, acc =>
      let w := fourthDiffWeight n k
      let acc' :=
        if w == 0 then acc
        else
          let (hC, uC) := knotHU aNum k dw
          addScaledCubic acc (if w > 0 then hC else uC) w
      nearConvRange n aNum dw (k + 1) cnt acc'

def nearConv (n i aNum : ℤ) (dw : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 160 then (0, 0, 0, 0)
  else
    let a1 := nearConvRange n aNum dw (-6) 13 (0, 0, 0, 0)
    let lo2 := max 7 (i - 3)
    let hi2 := i + 4
    if hi2 < lo2 then a1
    else nearConvRange n aNum dw lo2 ((hi2 - lo2 + 1).toNat) a1

def exactConv (n aNum : ℤ) (dw : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 160 then (0, 0, 0, 0)
  else
    let kMax := 162 - an
    nearConvRange n aNum dw (-(kMax : ℤ)) (2 * kMax + 1) (0, 0, 0, 0)

def exactRow4Iv (j0 aNum : ℤ) (dw : Nat) : Row4Iv :=
  let mk (n : ℤ) := let c := exactConv n aNum dw; divCoeffDenIv c c
  (mk (j0 - 1), mk j0, mk (j0 + 1), mk (j0 + 2))

def row4IvFromFar (j0 i0 aNum : ℤ) (dw : Nat) (shNum Dsh : ℤ) (farR : Row4) : Row4Iv :=
  let mk (n : ℤ) (fc : Cubic4) : CubicIv :=
    let (fLo, fHi) := restrictCubicIv fc shNum Dsh
    let nc := nearConv n i0 aNum dw
    divCoeffDenIv (addCubic fLo nc) (addCubic fHi nc)
  (mk (j0 - 1) farR.1, mk j0 farR.2.1, mk (j0 + 1) farR.2.2.1, mk (j0 + 2) farR.2.2.2)

def cbIntIv (i aNum : ℤ) (dw : Nat) (b k : Fin 4) : ℤ × ℤ :=
  let D : ℤ := ((1 <<< (dw + 1) : Nat) : ℤ)
  let mN : ℤ := 2 * (aNum - i * ((1 <<< dw : Nat) : ℤ)) + 1
  let den : ℤ := 6 * D * D * D
  let v : ℤ := splineMonoScaled b mN 1 D k * (opScale : ℤ)
  (Int.ediv v den, -Int.ediv (-v) den)

def ivMul (aLo aHi bLo bHi divBy : ℤ) : ℤ × ℤ :=
  let p1 := aLo * bLo
  let p2 := aLo * bHi
  let p3 := aHi * bLo
  let p4 := aHi * bHi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  (Int.ediv mn divBy, -Int.ediv (-mx) divBy)

def cubicGet (c : Cubic4) (k : Fin 4) : ℤ :=
  match k.1 with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2.1
  | _ => c.2.2.2

def row4Get (r : Row4Iv) (b : Fin 4) : CubicIv :=
  match b.1 with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | _ => r.2.2.2

def divSpl : ℤ := 4 * (opScale : ℤ) * (facSplScale : ℤ)

def buildSplineNetEntry (i j ax : ℤ) (dwx : Nat) (ay : ℤ) (dwy : Nat)
    (vx vy : Row4Iv) (k l : Fin 4) : ℤ × ℤ :=
  let step (b : Fin 4) : ℤ × ℤ :=
    let vxB := row4Get vx b
    let vyB := row4Get vy b
    let byB := cbIntIv j ay dwy b l
    let bxB := cbIntIv i ax dwx b k
    let (p1Lo, p1Hi) := ivMul (cubicGet vxB.1 k) (cubicGet vxB.2 k) byB.1 byB.2 1
    let (p2Lo, p2Hi) := ivMul (cubicGet vyB.1 l) (cubicGet vyB.2 l) bxB.1 bxB.2 1
    (p1Lo + p2Lo, p1Hi + p2Hi)
  let s0 := step 0; let s1 := step 1; let s2 := step 2; let s3 := step 3
  ivMul (s0.1 + s1.1 + s2.1 + s3.1) (s0.2 + s1.2 + s2.2 + s3.2) (facSplLo : ℤ) (facSplHi : ℤ) divSpl


private lemma knotAbs2Fast_sound (m : ℤ) :
    let iv := knotAbs2Fast m
    let x : ℝ := (m : ℝ) / 4
    let f : ℝ := |x| ^ ((3 : ℝ) - alphaVal)
    let d : ℝ := ((1 : ℝ) / 4) * ((3 : ℝ) - alphaVal) * x * |x| ^ ((1 : ℝ) - alphaVal)
    (iv.1 : ℝ) / opScale ≤ f ∧ f ≤ (iv.2.1 : ℝ) / opScale ∧
      (iv.2.2.1 : ℝ) / opScale ≤ d ∧ d ≤ (iv.2.2.2 : ℝ) / opScale := by
  have hb := knotAbsRpowIv_sound m 2
  have hsh : ((1 <<< 2 : Nat) : ℝ) = 4 := by norm_num
  simp only [hsh] at hb
  have heq_fn : knotAbs2Fast m = knotAbsRpowIv m 2 := by
    unfold knotAbs2Fast
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · have hmb : (m == 0) = false := by simp [hm0]
      simp only [hmb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : m.natAbs ≤ 1308
      · simp only [hle, ↓reduceIte]
        have heq := knotPos2_eq hle
        have ham0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
        simp only [ham0, ↓reduceIte] at heq
        unfold knotAbsRpowIv
        simp only [hmb, Bool.false_eq_true, ↓reduceIte, heq]
        rfl
      · simp only [hle, ↓reduceIte]
  dsimp only; rw [heq_fn]; exact hb

private lemma knotAbs1Fast_sound (m : ℤ) :
    let iv := knotAbs1Fast m
    let x : ℝ := (m : ℝ) / 2
    let f : ℝ := |x| ^ ((3 : ℝ) - alphaVal)
    let d : ℝ := ((1 : ℝ) / 2) * ((3 : ℝ) - alphaVal) * x * |x| ^ ((1 : ℝ) - alphaVal)
    (iv.1 : ℝ) / opScale ≤ f ∧ f ≤ (iv.2.1 : ℝ) / opScale ∧
      (iv.2.2.1 : ℝ) / opScale ≤ d ∧ d ≤ (iv.2.2.2 : ℝ) / opScale := by
  unfold knotAbs1Fast
  by_cases hm0 : m = 0
  · subst hm0
    have hb := knotAbsRpowIv_sound 0 1
    have hsh : ((1 <<< 1 : Nat) : ℝ) = 2 := by norm_num
    simp only [hsh] at hb
    simpa [knotAbsRpowIv] using hb
  · have hmb : (m == 0) = false := by simp [hm0]
    simp only [hmb, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : 2 * m.natAbs ≤ 1308
    · simp only [hle, ↓reduceIte]
      have hb := knotAbs2Fast_sound (2 * m)
      have h2eq : ((2 * m : ℤ) : ℝ) / 4 = (m : ℝ) / 2 := by push_cast; ring
      have hm2ne : (2 * m == 0) = false := by simp [hm0]
      have habs : (2 * m).natAbs = 2 * m.natAbs := by omega
      by_cases hpos : m > 0
      · have hm2pos : 2 * m > 0 := by omega
        have hfeq : knotAbs2Fast (2 * m) =
            let iv := knotPos2 (2 * m.natAbs)
            ((iv.1 : ℤ), (iv.2.1 : ℤ), (iv.2.2.1 : ℤ), (iv.2.2.2 : ℤ)) := by
          unfold knotAbs2Fast; simp only [hm2ne, Bool.false_eq_true, ↓reduceIte, habs, hle, hm2pos]
        rw [hfeq, h2eq] at hb
        dsimp only at hb ⊢
        simp only [hpos, ↓reduceIte]
        refine ⟨hb.1, hb.2.1, ?_, ?_⟩
        · rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]; linarith [hb.2.2.1]
        · rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]; linarith [hb.2.2.2]
      · have hm2npos : ¬(2 * m > 0) := by omega
        have hfeq : knotAbs2Fast (2 * m) =
            let iv := knotPos2 (2 * m.natAbs)
            ((iv.1 : ℤ), (iv.2.1 : ℤ), -(iv.2.2.2 : ℤ), -(iv.2.2.1 : ℤ)) := by
          unfold knotAbs2Fast; simp only [hm2ne, Bool.false_eq_true, ↓reduceIte, habs, hle, hm2npos]
        rw [hfeq, h2eq] at hb
        dsimp only at hb ⊢
        simp only [hpos, ↓reduceIte]
        refine ⟨hb.1, hb.2.1, ?_, ?_⟩
        · rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, neg_div, mul_div_assoc]
          have h1 := hb.2.2.1; rw [Int.cast_neg, neg_div] at h1; linarith
        · rw [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, neg_div, mul_div_assoc]
          have h2 := hb.2.2.2; rw [Int.cast_neg, neg_div] at h2; linarith
    · simp only [hle, ↓reduceIte]
      have hb := knotAbsRpowIv_sound m 1
      have hsh : ((1 <<< 1 : Nat) : ℝ) = 2 := by norm_num
      simp only [hsh] at hb; exact hb

private lemma huFromPts_sound {c rad : ℝ} (hrad : 0 < rad) (hsign : 0 ≤ c - rad ∨ c + rad ≤ 0)
    {ivm iv0 ivp : ℤ × ℤ × ℤ × ℤ}
    (bm : (ivm.1 : ℝ) / opScale ≤ |c - rad| ^ ((3 : ℝ) - alphaVal) ∧
          |c - rad| ^ ((3 : ℝ) - alphaVal) ≤ (ivm.2.1 : ℝ) / opScale ∧
          (ivm.2.2.1 : ℝ) / opScale ≤ rad * ((3 : ℝ) - alphaVal) * (c - rad) * |c - rad| ^ ((1 : ℝ) - alphaVal))
    (b0 : |c| ^ ((3 : ℝ) - alphaVal) ≤ (iv0.2.1 : ℝ) / opScale ∧
          (iv0.2.2.1 : ℝ) / opScale ≤ rad * ((3 : ℝ) - alphaVal) * c * |c| ^ ((1 : ℝ) - alphaVal) ∧
          rad * ((3 : ℝ) - alphaVal) * c * |c| ^ ((1 : ℝ) - alphaVal) ≤ (iv0.2.2.2 : ℝ) / opScale)
    (bp : (ivp.1 : ℝ) / opScale ≤ |c + rad| ^ ((3 : ℝ) - alphaVal) ∧
          |c + rad| ^ ((3 : ℝ) - alphaVal) ≤ (ivp.2.1 : ℝ) / opScale ∧
          rad * ((3 : ℝ) - alphaVal) * (c + rad) * |c + rad| ^ ((1 : ℝ) - alphaVal) ≤ (ivp.2.2.2 : ℝ) / opScale)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let hu := huFromPts ivm iv0 ivp
    evalCubicInt hu.1 s / (4 * opScale) ≤ |c + rad * s| ^ (3 - alphaVal) ∧
      |c + rad * s| ^ (3 - alphaVal) ≤ evalCubicInt hu.2 s / (4 * opScale) := by
  obtain ⟨hH, hU⟩ := abs_rpow73_hermite_osculating hrad.le hsign hs1 hs2
  dsimp only at hH hU
  rw [show c + rad * -1 = c - rad by ring, show c + rad * 1 = c + rad by ring] at hH hU
  rw [show c + rad * 0 = c by ring] at hU
  have hH_m := hermiteCubic_mono hs1 hs2 bm.1 bm.2.2 bp.1 bp.2.2
  have hU_m := osculatingCubic_mono hs1 hs2 bm.2.1 b0.1 b0.2.1 b0.2.2 bp.2.1
  have hsc : (opScale : ℝ) ≠ 0 := by dsimp [opScale]; positivity
  have hHid : evalCubicInt (huFromPts ivm iv0 ivp).1 s / (4 * opScale) =
      hermiteCubic ((ivm.1 : ℝ) / opScale) ((ivm.2.2.1 : ℝ) / opScale)
        ((ivp.1 : ℝ) / opScale) ((ivp.2.2.2 : ℝ) / opScale) s := by
    dsimp only [huFromPts, evalCubicInt, hermiteCubic]; push_cast; field_simp [hsc]; ring
  have hUid : evalCubicInt (huFromPts ivm iv0 ivp).2 s / (4 * opScale) =
      osculatingCubic ((ivm.2.1 : ℝ) / opScale) ((iv0.2.1 : ℝ) / opScale)
        (((iv0.2.2.1 : ℝ) / opScale + (iv0.2.2.2 : ℝ) / opScale) / 2) ((ivp.2.1 : ℝ) / opScale) s +
      ((iv0.2.2.2 : ℝ) / opScale - (iv0.2.2.1 : ℝ) / opScale) / 2 := by
    dsimp only [huFromPts, evalCubicInt, osculatingCubic]; push_cast; field_simp [hsc]; ring
  exact ⟨hHid ▸ le_trans hH_m hH, hUid ▸ le_trans hU hU_m⟩

lemma knotHUMode_sound (mode : Nat) (i k : ℤ) {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := match mode with
      | 0 => (i : ℝ) + (1 + s) / 2
      | 1 => (i : ℝ) + (1 + s) / 4
      | _ => (i : ℝ) + (3 + s) / 4
    let hu := knotHUMode mode i k
    evalCubicInt hu.1 s / (4 * opScale) ≤ |u - k| ^ (3 - alphaVal) ∧
      |u - k| ^ (3 - alphaVal) ≤ evalCubicInt hu.2 s / (4 * opScale) := by
  set d := i - k
  rcases mode with _ | _ | mode
  · have hbm := knotAbs1Fast_sound (2 * d)
    have hb0 := knotAbs1Fast_sound (2 * d + 1)
    have hbp := knotAbs1Fast_sound (2 * d + 2)
    have hc : (i : ℝ) + (1 + s) / 2 - k = ((2 * d + 1 : ℤ) : ℝ) / 2 + (1 / 2) * s := by
      dsimp [d]; push_cast; ring
    have hsign : 0 ≤ ((2 * d + 1 : ℤ) : ℝ) / 2 - 1 / 2 ∨ ((2 * d + 1 : ℤ) : ℝ) / 2 + 1 / 2 ≤ 0 := by
      rcases le_or_gt (0 : ℤ) d with h | h
      · left
        have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
        push_cast; linarith
      · right
        have hdR : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
        push_cast; linarith
    change evalCubicInt (huFromPts (knotAbs1Fast (2 * d)) (knotAbs1Fast (2 * d + 1)) (knotAbs1Fast (2 * d + 2))).1 s / (4 * opScale) ≤
        |(i : ℝ) + (1 + s) / 2 - k| ^ (3 - alphaVal) ∧
      |(i : ℝ) + (1 + s) / 2 - k| ^ (3 - alphaVal) ≤
        evalCubicInt (huFromPts (knotAbs1Fast (2 * d)) (knotAbs1Fast (2 * d + 1)) (knotAbs1Fast (2 * d + 2))).2 s / (4 * opScale)
    rw [hc]
    refine huFromPts_sound (by norm_num) hsign ?_ ?_ ?_ hs1 hs2
    · rw [show ((2 * d + 1 : ℤ) : ℝ) / 2 - 1 / 2 = ((2 * d : ℤ) : ℝ) / 2 by push_cast; ring]
      exact ⟨hbm.1, hbm.2.1, hbm.2.2.1⟩
    · exact ⟨hb0.2.1, hb0.2.2.1, hb0.2.2.2⟩
    · rw [show ((2 * d + 1 : ℤ) : ℝ) / 2 + 1 / 2 = ((2 * d + 2 : ℤ) : ℝ) / 2 by push_cast; ring]
      exact ⟨hbp.1, hbp.2.1, hbp.2.2.2⟩
  · have hbm := knotAbs2Fast_sound (4 * d)
    have hb0 := knotAbs2Fast_sound (4 * d + 1)
    have hbp := knotAbs2Fast_sound (4 * d + 2)
    have hc : (i : ℝ) + (1 + s) / 4 - k = ((4 * d + 1 : ℤ) : ℝ) / 4 + (1 / 4) * s := by
      dsimp [d]; push_cast; ring
    have hsign : 0 ≤ ((4 * d + 1 : ℤ) : ℝ) / 4 - 1 / 4 ∨ ((4 * d + 1 : ℤ) : ℝ) / 4 + 1 / 4 ≤ 0 := by
      rcases le_or_gt (0 : ℤ) d with h | h
      · left
        have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
        push_cast; linarith
      · right
        have hdR : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
        push_cast; linarith
    change evalCubicInt (huFromPts (knotAbs2Fast (4 * d)) (knotAbs2Fast (4 * d + 1)) (knotAbs2Fast (4 * d + 2))).1 s / (4 * opScale) ≤
        |(i : ℝ) + (1 + s) / 4 - k| ^ (3 - alphaVal) ∧
      |(i : ℝ) + (1 + s) / 4 - k| ^ (3 - alphaVal) ≤
        evalCubicInt (huFromPts (knotAbs2Fast (4 * d)) (knotAbs2Fast (4 * d + 1)) (knotAbs2Fast (4 * d + 2))).2 s / (4 * opScale)
    rw [hc]
    refine huFromPts_sound (by norm_num) hsign ?_ ?_ ?_ hs1 hs2
    · rw [show ((4 * d + 1 : ℤ) : ℝ) / 4 - 1 / 4 = ((4 * d : ℤ) : ℝ) / 4 by push_cast; ring]
      exact ⟨hbm.1, hbm.2.1, hbm.2.2.1⟩
    · exact ⟨hb0.2.1, hb0.2.2.1, hb0.2.2.2⟩
    · rw [show ((4 * d + 1 : ℤ) : ℝ) / 4 + 1 / 4 = ((4 * d + 2 : ℤ) : ℝ) / 4 by push_cast; ring]
      exact ⟨hbp.1, hbp.2.1, hbp.2.2.2⟩
  · have hbm := knotAbs2Fast_sound (4 * d + 2)
    have hb0 := knotAbs2Fast_sound (4 * d + 3)
    have hbp := knotAbs2Fast_sound (4 * d + 4)
    have hc : (i : ℝ) + (3 + s) / 4 - k = ((4 * d + 3 : ℤ) : ℝ) / 4 + (1 / 4) * s := by
      dsimp [d]; push_cast; ring
    have hsign : 0 ≤ ((4 * d + 3 : ℤ) : ℝ) / 4 - 1 / 4 ∨ ((4 * d + 3 : ℤ) : ℝ) / 4 + 1 / 4 ≤ 0 := by
      rcases le_or_gt (0 : ℤ) d with h | h
      · left
        have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
        push_cast; linarith
      · right
        have hdR : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
        push_cast; linarith
    change evalCubicInt (huFromPts (knotAbs2Fast (4 * d + 2)) (knotAbs2Fast (4 * d + 3)) (knotAbs2Fast (4 * d + 4))).1 s / (4 * opScale) ≤
        |(i : ℝ) + (3 + s) / 4 - k| ^ (3 - alphaVal) ∧
      |(i : ℝ) + (3 + s) / 4 - k| ^ (3 - alphaVal) ≤
        evalCubicInt (huFromPts (knotAbs2Fast (4 * d + 2)) (knotAbs2Fast (4 * d + 3)) (knotAbs2Fast (4 * d + 4))).2 s / (4 * opScale)
    rw [hc]
    refine huFromPts_sound (by norm_num) hsign ?_ ?_ ?_ hs1 hs2
    · rw [show ((4 * d + 3 : ℤ) : ℝ) / 4 - 1 / 4 = ((4 * d + 2 : ℤ) : ℝ) / 4 by push_cast; ring]
      exact ⟨hbm.1, hbm.2.1, hbm.2.2.1⟩
    · exact ⟨hb0.2.1, hb0.2.2.1, hb0.2.2.2⟩
    · rw [show ((4 * d + 3 : ℤ) : ℝ) / 4 + 1 / 4 = ((4 * d + 4 : ℤ) : ℝ) / 4 by push_cast; ring]
      exact ⟨hbp.1, hbp.2.1, hbp.2.2.2⟩

lemma evalCubicInt_add (a b : Cubic4) (s : ℝ) :
    evalCubicInt (addCubic a b) s = evalCubicInt a s + evalCubicInt b s := by
  dsimp only [evalCubicInt, addCubic]; push_cast; ring

lemma evalCubicInt_addScaled (acc c : Cubic4) (w : ℤ) (s : ℝ) :
    evalCubicInt (addScaledCubic acc c w) s = evalCubicInt acc s + (w : ℝ) * evalCubicInt c s := by
  dsimp only [evalCubicInt, addScaledCubic]; push_cast; ring

lemma fourthDiffWeight_eq_zero_of_sum_gt {n k : ℤ} (h : 162 < |n| + |k|) :
    fourthDiffWeight n k = 0 := by
  have hz : ∀ c : ℤ, -2 ≤ c → c ≤ 2 → coeffScaled (k + c) n = 0 := fun c hc1 hc2 => by
    refine coeffScaled_eq_zero_of_sum_gt ?_
    have htri : |k| - 2 ≤ |k + c| := by
      have h1 := abs_sub_abs_le_abs_sub k (-c)
      have hca : |-c| ≤ 2 := by rw [abs_neg]; exact abs_le.mpr ⟨hc1, hc2⟩
      rw [sub_neg_eq_add] at h1
      linarith [le_abs_self (|k| - |-c|)]
    dsimp [nSup]; linarith
  have hm2 : coeffScaled (k - 2) n = 0 := by simpa [sub_eq_add_neg] using hz (-2) (by omega) (by omega)
  have hm1 : coeffScaled (k - 1) n = 0 := by simpa [sub_eq_add_neg] using hz (-1) (by omega) (by omega)
  have h0 : coeffScaled k n = 0 := by simpa using hz 0 (by omega) (by omega)
  have hp1 : coeffScaled (k + 1) n = 0 := hz 1 (by omega) (by omega)
  have hp2 : coeffScaled (k + 2) n = 0 := hz 2 (by omega) (by omega)
  simp [fourthDiffWeight, hm2, hm1, h0, hp1, hp2]

end C47aHardyLittlewoodUB

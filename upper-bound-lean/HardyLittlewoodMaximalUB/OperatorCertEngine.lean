module

public import HardyLittlewoodMaximalUB.OperatorCertBase


@[expose] public section

namespace C47aHardyLittlewoodUB

def checkOpInterior (ax : ℤ) (dwx : Nat) (ay : ℤ) (dwy : Nat) (splNet : Net4Iv) : Bool :=
  let dwM := max dwx dwy
  let sX : Nat := 1 <<< (dwM - dwx)
  let sY : Nat := 1 <<< (dwM - dwy)
  let den : Nat := 64 * (1 <<< dwM)
  let x0 : Nat := ax.toNat * sX
  let x1 : Nat := (ax.toNat + 1) * sX
  let y0 : Nat := ay.toNat * sY
  let y1 : Nat := (ay.toNat + 1) * sY
  if !(0 < x0 + y0 && 20 * (x1 + y1) < 33 * den) then false
  else
    let s0Idx := snapRad (x0 + x1 + y0 + y1) (2 * den)
    let d1Idx := snapTail (66 * den - 20 * (x0 + x1 + y0 + y1)) (40 * den)
    let d2Idx := snapTail (66 * den + 20 * (x0 + x1) - 20 * (y0 + y1)) (40 * den)
    let d3Idx := snapTail (66 * den + 20 * (y0 + y1) - 20 * (x0 + x1)) (40 * den)
    if !(s0Idx < radCount && d1Idx < tailCount && d2Idx < tailCount && d3Idx < tailCount) then false
    else
      let rs := radRow s0Idx
      let t1 := tailRow d1Idx
      let t2 := tailRow d2Idx
      let t3 := tailRow d3Idx
      let domOk : Bool := decide (
        (x1 + y1) * rs.den < 2 * rs.num * den ∧
        (33 * den - 20 * (x0 + y0)) * t1.den < 40 * t1.num * den ∧
        20 * y1 < 33 * den + 20 * x0 ∧
        (33 * den + 20 * x1 - 20 * y0) * t2.den < 40 * t2.num * den ∧
        20 * x1 < 33 * den + 20 * y0 ∧
        (33 * den + 20 * y1 - 20 * x0) * t3.den < 40 * t3.num * den)
      if !domOk then false
      else
        let dxD : ℤ := ((128 * (1 <<< dwx) : Nat) : ℤ)
        let dyD : ℤ := ((128 * (1 <<< dwy) : Nat) : ℤ)
        let del0N : ℤ := ((x0 + x1 + y0 + y1 : Nat) : ℤ) * (rs.den : ℤ) - 2 * (rs.num : ℤ) * (den : ℤ)
        let del0D : ℤ := 2 * (den : ℤ) * (rs.den : ℤ)
        let del1N : ℤ := ((66 * den : Nat) : ℤ) * (t1.den : ℤ) -
          20 * ((x0 + x1 + y0 + y1 : Nat) : ℤ) * (t1.den : ℤ) - 40 * (t1.num : ℤ) * (den : ℤ)
        let del1D : ℤ := 40 * (den : ℤ) * (t1.den : ℤ)
        let del2N : ℤ := ((66 * den : Nat) : ℤ) * (t2.den : ℤ) +
          20 * (((x0 + x1 : Nat) : ℤ) - ((y0 + y1 : Nat) : ℤ)) * (t2.den : ℤ) - 40 * (t2.num : ℤ) * (den : ℤ)
        let del2D : ℤ := 40 * (den : ℤ) * (t2.den : ℤ)
        let del3N : ℤ := ((66 * den : Nat) : ℤ) * (t3.den : ℤ) +
          20 * (((y0 + y1 : Nat) : ℤ) - ((x0 + x1 : Nat) : ℤ)) * (t3.den : ℤ) - 40 * (t3.num : ℤ) * (den : ℤ)
        let del3D : ℤ := 40 * (den : ℤ) * (t3.den : ℤ)
        let n1 := addT3Net splNet (rs.v0Lo, rs.v0Hi) (rs.v1Lo, rs.v1Hi) (rs.v2Lo, rs.v2Hi) (rs.v3Lo, rs.v3Hi)
          1 del0N del0D 1 dxD 1 dyD
        let n2 := addT3Net n1 (t1.v0Lo, t1.v0Hi) (t1.v1Lo, t1.v1Hi) (t1.v2Lo, t1.v2Hi) (t1.v3Lo, t1.v3Hi)
          4 del1N del1D (-1) dxD (-1) dyD
        let n3 := addT3Net n2 (t2.v0Lo, t2.v0Hi) (t2.v1Lo, t2.v1Hi) (t2.v2Lo, t2.v2Hi) (t2.v3Lo, t2.v3Hi)
          2 del2N del2D 1 dxD (-1) dyD
        let n4 := addT3Net n3 (t3.v0Lo, t3.v0Hi) (t3.v1Lo, t3.v1Hi) (t3.v2Lo, t3.v2Hi) (t3.v3Lo, t3.v3Hi)
          2 del3N del3D (-1) dxD 1 dyD
        decide (0 ≤ bernCenteredMin9Int n4)

def checkOpNonInterior (ax : ℤ) (dwx : Nat) (ay : ℤ) (dwy : Nat) (splNet : Net4Iv) : Bool :=
  let dwM := max dwx dwy
  let sX : Nat := 1 <<< (dwM - dwx)
  let sY : Nat := 1 <<< (dwM - dwy)
  let den : Nat := 64 * (1 <<< dwM)
  let x0 : Nat := ax.toNat * sX
  let x1 : Nat := (ax.toNat + 1) * sX
  let y0 : Nat := ay.toNat * sY
  let y1 : Nat := (ay.toNat + 1) * sY
  let bmin9 : ℤ := bernCenteredMin9Int splNet
  if 33 * den ≤ 20 * (x0 + y0) then
    if 0 ≤ bmin9 then true
    else
      let g : Nat := if 20 * (x1 + y1) < 34 * den then 512 else 32
      let xuN : Nat := (x1 * g + den - 1) / den
      let yuN : Nat := (y1 * g + den - 1) / den
      let eIdx := lookupExt xuN g yuN g
      if !(eIdx < extCount) then false
      else
        let er := extRow eIdx
        decide (x1 * er.xd ≤ er.xn * den ∧ y1 * er.yd ≤ er.yn * den ∧
          0 ≤ bmin9 + 9 * (er.lb : ℤ))
  else
    let (r1N, r1D) := if 20 * (x1 + y1) ≤ 33 * den then (x1 + y1, den) else (33, 20)
    let sHiIdx := snapRadCeil r1N r1D
    let t1Idx := snapTailCeil (33 * den - 20 * (x0 + y0)) (20 * den)
    let t2Idx := snapTailCeil (33 * den + 20 * x1 - 20 * y0) (20 * den)
    let t3Idx := snapTailCeil (33 * den + 20 * y1 - 20 * x0) (20 * den)
    if !(sHiIdx < radCount && t1Idx < tailCount && t2Idx < tailCount && t3Idx < tailCount) then false
    else
      let rs := radRow sHiIdx
      let t1 := tailRow t1Idx
      let t2 := tailRow t2Idx
      let t3 := tailRow t3Idx
      let antiOk : Bool := decide (
        r1N * rs.den ≤ rs.num * r1D ∧
        (33 * den - 20 * (x0 + y0)) * t1.den ≤ t1.num * (20 * den) ∧
        (33 * den + 20 * x1 - 20 * y0) * t2.den ≤ t2.num * (20 * den) ∧
        (33 * den + 20 * y1 - 20 * x0) * t3.den ≤ t3.num * (20 * den) ∧
        20 * y0 ≤ 33 * den + 20 * x1 ∧
        20 * x0 ≤ 33 * den + 20 * y1)
      if !antiOk then false
      else
        let intLb : ℤ := Int.ediv ((cRadNum : ℤ) * (rs.v0Lo + 4 * t1.v0Lo + 2 * t2.v0Lo + 2 * t3.v0Lo)) (coeffDen : ℤ)
        if 20 * (x1 + y1) ≤ 33 * den then
          decide (0 ≤ bmin9 + 9 * intLb)
        else
          let eIdx := lookupExt x1 den y1 den
          if !(eIdx < extCount) then false
          else
            let er := extRow eIdx
            decide (x1 * er.xd ≤ er.xn * den ∧ y1 * er.yd ≤ er.yn * den ∧
              0 ≤ bmin9 + 9 * min intLb (er.lb : ℤ))

def getRow4 (j0 i0 aNum : ℤ) (dw : Nat) (far0 far1L far1R : Row4) : Row4Iv :=
  if dw == 0 then
    row4IvFromFar j0 i0 aNum 0 0 1 far0
  else
    let Dsh : ℤ := ((1 <<< (dw - 1) : Nat) : ℤ)
    if 2 * (aNum + 1) ≤ (2 * i0 + 1) * ((1 <<< dw : Nat) : ℤ) then
      row4IvFromFar j0 i0 aNum dw (2 * aNum + 1 - (4 * i0 + 1) * Dsh) Dsh far1L
    else
      row4IvFromFar j0 i0 aNum dw (2 * aNum + 1 - (4 * i0 + 3) * Dsh) Dsh far1R

def checkOpBox (i j ax : ℤ) (dwx : Nat) (ay : ℤ) (dwy lvl : Nat)
    (fx0 fx1L fx1R fy0 fy1L fy1R : Row4) : Bool :=
  let vx := getRow4 j i ax dwx fx0 fx1L fx1R
  let vy := getRow4 i j ay dwy fy0 fy1L fy1R
  let splNet := mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vx vy)
  let okFast := checkOpInterior ax dwx ay dwy splNet || checkOpNonInterior ax dwx ay dwy splNet
  if okFast then true
  else if lvl ≥ 8 then
    let vxe := exactRow4Iv j ax dwx
    let vye := exactRow4Iv i ay dwy
    let splExact := mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vxe vye)
    checkOpInterior ax dwx ay dwy splExact
  else false

def checkOpRec (i j : ℤ) (fx0 fx1L fx1R fy0 fy1L fy1R : Row4) :
    Nat → ℤ → Nat → ℤ → Nat → Nat → Bool
  | 0, ax, dwx, ay, dwy, lvl =>
      decide ((ax + 1) * ((1 <<< dwy : Nat) : ℤ) < ay * ((1 <<< dwx : Nat) : ℤ)) ||
        checkOpBox i j ax dwx ay dwy lvl fx0 fx1L fx1R fy0 fy1L fy1R
  | fuel + 1, ax, dwx, ay, dwy, lvl =>
      if (ax + 1) * ((1 <<< dwy : Nat) : ℤ) < ay * ((1 <<< dwx : Nat) : ℤ) then true
      else if checkOpBox i j ax dwx ay dwy lvl fx0 fx1L fx1R fy0 fy1L fy1R then true
      else if dwx ≤ dwy then
        checkOpRec i j fx0 fx1L fx1R fy0 fy1L fy1R fuel (2 * ax) (dwx + 1) ay dwy (lvl + 1) &&
        checkOpRec i j fx0 fx1L fx1R fy0 fy1L fy1R fuel (2 * ax + 1) (dwx + 1) ay dwy (lvl + 1)
      else
        checkOpRec i j fx0 fx1L fx1R fy0 fy1L fy1R fuel ax dwx (2 * ay) (dwy + 1) (lvl + 1) &&
        checkOpRec i j fx0 fx1L fx1R fy0 fy1L fy1R fuel ax dwx (2 * ay + 1) (dwy + 1) (lvl + 1)

def cellLocalZero (i j : ℤ) : Bool :=
  allRange (fun m => allRange (fun n =>
    decide (coeffScaled (i + (m : ℤ) - 1) (j + (n : ℤ) - 1) = 0)) 3 0 4) 3 0 4

def checkOpCell (i j : Nat) : Bool :=
  let iZ : ℤ := (i : ℤ); let jZ : ℤ := (j : ℤ)
  if 33 * 64 ≤ 20 * (i + j) && cellLocalZero iZ jZ then true
  else
    let fx0 := farRow4 jZ iZ 0
    let fy0 := farRow4 iZ jZ 0
    if checkOpBox iZ jZ iZ 0 jZ 0 0 fx0 fx0 fx0 fy0 fy0 fy0 then true
    else
      let fx1L := farRow4 jZ iZ 1
      let fx1R := farRow4 jZ iZ 2
      let fy1L := farRow4 iZ jZ 1
      let fy1R := farRow4 iZ jZ 2
      checkOpRec iZ jZ fx0 fx1L fx1R fy0 fy1L fy1R 11 (2 * iZ) 1 jZ 0 1 &&
      checkOpRec iZ jZ fx0 fx1L fx1R fy0 fy1L fy1R 11 (2 * iZ + 1) 1 jZ 0 1

end C47aHardyLittlewoodUB

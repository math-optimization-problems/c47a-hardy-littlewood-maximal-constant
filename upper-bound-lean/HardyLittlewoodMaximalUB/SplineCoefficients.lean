module

public import HardyLittlewoodMaximalUB.SplineDataA
public import HardyLittlewoodMaximalUB.SplineDataB
public import HardyLittlewoodMaximalUB.MaximalDefs


@[expose] public section

namespace C47aHardyLittlewoodUB

def coeffDen : Nat := 100000000
def cRadNum : Nat := 180922129
def nSup : Nat := 132
def hInv : Nat := 64
def rNum : Nat := 33
def rDen : Nat := 20
def alphaNum : Nat := 47
def alphaDen : Nat := 40
def boundNum : Nat := 3589013
def boundDen : Nat := 1000000

def getBlock (b idx : Nat) : Int :=
  if b < 9 then
    if b < 4 then
      if b < 2 then (if b == 0 then aB_0.get idx else aB_1.get idx)
      else (if b == 2 then aB_2.get idx else aB_3.get idx)
    else if b < 6 then (if b == 4 then aB_4.get idx else aB_5.get idx)
    else if b == 6 then aB_6.get idx
    else if b == 7 then aB_7.get idx
    else aB_8.get idx
  else if b < 13 then
    if b < 11 then (if b == 9 then aB_9.get idx else aB_10.get idx)
    else (if b == 11 then aB_11.get idx else aB_12.get idx)
  else if b < 15 then (if b == 13 then aB_13.get idx else aB_14.get idx)
  else if b == 15 then aB_15.get idx
  else if b == 16 then aB_16.get idx
  else aB_17.get idx

def coeffScaled (m n : Int) : Int :=
  let am := m.natAbs
  let an := n.natAbs
  let i := max am an
  let j := min am an
  if i + j ≤ nSup then
    let flat := j * (134 - j) + (i - j)
    getBlock (flat / 256) (flat % 256)
  else 0

def d4Mult (i j : Nat) : Int :=
  if i == 0 && j == 0 then 1
  else if j == 0 || i == j then 4
  else 8

def sumRange (f : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, lo, len =>
      if len == 0 then 0
      else if len == 1 then f lo
      else
        let half := len / 2
        sumRange f fuel lo half + sumRange f fuel (lo + half) (len - half)

def sumCanonWeighted : Int :=
  sumRange (fun j =>
    sumRange (fun i =>
      let flat := j * (134 - j) + (i - j)
      let v := getBlock (flat / 256) (flat % 256)
      d4Mult i j * v) 10 j (133 - 2 * j)) 9 0 67

theorem sumCanonWeighted_eq : sumCanonWeighted = -250611031869 := by decide

def fourthDiffWeight (n d : Int) : Int :=
  coeffScaled (d - 2) n - 4 * coeffScaled (d - 1) n + 6 * coeffScaled d n
    - 4 * coeffScaled (d + 1) n + coeffScaled (d + 2) n

end C47aHardyLittlewoodUB

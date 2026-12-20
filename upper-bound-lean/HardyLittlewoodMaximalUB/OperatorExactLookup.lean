module

public import HardyLittlewoodMaximalUB.OperatorExactTable0
public import HardyLittlewoodMaximalUB.OperatorExactTable1
public import HardyLittlewoodMaximalUB.OperatorExactTable2
public import HardyLittlewoodMaximalUB.OperatorExactTable3
public import HardyLittlewoodMaximalUB.OperatorExactTable4
public import HardyLittlewoodMaximalUB.OperatorExactTable5
public import HardyLittlewoodMaximalUB.OperatorExactTable6
public import HardyLittlewoodMaximalUB.OperatorExactTable7


@[expose] public section

namespace C47aHardyLittlewoodUB

def orOpt (a b : Option Cubic4) : Option Cubic4 :=
  match a with
  | some v => some v
  | none => b

private lemma orOpt_sound {a b : Option Cubic4} {x c : Cubic4}
    (ha : ∀ v, a = some v → x = v) (hb : ∀ v, b = some v → x = v)
    (h : orOpt a b = some c) : x = c := by
  unfold orOpt at h
  cases ha' : a with
  | some v => rw [ha'] at h; cases h; exact ha c ha'
  | none => rw [ha'] at h; exact hb c h

def lookupExact (n aNum : ℤ) (dw : Nat) : Option Cubic4 :=
  orOpt (lookupExactS0 n aNum dw)
    (orOpt (lookupExactS1 n aNum dw)
      (orOpt (lookupExactS2 n aNum dw)
        (orOpt (lookupExactS3 n aNum dw)
          (orOpt (lookupExactS4 n aNum dw)
            (orOpt (lookupExactS5 n aNum dw)
              (orOpt (lookupExactS6 n aNum dw)
                (lookupExactS7 n aNum dw)))))))

lemma lookupExact_sound {n aNum : ℤ} {dw : Nat} {c : Cubic4}
    (h : lookupExact n aNum dw = some c) : exactConv n aNum dw = c := by
  unfold lookupExact at h
  exact orOpt_sound (fun _ => lookupExactS0_sound) (fun _ h1 =>
    orOpt_sound (fun _ => lookupExactS1_sound) (fun _ h2 =>
      orOpt_sound (fun _ => lookupExactS2_sound) (fun _ h3 =>
        orOpt_sound (fun _ => lookupExactS3_sound) (fun _ h4 =>
          orOpt_sound (fun _ => lookupExactS4_sound) (fun _ h5 =>
            orOpt_sound (fun _ => lookupExactS5_sound) (fun _ h6 =>
              orOpt_sound (fun _ => lookupExactS6_sound) (fun _ => lookupExactS7_sound) h6) h5) h4) h3) h2) h1) h

def exactConvFast (n aNum : ℤ) (dw : Nat) : Cubic4 :=
  match lookupExact n aNum dw with
  | some c => c
  | none => exactConv n aNum dw

lemma exactConvFast_eq (n aNum : ℤ) (dw : Nat) :
    exactConvFast n aNum dw = exactConv n aNum dw := by
  unfold exactConvFast
  cases h : lookupExact n aNum dw with
  | some c => exact (lookupExact_sound h).symm
  | none => rfl

def exactRow4IvFast (j0 aNum : ℤ) (dw : Nat) : Row4Iv :=
  let mk (n : ℤ) := let c := exactConvFast n aNum dw; divCoeffDenIv c c
  (mk (j0 - 1), mk j0, mk (j0 + 1), mk (j0 + 2))

lemma exactRow4IvFast_eq (j0 aNum : ℤ) (dw : Nat) :
    exactRow4IvFast j0 aNum dw = exactRow4Iv j0 aNum dw := by
  unfold exactRow4IvFast exactRow4Iv
  dsimp only
  simp only [exactConvFast_eq]

lemma exactRow4IvFast_valid (j0 aNum : ℤ) (dw : Nat) :
    Row4Valid j0 aNum dw (exactRow4IvFast j0 aNum dw) := by
  rw [exactRow4IvFast_eq]
  exact exactRow4Iv_valid j0 aNum dw

end C47aHardyLittlewoodUB

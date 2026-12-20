module

public import HardyLittlewoodMaximalUB.MaximalDefs
public import HardyLittlewoodMaximalUB.BalayageLimit
public import HardyLittlewoodMaximalUB.MassCert
public import HardyLittlewoodMaximalUB.OperatorCert


@[expose] public section

open C47aHardyLittlewoodUB

theorem solution : C47aHardyLittlewoodUB.TargetStatement := by
  have hconst : IsWeakType11Const ((3588453 : ℝ) / 1000000) :=
    weakType11_of_kCand_certs kCand_cert_C1 kCand_cert_C2 kCand_cert_C3 kCand_cert_C4
  have hbdd : BddBelow {c : ℝ | IsWeakType11Const c} := ⟨0, fun _ hc => hc.1⟩
  exact ⟨hconst, csInf_le hbdd hconst⟩

module

public import HardyLittlewoodMaximal.WitnessAtlas0
public import HardyLittlewoodMaximal.WitnessAtlas1
public import HardyLittlewoodMaximal.WitnessAtlas2
public import HardyLittlewoodMaximal.WitnessAtlas3
public import HardyLittlewoodMaximal.WitnessAtlas4
public import HardyLittlewoodMaximal.WitnessAtlas5


@[expose] public section

namespace C47aHardyLittlewood.Cert

def witAtlas : WitAtlas := ⟨wsuper_0, wsuper_1, wsuper_2, wsuper_3, wsuper_4, wsuper_5, wsuper_6, wsuper_7, wsuper_8, wsuper_9, wsuper_10⟩

theorem witAtlas_ok : witAtlas.allOk atomGrid = true := by
  simp only [witAtlas, WitAtlas.allOk, wsuper_0_ok, wsuper_1_ok, wsuper_2_ok, wsuper_3_ok, wsuper_4_ok, wsuper_5_ok, wsuper_6_ok, wsuper_7_ok, wsuper_8_ok, wsuper_9_ok, wsuper_10_ok, Bool.and_true]

end C47aHardyLittlewood.Cert

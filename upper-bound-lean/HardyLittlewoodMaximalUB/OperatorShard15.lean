module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard15_c0 :
    allRange checkOpFlatPlan 7 4148 55 = true := by decide +kernel

private theorem opShard15_c1 :
    allRange checkOpFlatPlan 7 4203 55 = true := by decide +kernel

private theorem opShard15_c2 :
    allRange checkOpFlatPlan 7 4258 55 = true := by decide +kernel

private theorem opShard15_c3 :
    allRange checkOpFlatPlan 7 4313 55 = true := by decide +kernel

private theorem opShard15_c4 :
    allRange checkOpFlatPlan 7 4368 54 = true := by decide +kernel

private theorem opShard15_c5 :
    allRange checkOpFlatPlan 7 4422 54 = true := by decide +kernel

private theorem opShard15_c6 :
    allRange checkOpFlatPlan 7 4476 54 = true := by decide +kernel

private theorem opShard15_c7 :
    allRange checkOpFlatPlan 7 4530 54 = true := by decide +kernel

private theorem opShard15_c8 :
    allRange checkOpFlatPlan 7 4584 54 = true := by decide +kernel

private theorem opShard15_c9 :
    allRange checkOpFlatPlan 7 4638 54 = true := by decide +kernel

theorem opShard15_valid (idx : Nat) (hlo : 4148 ≤ idx) (hhi : idx < 4692) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 4203
  · exact allRange_spec checkOpFlatPlan 6 4148 55 (by norm_num) opShard15_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 4258
    · exact allRange_spec checkOpFlatPlan 6 4203 55 (by norm_num) opShard15_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 4313
      · exact allRange_spec checkOpFlatPlan 6 4258 55 (by norm_num) opShard15_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 4368
        · exact allRange_spec checkOpFlatPlan 6 4313 55 (by norm_num) opShard15_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 4422
          · exact allRange_spec checkOpFlatPlan 6 4368 54 (by norm_num) opShard15_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 4476
            · exact allRange_spec checkOpFlatPlan 6 4422 54 (by norm_num) opShard15_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 4530
              · exact allRange_spec checkOpFlatPlan 6 4476 54 (by norm_num) opShard15_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 4584
                · exact allRange_spec checkOpFlatPlan 6 4530 54 (by norm_num) opShard15_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 4638
                  · exact allRange_spec checkOpFlatPlan 6 4584 54 (by norm_num) opShard15_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 4638 54 (by norm_num) opShard15_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

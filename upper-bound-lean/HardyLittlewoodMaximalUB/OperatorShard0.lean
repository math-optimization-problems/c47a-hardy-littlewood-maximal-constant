module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard0_c0 :
    allRange checkOpFlatPlan 3 0 4 = true := by decide +kernel

private theorem opShard0_c1 :
    allRange checkOpFlatPlan 3 4 4 = true := by decide +kernel

private theorem opShard0_c2 :
    allRange checkOpFlatPlan 3 8 4 = true := by decide +kernel

private theorem opShard0_c3 :
    allRange checkOpFlatPlan 3 12 4 = true := by decide +kernel

private theorem opShard0_c4 :
    allRange checkOpFlatPlan 3 16 4 = true := by decide +kernel

private theorem opShard0_c5 :
    allRange checkOpFlatPlan 3 20 4 = true := by decide +kernel

private theorem opShard0_c6 :
    allRange checkOpFlatPlan 3 24 4 = true := by decide +kernel

private theorem opShard0_c7 :
    allRange checkOpFlatPlan 3 28 3 = true := by decide +kernel

private theorem opShard0_c8 :
    allRange checkOpFlatPlan 3 31 3 = true := by decide +kernel

private theorem opShard0_c9 :
    allRange checkOpFlatPlan 3 34 3 = true := by decide +kernel

theorem opShard0_valid (idx : Nat) (hlo : 0 ≤ idx) (hhi : idx < 37) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 4
  · exact allRange_spec checkOpFlatPlan 2 0 4 (by norm_num) opShard0_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 8
    · exact allRange_spec checkOpFlatPlan 2 4 4 (by norm_num) opShard0_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 12
      · exact allRange_spec checkOpFlatPlan 2 8 4 (by norm_num) opShard0_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 16
        · exact allRange_spec checkOpFlatPlan 2 12 4 (by norm_num) opShard0_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 20
          · exact allRange_spec checkOpFlatPlan 2 16 4 (by norm_num) opShard0_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 24
            · exact allRange_spec checkOpFlatPlan 2 20 4 (by norm_num) opShard0_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 28
              · exact allRange_spec checkOpFlatPlan 2 24 4 (by norm_num) opShard0_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 31
                · exact allRange_spec checkOpFlatPlan 2 28 3 (by norm_num) opShard0_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 34
                  · exact allRange_spec checkOpFlatPlan 2 31 3 (by norm_num) opShard0_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 2 34 3 (by norm_num) opShard0_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

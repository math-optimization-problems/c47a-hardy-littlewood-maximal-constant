module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard1_c0 :
    allRange checkOpFlatPlan 3 37 3 = true := by decide +kernel

private theorem opShard1_c1 :
    allRange checkOpFlatPlan 3 40 3 = true := by decide +kernel

private theorem opShard1_c2 :
    allRange checkOpFlatPlan 3 43 3 = true := by decide +kernel

private theorem opShard1_c3 :
    allRange checkOpFlatPlan 3 46 3 = true := by decide +kernel

private theorem opShard1_c4 :
    allRange checkOpFlatPlan 2 49 2 = true := by decide +kernel

private theorem opShard1_c5 :
    allRange checkOpFlatPlan 2 51 2 = true := by decide +kernel

private theorem opShard1_c6 :
    allRange checkOpFlatPlan 2 53 2 = true := by decide +kernel

private theorem opShard1_c7 :
    allRange checkOpFlatPlan 2 55 2 = true := by decide +kernel

private theorem opShard1_c8 :
    allRange checkOpFlatPlan 2 57 2 = true := by decide +kernel

private theorem opShard1_c9 :
    allRange checkOpFlatPlan 2 59 2 = true := by decide +kernel

theorem opShard1_valid (idx : Nat) (hlo : 37 ≤ idx) (hhi : idx < 61) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 40
  · exact allRange_spec checkOpFlatPlan 2 37 3 (by norm_num) opShard1_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 43
    · exact allRange_spec checkOpFlatPlan 2 40 3 (by norm_num) opShard1_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 46
      · exact allRange_spec checkOpFlatPlan 2 43 3 (by norm_num) opShard1_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 49
        · exact allRange_spec checkOpFlatPlan 2 46 3 (by norm_num) opShard1_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 51
          · exact allRange_spec checkOpFlatPlan 1 49 2 (by norm_num) opShard1_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 53
            · exact allRange_spec checkOpFlatPlan 1 51 2 (by norm_num) opShard1_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 55
              · exact allRange_spec checkOpFlatPlan 1 53 2 (by norm_num) opShard1_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 57
                · exact allRange_spec checkOpFlatPlan 1 55 2 (by norm_num) opShard1_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 59
                  · exact allRange_spec checkOpFlatPlan 1 57 2 (by norm_num) opShard1_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 1 59 2 (by norm_num) opShard1_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard2_c0 :
    allRange checkOpFlatPlan 5 61 16 = true := by decide +kernel

private theorem opShard2_c1 :
    allRange checkOpFlatPlan 5 77 16 = true := by decide +kernel

private theorem opShard2_c2 :
    allRange checkOpFlatPlan 5 93 16 = true := by decide +kernel

private theorem opShard2_c3 :
    allRange checkOpFlatPlan 5 109 15 = true := by decide +kernel

private theorem opShard2_c4 :
    allRange checkOpFlatPlan 5 124 15 = true := by decide +kernel

private theorem opShard2_c5 :
    allRange checkOpFlatPlan 5 139 15 = true := by decide +kernel

private theorem opShard2_c6 :
    allRange checkOpFlatPlan 5 154 15 = true := by decide +kernel

private theorem opShard2_c7 :
    allRange checkOpFlatPlan 5 169 15 = true := by decide +kernel

private theorem opShard2_c8 :
    allRange checkOpFlatPlan 5 184 15 = true := by decide +kernel

private theorem opShard2_c9 :
    allRange checkOpFlatPlan 5 199 15 = true := by decide +kernel

theorem opShard2_valid (idx : Nat) (hlo : 61 ≤ idx) (hhi : idx < 214) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 77
  · exact allRange_spec checkOpFlatPlan 4 61 16 (by norm_num) opShard2_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 93
    · exact allRange_spec checkOpFlatPlan 4 77 16 (by norm_num) opShard2_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 109
      · exact allRange_spec checkOpFlatPlan 4 93 16 (by norm_num) opShard2_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 124
        · exact allRange_spec checkOpFlatPlan 4 109 15 (by norm_num) opShard2_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 139
          · exact allRange_spec checkOpFlatPlan 4 124 15 (by norm_num) opShard2_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 154
            · exact allRange_spec checkOpFlatPlan 4 139 15 (by norm_num) opShard2_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 169
              · exact allRange_spec checkOpFlatPlan 4 154 15 (by norm_num) opShard2_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 184
                · exact allRange_spec checkOpFlatPlan 4 169 15 (by norm_num) opShard2_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 199
                  · exact allRange_spec checkOpFlatPlan 4 184 15 (by norm_num) opShard2_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 4 199 15 (by norm_num) opShard2_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

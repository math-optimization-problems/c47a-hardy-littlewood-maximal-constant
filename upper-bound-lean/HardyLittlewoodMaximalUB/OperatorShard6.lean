module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard6_c0 :
    allRange checkOpFlatPlan 5 1050 12 = true := by decide +kernel

private theorem opShard6_c1 :
    allRange checkOpFlatPlan 5 1062 12 = true := by decide +kernel

private theorem opShard6_c2 :
    allRange checkOpFlatPlan 5 1074 12 = true := by decide +kernel

private theorem opShard6_c3 :
    allRange checkOpFlatPlan 5 1086 12 = true := by decide +kernel

private theorem opShard6_c4 :
    allRange checkOpFlatPlan 5 1098 12 = true := by decide +kernel

private theorem opShard6_c5 :
    allRange checkOpFlatPlan 5 1110 12 = true := by decide +kernel

private theorem opShard6_c6 :
    allRange checkOpFlatPlan 5 1122 12 = true := by decide +kernel

private theorem opShard6_c7 :
    allRange checkOpFlatPlan 5 1134 11 = true := by decide +kernel

private theorem opShard6_c8 :
    allRange checkOpFlatPlan 5 1145 11 = true := by decide +kernel

private theorem opShard6_c9 :
    allRange checkOpFlatPlan 5 1156 11 = true := by decide +kernel

theorem opShard6_valid (idx : Nat) (hlo : 1050 ≤ idx) (hhi : idx < 1167) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 1062
  · exact allRange_spec checkOpFlatPlan 4 1050 12 (by norm_num) opShard6_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 1074
    · exact allRange_spec checkOpFlatPlan 4 1062 12 (by norm_num) opShard6_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 1086
      · exact allRange_spec checkOpFlatPlan 4 1074 12 (by norm_num) opShard6_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 1098
        · exact allRange_spec checkOpFlatPlan 4 1086 12 (by norm_num) opShard6_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 1110
          · exact allRange_spec checkOpFlatPlan 4 1098 12 (by norm_num) opShard6_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 1122
            · exact allRange_spec checkOpFlatPlan 4 1110 12 (by norm_num) opShard6_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 1134
              · exact allRange_spec checkOpFlatPlan 4 1122 12 (by norm_num) opShard6_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 1145
                · exact allRange_spec checkOpFlatPlan 4 1134 11 (by norm_num) opShard6_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 1156
                  · exact allRange_spec checkOpFlatPlan 4 1145 11 (by norm_num) opShard6_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 4 1156 11 (by norm_num) opShard6_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

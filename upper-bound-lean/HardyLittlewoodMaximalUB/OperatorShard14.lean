module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard14_c0 :
    allRange checkOpFlatPlan 6 3940 21 = true := by decide +kernel

private theorem opShard14_c1 :
    allRange checkOpFlatPlan 6 3961 21 = true := by decide +kernel

private theorem opShard14_c2 :
    allRange checkOpFlatPlan 6 3982 21 = true := by decide +kernel

private theorem opShard14_c3 :
    allRange checkOpFlatPlan 6 4003 21 = true := by decide +kernel

private theorem opShard14_c4 :
    allRange checkOpFlatPlan 6 4024 21 = true := by decide +kernel

private theorem opShard14_c5 :
    allRange checkOpFlatPlan 6 4045 21 = true := by decide +kernel

private theorem opShard14_c6 :
    allRange checkOpFlatPlan 6 4066 21 = true := by decide +kernel

private theorem opShard14_c7 :
    allRange checkOpFlatPlan 6 4087 21 = true := by decide +kernel

private theorem opShard14_c8 :
    allRange checkOpFlatPlan 6 4108 20 = true := by decide +kernel

private theorem opShard14_c9 :
    allRange checkOpFlatPlan 6 4128 20 = true := by decide +kernel

theorem opShard14_valid (idx : Nat) (hlo : 3940 ≤ idx) (hhi : idx < 4148) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 3961
  · exact allRange_spec checkOpFlatPlan 5 3940 21 (by norm_num) opShard14_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 3982
    · exact allRange_spec checkOpFlatPlan 5 3961 21 (by norm_num) opShard14_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 4003
      · exact allRange_spec checkOpFlatPlan 5 3982 21 (by norm_num) opShard14_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 4024
        · exact allRange_spec checkOpFlatPlan 5 4003 21 (by norm_num) opShard14_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 4045
          · exact allRange_spec checkOpFlatPlan 5 4024 21 (by norm_num) opShard14_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 4066
            · exact allRange_spec checkOpFlatPlan 5 4045 21 (by norm_num) opShard14_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 4087
              · exact allRange_spec checkOpFlatPlan 5 4066 21 (by norm_num) opShard14_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 4108
                · exact allRange_spec checkOpFlatPlan 5 4087 21 (by norm_num) opShard14_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 4128
                  · exact allRange_spec checkOpFlatPlan 5 4108 20 (by norm_num) opShard14_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 5 4128 20 (by norm_num) opShard14_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

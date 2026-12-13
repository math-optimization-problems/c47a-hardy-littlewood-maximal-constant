module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard13_c0 :
    allRange checkOpFlatPlan 6 3706 24 = true := by decide +kernel

private theorem opShard13_c1 :
    allRange checkOpFlatPlan 6 3730 24 = true := by decide +kernel

private theorem opShard13_c2 :
    allRange checkOpFlatPlan 6 3754 24 = true := by decide +kernel

private theorem opShard13_c3 :
    allRange checkOpFlatPlan 6 3778 24 = true := by decide +kernel

private theorem opShard13_c4 :
    allRange checkOpFlatPlan 6 3802 23 = true := by decide +kernel

private theorem opShard13_c5 :
    allRange checkOpFlatPlan 6 3825 23 = true := by decide +kernel

private theorem opShard13_c6 :
    allRange checkOpFlatPlan 6 3848 23 = true := by decide +kernel

private theorem opShard13_c7 :
    allRange checkOpFlatPlan 6 3871 23 = true := by decide +kernel

private theorem opShard13_c8 :
    allRange checkOpFlatPlan 6 3894 23 = true := by decide +kernel

private theorem opShard13_c9 :
    allRange checkOpFlatPlan 6 3917 23 = true := by decide +kernel

theorem opShard13_valid (idx : Nat) (hlo : 3706 ≤ idx) (hhi : idx < 3940) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 3730
  · exact allRange_spec checkOpFlatPlan 5 3706 24 (by norm_num) opShard13_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 3754
    · exact allRange_spec checkOpFlatPlan 5 3730 24 (by norm_num) opShard13_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 3778
      · exact allRange_spec checkOpFlatPlan 5 3754 24 (by norm_num) opShard13_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 3802
        · exact allRange_spec checkOpFlatPlan 5 3778 24 (by norm_num) opShard13_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 3825
          · exact allRange_spec checkOpFlatPlan 5 3802 23 (by norm_num) opShard13_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 3848
            · exact allRange_spec checkOpFlatPlan 5 3825 23 (by norm_num) opShard13_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 3871
              · exact allRange_spec checkOpFlatPlan 5 3848 23 (by norm_num) opShard13_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 3894
                · exact allRange_spec checkOpFlatPlan 5 3871 23 (by norm_num) opShard13_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 3917
                  · exact allRange_spec checkOpFlatPlan 5 3894 23 (by norm_num) opShard13_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 5 3917 23 (by norm_num) opShard13_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

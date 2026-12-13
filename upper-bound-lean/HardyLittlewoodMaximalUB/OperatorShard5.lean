module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard5_c0 :
    allRange checkOpFlatPlan 6 754 30 = true := by decide +kernel

private theorem opShard5_c1 :
    allRange checkOpFlatPlan 6 784 30 = true := by decide +kernel

private theorem opShard5_c2 :
    allRange checkOpFlatPlan 6 814 30 = true := by decide +kernel

private theorem opShard5_c3 :
    allRange checkOpFlatPlan 6 844 30 = true := by decide +kernel

private theorem opShard5_c4 :
    allRange checkOpFlatPlan 6 874 30 = true := by decide +kernel

private theorem opShard5_c5 :
    allRange checkOpFlatPlan 6 904 30 = true := by decide +kernel

private theorem opShard5_c6 :
    allRange checkOpFlatPlan 6 934 29 = true := by decide +kernel

private theorem opShard5_c7 :
    allRange checkOpFlatPlan 6 963 29 = true := by decide +kernel

private theorem opShard5_c8 :
    allRange checkOpFlatPlan 6 992 29 = true := by decide +kernel

private theorem opShard5_c9 :
    allRange checkOpFlatPlan 6 1021 29 = true := by decide +kernel

theorem opShard5_valid (idx : Nat) (hlo : 754 ≤ idx) (hhi : idx < 1050) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 784
  · exact allRange_spec checkOpFlatPlan 5 754 30 (by norm_num) opShard5_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 814
    · exact allRange_spec checkOpFlatPlan 5 784 30 (by norm_num) opShard5_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 844
      · exact allRange_spec checkOpFlatPlan 5 814 30 (by norm_num) opShard5_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 874
        · exact allRange_spec checkOpFlatPlan 5 844 30 (by norm_num) opShard5_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 904
          · exact allRange_spec checkOpFlatPlan 5 874 30 (by norm_num) opShard5_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 934
            · exact allRange_spec checkOpFlatPlan 5 904 30 (by norm_num) opShard5_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 963
              · exact allRange_spec checkOpFlatPlan 5 934 29 (by norm_num) opShard5_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 992
                · exact allRange_spec checkOpFlatPlan 5 963 29 (by norm_num) opShard5_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 1021
                  · exact allRange_spec checkOpFlatPlan 5 992 29 (by norm_num) opShard5_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 5 1021 29 (by norm_num) opShard5_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

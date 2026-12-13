module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard11_c0 :
    allRange checkOpFlatPlan 7 2894 42 = true := by decide +kernel

private theorem opShard11_c1 :
    allRange checkOpFlatPlan 7 2936 42 = true := by decide +kernel

private theorem opShard11_c2 :
    allRange checkOpFlatPlan 7 2978 42 = true := by decide +kernel

private theorem opShard11_c3 :
    allRange checkOpFlatPlan 7 3020 42 = true := by decide +kernel

private theorem opShard11_c4 :
    allRange checkOpFlatPlan 7 3062 42 = true := by decide +kernel

private theorem opShard11_c5 :
    allRange checkOpFlatPlan 7 3104 42 = true := by decide +kernel

private theorem opShard11_c6 :
    allRange checkOpFlatPlan 7 3146 42 = true := by decide +kernel

private theorem opShard11_c7 :
    allRange checkOpFlatPlan 7 3188 42 = true := by decide +kernel

private theorem opShard11_c8 :
    allRange checkOpFlatPlan 7 3230 41 = true := by decide +kernel

private theorem opShard11_c9 :
    allRange checkOpFlatPlan 7 3271 41 = true := by decide +kernel

theorem opShard11_valid (idx : Nat) (hlo : 2894 ≤ idx) (hhi : idx < 3312) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 2936
  · exact allRange_spec checkOpFlatPlan 6 2894 42 (by norm_num) opShard11_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 2978
    · exact allRange_spec checkOpFlatPlan 6 2936 42 (by norm_num) opShard11_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 3020
      · exact allRange_spec checkOpFlatPlan 6 2978 42 (by norm_num) opShard11_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 3062
        · exact allRange_spec checkOpFlatPlan 6 3020 42 (by norm_num) opShard11_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 3104
          · exact allRange_spec checkOpFlatPlan 6 3062 42 (by norm_num) opShard11_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 3146
            · exact allRange_spec checkOpFlatPlan 6 3104 42 (by norm_num) opShard11_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 3188
              · exact allRange_spec checkOpFlatPlan 6 3146 42 (by norm_num) opShard11_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 3230
                · exact allRange_spec checkOpFlatPlan 6 3188 42 (by norm_num) opShard11_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 3271
                  · exact allRange_spec checkOpFlatPlan 6 3230 41 (by norm_num) opShard11_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 3271 41 (by norm_num) opShard11_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

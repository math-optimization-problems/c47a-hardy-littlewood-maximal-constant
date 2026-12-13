module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard3_c0 :
    allRange checkOpFlatPlan 6 214 25 = true := by decide +kernel

private theorem opShard3_c1 :
    allRange checkOpFlatPlan 6 239 25 = true := by decide +kernel

private theorem opShard3_c2 :
    allRange checkOpFlatPlan 6 264 25 = true := by decide +kernel

private theorem opShard3_c3 :
    allRange checkOpFlatPlan 6 289 25 = true := by decide +kernel

private theorem opShard3_c4 :
    allRange checkOpFlatPlan 6 314 25 = true := by decide +kernel

private theorem opShard3_c5 :
    allRange checkOpFlatPlan 6 339 25 = true := by decide +kernel

private theorem opShard3_c6 :
    allRange checkOpFlatPlan 6 364 25 = true := by decide +kernel

private theorem opShard3_c7 :
    allRange checkOpFlatPlan 6 389 25 = true := by decide +kernel

private theorem opShard3_c8 :
    allRange checkOpFlatPlan 6 414 24 = true := by decide +kernel

private theorem opShard3_c9 :
    allRange checkOpFlatPlan 6 438 24 = true := by decide +kernel

theorem opShard3_valid (idx : Nat) (hlo : 214 ≤ idx) (hhi : idx < 462) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 239
  · exact allRange_spec checkOpFlatPlan 5 214 25 (by norm_num) opShard3_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 264
    · exact allRange_spec checkOpFlatPlan 5 239 25 (by norm_num) opShard3_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 289
      · exact allRange_spec checkOpFlatPlan 5 264 25 (by norm_num) opShard3_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 314
        · exact allRange_spec checkOpFlatPlan 5 289 25 (by norm_num) opShard3_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 339
          · exact allRange_spec checkOpFlatPlan 5 314 25 (by norm_num) opShard3_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 364
            · exact allRange_spec checkOpFlatPlan 5 339 25 (by norm_num) opShard3_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 389
              · exact allRange_spec checkOpFlatPlan 5 364 25 (by norm_num) opShard3_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 414
                · exact allRange_spec checkOpFlatPlan 5 389 25 (by norm_num) opShard3_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 438
                  · exact allRange_spec checkOpFlatPlan 5 414 24 (by norm_num) opShard3_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 5 438 24 (by norm_num) opShard3_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

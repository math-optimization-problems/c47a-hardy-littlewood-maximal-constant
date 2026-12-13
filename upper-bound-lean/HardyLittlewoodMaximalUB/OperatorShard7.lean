module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard7_c0 :
    allRange checkOpFlatPlan 7 1167 41 = true := by decide +kernel

private theorem opShard7_c1 :
    allRange checkOpFlatPlan 7 1208 41 = true := by decide +kernel

private theorem opShard7_c2 :
    allRange checkOpFlatPlan 7 1249 41 = true := by decide +kernel

private theorem opShard7_c3 :
    allRange checkOpFlatPlan 7 1290 41 = true := by decide +kernel

private theorem opShard7_c4 :
    allRange checkOpFlatPlan 7 1331 41 = true := by decide +kernel

private theorem opShard7_c5 :
    allRange checkOpFlatPlan 7 1372 41 = true := by decide +kernel

private theorem opShard7_c6 :
    allRange checkOpFlatPlan 7 1413 41 = true := by decide +kernel

private theorem opShard7_c7 :
    allRange checkOpFlatPlan 7 1454 41 = true := by decide +kernel

private theorem opShard7_c8 :
    allRange checkOpFlatPlan 7 1495 41 = true := by decide +kernel

private theorem opShard7_c9 :
    allRange checkOpFlatPlan 7 1536 41 = true := by decide +kernel

theorem opShard7_valid (idx : Nat) (hlo : 1167 ≤ idx) (hhi : idx < 1577) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 1208
  · exact allRange_spec checkOpFlatPlan 6 1167 41 (by norm_num) opShard7_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 1249
    · exact allRange_spec checkOpFlatPlan 6 1208 41 (by norm_num) opShard7_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 1290
      · exact allRange_spec checkOpFlatPlan 6 1249 41 (by norm_num) opShard7_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 1331
        · exact allRange_spec checkOpFlatPlan 6 1290 41 (by norm_num) opShard7_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 1372
          · exact allRange_spec checkOpFlatPlan 6 1331 41 (by norm_num) opShard7_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 1413
            · exact allRange_spec checkOpFlatPlan 6 1372 41 (by norm_num) opShard7_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 1454
              · exact allRange_spec checkOpFlatPlan 6 1413 41 (by norm_num) opShard7_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 1495
                · exact allRange_spec checkOpFlatPlan 6 1454 41 (by norm_num) opShard7_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 1536
                  · exact allRange_spec checkOpFlatPlan 6 1495 41 (by norm_num) opShard7_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 1536 41 (by norm_num) opShard7_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

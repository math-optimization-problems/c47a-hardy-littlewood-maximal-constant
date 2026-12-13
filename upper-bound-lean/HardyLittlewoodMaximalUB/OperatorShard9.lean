module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard9_c0 :
    allRange checkOpFlatPlan 7 2043 37 = true := by decide +kernel

private theorem opShard9_c1 :
    allRange checkOpFlatPlan 7 2080 36 = true := by decide +kernel

private theorem opShard9_c2 :
    allRange checkOpFlatPlan 7 2116 36 = true := by decide +kernel

private theorem opShard9_c3 :
    allRange checkOpFlatPlan 7 2152 36 = true := by decide +kernel

private theorem opShard9_c4 :
    allRange checkOpFlatPlan 7 2188 36 = true := by decide +kernel

private theorem opShard9_c5 :
    allRange checkOpFlatPlan 7 2224 36 = true := by decide +kernel

private theorem opShard9_c6 :
    allRange checkOpFlatPlan 7 2260 36 = true := by decide +kernel

private theorem opShard9_c7 :
    allRange checkOpFlatPlan 7 2296 36 = true := by decide +kernel

private theorem opShard9_c8 :
    allRange checkOpFlatPlan 7 2332 36 = true := by decide +kernel

private theorem opShard9_c9 :
    allRange checkOpFlatPlan 7 2368 36 = true := by decide +kernel

theorem opShard9_valid (idx : Nat) (hlo : 2043 ≤ idx) (hhi : idx < 2404) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 2080
  · exact allRange_spec checkOpFlatPlan 6 2043 37 (by norm_num) opShard9_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 2116
    · exact allRange_spec checkOpFlatPlan 6 2080 36 (by norm_num) opShard9_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 2152
      · exact allRange_spec checkOpFlatPlan 6 2116 36 (by norm_num) opShard9_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 2188
        · exact allRange_spec checkOpFlatPlan 6 2152 36 (by norm_num) opShard9_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 2224
          · exact allRange_spec checkOpFlatPlan 6 2188 36 (by norm_num) opShard9_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 2260
            · exact allRange_spec checkOpFlatPlan 6 2224 36 (by norm_num) opShard9_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 2296
              · exact allRange_spec checkOpFlatPlan 6 2260 36 (by norm_num) opShard9_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 2332
                · exact allRange_spec checkOpFlatPlan 6 2296 36 (by norm_num) opShard9_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 2368
                  · exact allRange_spec checkOpFlatPlan 6 2332 36 (by norm_num) opShard9_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 2368 36 (by norm_num) opShard9_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

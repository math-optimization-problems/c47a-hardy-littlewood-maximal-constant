module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard10_c0 :
    allRange checkOpFlatPlan 7 2404 49 = true := by decide +kernel

private theorem opShard10_c1 :
    allRange checkOpFlatPlan 7 2453 49 = true := by decide +kernel

private theorem opShard10_c2 :
    allRange checkOpFlatPlan 7 2502 49 = true := by decide +kernel

private theorem opShard10_c3 :
    allRange checkOpFlatPlan 7 2551 49 = true := by decide +kernel

private theorem opShard10_c4 :
    allRange checkOpFlatPlan 7 2600 49 = true := by decide +kernel

private theorem opShard10_c5 :
    allRange checkOpFlatPlan 7 2649 49 = true := by decide +kernel

private theorem opShard10_c6 :
    allRange checkOpFlatPlan 7 2698 49 = true := by decide +kernel

private theorem opShard10_c7 :
    allRange checkOpFlatPlan 7 2747 49 = true := by decide +kernel

private theorem opShard10_c8 :
    allRange checkOpFlatPlan 7 2796 49 = true := by decide +kernel

private theorem opShard10_c9 :
    allRange checkOpFlatPlan 7 2845 49 = true := by decide +kernel

theorem opShard10_valid (idx : Nat) (hlo : 2404 ≤ idx) (hhi : idx < 2894) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 2453
  · exact allRange_spec checkOpFlatPlan 6 2404 49 (by norm_num) opShard10_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 2502
    · exact allRange_spec checkOpFlatPlan 6 2453 49 (by norm_num) opShard10_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 2551
      · exact allRange_spec checkOpFlatPlan 6 2502 49 (by norm_num) opShard10_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 2600
        · exact allRange_spec checkOpFlatPlan 6 2551 49 (by norm_num) opShard10_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 2649
          · exact allRange_spec checkOpFlatPlan 6 2600 49 (by norm_num) opShard10_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 2698
            · exact allRange_spec checkOpFlatPlan 6 2649 49 (by norm_num) opShard10_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 2747
              · exact allRange_spec checkOpFlatPlan 6 2698 49 (by norm_num) opShard10_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 2796
                · exact allRange_spec checkOpFlatPlan 6 2747 49 (by norm_num) opShard10_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 2845
                  · exact allRange_spec checkOpFlatPlan 6 2796 49 (by norm_num) opShard10_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 2845 49 (by norm_num) opShard10_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

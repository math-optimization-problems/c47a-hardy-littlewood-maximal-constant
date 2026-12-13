module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard4_c0 :
    allRange checkOpFlatPlan 6 462 30 = true := by decide +kernel

private theorem opShard4_c1 :
    allRange checkOpFlatPlan 6 492 30 = true := by decide +kernel

private theorem opShard4_c2 :
    allRange checkOpFlatPlan 6 522 29 = true := by decide +kernel

private theorem opShard4_c3 :
    allRange checkOpFlatPlan 6 551 29 = true := by decide +kernel

private theorem opShard4_c4 :
    allRange checkOpFlatPlan 6 580 29 = true := by decide +kernel

private theorem opShard4_c5 :
    allRange checkOpFlatPlan 6 609 29 = true := by decide +kernel

private theorem opShard4_c6 :
    allRange checkOpFlatPlan 6 638 29 = true := by decide +kernel

private theorem opShard4_c7 :
    allRange checkOpFlatPlan 6 667 29 = true := by decide +kernel

private theorem opShard4_c8 :
    allRange checkOpFlatPlan 6 696 29 = true := by decide +kernel

private theorem opShard4_c9 :
    allRange checkOpFlatPlan 6 725 29 = true := by decide +kernel

theorem opShard4_valid (idx : Nat) (hlo : 462 ≤ idx) (hhi : idx < 754) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 492
  · exact allRange_spec checkOpFlatPlan 5 462 30 (by norm_num) opShard4_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 522
    · exact allRange_spec checkOpFlatPlan 5 492 30 (by norm_num) opShard4_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 551
      · exact allRange_spec checkOpFlatPlan 5 522 29 (by norm_num) opShard4_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 580
        · exact allRange_spec checkOpFlatPlan 5 551 29 (by norm_num) opShard4_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 609
          · exact allRange_spec checkOpFlatPlan 5 580 29 (by norm_num) opShard4_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 638
            · exact allRange_spec checkOpFlatPlan 5 609 29 (by norm_num) opShard4_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 667
              · exact allRange_spec checkOpFlatPlan 5 638 29 (by norm_num) opShard4_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 696
                · exact allRange_spec checkOpFlatPlan 5 667 29 (by norm_num) opShard4_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 725
                  · exact allRange_spec checkOpFlatPlan 5 696 29 (by norm_num) opShard4_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 5 725 29 (by norm_num) opShard4_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

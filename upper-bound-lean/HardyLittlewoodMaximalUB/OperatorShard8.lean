module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard8_c0 :
    allRange checkOpFlatPlan 7 1577 47 = true := by decide +kernel

private theorem opShard8_c1 :
    allRange checkOpFlatPlan 7 1624 47 = true := by decide +kernel

private theorem opShard8_c2 :
    allRange checkOpFlatPlan 7 1671 47 = true := by decide +kernel

private theorem opShard8_c3 :
    allRange checkOpFlatPlan 7 1718 47 = true := by decide +kernel

private theorem opShard8_c4 :
    allRange checkOpFlatPlan 7 1765 47 = true := by decide +kernel

private theorem opShard8_c5 :
    allRange checkOpFlatPlan 7 1812 47 = true := by decide +kernel

private theorem opShard8_c6 :
    allRange checkOpFlatPlan 7 1859 46 = true := by decide +kernel

private theorem opShard8_c7 :
    allRange checkOpFlatPlan 7 1905 46 = true := by decide +kernel

private theorem opShard8_c8 :
    allRange checkOpFlatPlan 7 1951 46 = true := by decide +kernel

private theorem opShard8_c9 :
    allRange checkOpFlatPlan 7 1997 46 = true := by decide +kernel

theorem opShard8_valid (idx : Nat) (hlo : 1577 ≤ idx) (hhi : idx < 2043) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 1624
  · exact allRange_spec checkOpFlatPlan 6 1577 47 (by norm_num) opShard8_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 1671
    · exact allRange_spec checkOpFlatPlan 6 1624 47 (by norm_num) opShard8_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 1718
      · exact allRange_spec checkOpFlatPlan 6 1671 47 (by norm_num) opShard8_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 1765
        · exact allRange_spec checkOpFlatPlan 6 1718 47 (by norm_num) opShard8_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 1812
          · exact allRange_spec checkOpFlatPlan 6 1765 47 (by norm_num) opShard8_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 1859
            · exact allRange_spec checkOpFlatPlan 6 1812 47 (by norm_num) opShard8_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 1905
              · exact allRange_spec checkOpFlatPlan 6 1859 46 (by norm_num) opShard8_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 1951
                · exact allRange_spec checkOpFlatPlan 6 1905 46 (by norm_num) opShard8_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 1997
                  · exact allRange_spec checkOpFlatPlan 6 1951 46 (by norm_num) opShard8_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 1997 46 (by norm_num) opShard8_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

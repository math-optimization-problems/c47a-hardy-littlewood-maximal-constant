module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard0_c0 :
    allRange checkOpFlatPlan 2 0 2 = true := by decide +kernel
private theorem opShard0_c1 :
    allRange checkOpFlatPlan 2 2 1 = true := by decide +kernel
private theorem opShard0_c2 :
    allRange checkOpFlatPlan 3 3 4 = true := by decide +kernel
private theorem opShard0_c3 :
    allRange checkOpFlatPlan 4 7 6 = true := by decide +kernel
private theorem opShard0_c4 :
    allRange checkOpFlatPlan 3 13 3 = true := by decide +kernel
private theorem opShard0_c5 :
    allRange checkOpFlatPlan 2 16 1 = true := by decide +kernel
private theorem opShard0_c6 :
    allRange checkOpFlatPlan 2 17 1 = true := by decide +kernel
private theorem opShard0_c7 :
    allRange checkOpFlatPlan 2 18 1 = true := by decide +kernel
private theorem opShard0_c8 :
    allRange checkOpFlatPlan 2 19 1 = true := by decide +kernel
private theorem opShard0_c9 :
    allRange checkOpFlatPlan 2 20 1 = true := by decide +kernel
private theorem opShard0_c10 :
    allRange checkOpFlatPlan 2 21 1 = true := by decide +kernel
private theorem opShard0_c11 :
    allRange checkOpFlatPlan 2 22 1 = true := by decide +kernel
private theorem opShard0_c12 :
    allRange checkOpFlatPlan 2 23 1 = true := by decide +kernel
private theorem opShard0_c13 :
    allRange checkOpFlatPlan 2 24 1 = true := by decide +kernel
private theorem opShard0_c14 :
    allRange checkOpFlatPlan 2 25 1 = true := by decide +kernel
private theorem opShard0_c15 :
    allRange checkOpFlatPlan 2 26 1 = true := by decide +kernel
private theorem opShard0_c16 :
    allRange checkOpFlatPlan 2 27 1 = true := by decide +kernel
private theorem opShard0_c17 :
    allRange checkOpFlatPlan 2 28 1 = true := by decide +kernel
private theorem opShard0_c18 :
    allRange checkOpFlatPlan 2 29 1 = true := by decide +kernel
private theorem opShard0_c19 :
    allRange checkOpFlatPlan 2 30 1 = true := by decide +kernel
private theorem opShard0_c20 :
    allRange checkOpFlatPlan 2 31 1 = true := by decide +kernel
private theorem opShard0_c21 :
    allRange checkOpFlatPlan 2 32 1 = true := by decide +kernel
private theorem opShard0_c22 :
    allRange checkOpFlatPlan 2 33 1 = true := by decide +kernel
private theorem opShard0_c23 :
    allRange checkOpFlatPlan 2 34 1 = true := by decide +kernel
private theorem opShard0_c24 :
    allRange checkOpFlatPlan 2 35 1 = true := by decide +kernel
private theorem opShard0_c25 :
    allRange checkOpFlatPlan 2 36 1 = true := by decide +kernel
private theorem opShard0_c26 :
    allRange checkOpFlatPlan 2 37 1 = true := by decide +kernel
private theorem opShard0_c27 :
    allRange checkOpFlatPlan 2 38 1 = true := by decide +kernel

theorem opShard0_valid (idx : Nat) (hlo : 0 ≤ idx) (hhi : idx < 39) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 2
  · exact allRange_spec checkOpFlatPlan 1 0 2 (by norm_num) opShard0_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 3
    · exact allRange_spec checkOpFlatPlan 1 2 1 (by norm_num) opShard0_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 7
      · exact allRange_spec checkOpFlatPlan 2 3 4 (by norm_num) opShard0_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 13
        · exact allRange_spec checkOpFlatPlan 3 7 6 (by norm_num) opShard0_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 16
          · exact allRange_spec checkOpFlatPlan 2 13 3 (by norm_num) opShard0_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 17
            · exact allRange_spec checkOpFlatPlan 1 16 1 (by norm_num) opShard0_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 18
              · exact allRange_spec checkOpFlatPlan 1 17 1 (by norm_num) opShard0_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 19
                · exact allRange_spec checkOpFlatPlan 1 18 1 (by norm_num) opShard0_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 20
                  · exact allRange_spec checkOpFlatPlan 1 19 1 (by norm_num) opShard0_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 21
                    · exact allRange_spec checkOpFlatPlan 1 20 1 (by norm_num) opShard0_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 22
                      · exact allRange_spec checkOpFlatPlan 1 21 1 (by norm_num) opShard0_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 23
                        · exact allRange_spec checkOpFlatPlan 1 22 1 (by norm_num) opShard0_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 24
                          · exact allRange_spec checkOpFlatPlan 1 23 1 (by norm_num) opShard0_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 25
                            · exact allRange_spec checkOpFlatPlan 1 24 1 (by norm_num) opShard0_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 26
                              · exact allRange_spec checkOpFlatPlan 1 25 1 (by norm_num) opShard0_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 27
                                · exact allRange_spec checkOpFlatPlan 1 26 1 (by norm_num) opShard0_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 28
                                  · exact allRange_spec checkOpFlatPlan 1 27 1 (by norm_num) opShard0_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 29
                                    · exact allRange_spec checkOpFlatPlan 1 28 1 (by norm_num) opShard0_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 30
                                      · exact allRange_spec checkOpFlatPlan 1 29 1 (by norm_num) opShard0_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 31
                                        · exact allRange_spec checkOpFlatPlan 1 30 1 (by norm_num) opShard0_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 32
                                          · exact allRange_spec checkOpFlatPlan 1 31 1 (by norm_num) opShard0_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 33
                                            · exact allRange_spec checkOpFlatPlan 1 32 1 (by norm_num) opShard0_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 34
                                              · exact allRange_spec checkOpFlatPlan 1 33 1 (by norm_num) opShard0_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 35
                                                · exact allRange_spec checkOpFlatPlan 1 34 1 (by norm_num) opShard0_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 36
                                                  · exact allRange_spec checkOpFlatPlan 1 35 1 (by norm_num) opShard0_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 37
                                                    · exact allRange_spec checkOpFlatPlan 1 36 1 (by norm_num) opShard0_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 38
                                                      · exact allRange_spec checkOpFlatPlan 1 37 1 (by norm_num) opShard0_c26 idx (by omega) (by omega)
                                                      ·
                                                        exact allRange_spec checkOpFlatPlan 1 38 1 (by norm_num) opShard0_c27 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

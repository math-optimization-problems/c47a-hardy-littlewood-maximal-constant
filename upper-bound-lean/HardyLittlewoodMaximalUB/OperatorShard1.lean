module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard1_c0 :
    allRange checkOpFlatPlan 2 39 1 = true := by decide +kernel
private theorem opShard1_c1 :
    allRange checkOpFlatPlan 2 40 1 = true := by decide +kernel
private theorem opShard1_c2 :
    allRange checkOpFlatPlan 2 41 1 = true := by decide +kernel
private theorem opShard1_c3 :
    allRange checkOpFlatPlan 2 42 1 = true := by decide +kernel
private theorem opShard1_c4 :
    allRange checkOpFlatPlan 2 43 1 = true := by decide +kernel
private theorem opShard1_c5 :
    allRange checkOpFlatPlan 2 44 1 = true := by decide +kernel
private theorem opShard1_c6 :
    allRange checkOpFlatPlan 2 45 1 = true := by decide +kernel
private theorem opShard1_c7 :
    allRange checkOpFlatPlan 2 46 1 = true := by decide +kernel
private theorem opShard1_c8 :
    allRange checkOpFlatPlan 2 47 1 = true := by decide +kernel
private theorem opShard1_c9 :
    allRange checkOpFlatPlan 2 48 1 = true := by decide +kernel
private theorem opShard1_c10 :
    allRange checkOpFlatPlan 2 49 1 = true := by decide +kernel
private theorem opShard1_c11 :
    allRange checkOpFlatPlan 2 50 1 = true := by decide +kernel
private theorem opShard1_c12 :
    allRange checkOpFlatPlan 2 51 1 = true := by decide +kernel
private theorem opShard1_c13 :
    allRange checkOpFlatPlan 2 52 1 = true := by decide +kernel
private theorem opShard1_c14 :
    allRange checkOpFlatPlan 2 53 1 = true := by decide +kernel
private theorem opShard1_c15 :
    allRange checkOpFlatPlan 2 54 1 = true := by decide +kernel
private theorem opShard1_c16 :
    allRange checkOpFlatPlan 2 55 1 = true := by decide +kernel
private theorem opShard1_c17 :
    allRange checkOpFlatPlan 2 56 1 = true := by decide +kernel
private theorem opShard1_c18 :
    allRange checkOpFlatPlan 2 57 1 = true := by decide +kernel
private theorem opShard1_c19 :
    allRange checkOpFlatPlan 2 58 1 = true := by decide +kernel
private theorem opShard1_c20 :
    allRange checkOpFlatPlan 2 59 1 = true := by decide +kernel
private theorem opShard1_c21 :
    allRange checkOpFlatPlan 2 60 1 = true := by decide +kernel
private theorem opShard1_c22 :
    allRange checkOpFlatPlan 2 61 1 = true := by decide +kernel
private theorem opShard1_c23 :
    allRange checkOpFlatPlan 2 62 1 = true := by decide +kernel
private theorem opShard1_c24 :
    allRange checkOpFlatPlan 2 63 1 = true := by decide +kernel
private theorem opShard1_c25 :
    allRange checkOpFlatPlan 2 64 1 = true := by decide +kernel
private theorem opShard1_c26 :
    allRange checkOpFlatPlan 2 65 1 = true := by decide +kernel
private theorem opShard1_c27 :
    allRange checkOpFlatPlan 2 66 1 = true := by decide +kernel
private theorem opShard1_c28 :
    allRange checkOpFlatPlan 2 67 1 = true := by decide +kernel
private theorem opShard1_c29 :
    allRange checkOpFlatPlan 2 68 1 = true := by decide +kernel
private theorem opShard1_c30 :
    allRange checkOpFlatPlan 2 69 1 = true := by decide +kernel
private theorem opShard1_c31 :
    allRange checkOpFlatPlan 2 70 1 = true := by decide +kernel
private theorem opShard1_c32 :
    allRange checkOpFlatPlan 2 71 1 = true := by decide +kernel
private theorem opShard1_c33 :
    allRange checkOpFlatPlan 2 72 1 = true := by decide +kernel
private theorem opShard1_c34 :
    allRange checkOpFlatPlan 2 73 1 = true := by decide +kernel
private theorem opShard1_c35 :
    allRange checkOpFlatPlan 2 74 1 = true := by decide +kernel
private theorem opShard1_c36 :
    allRange checkOpFlatPlan 2 75 1 = true := by decide +kernel

theorem opShard1_valid (idx : Nat) (hlo : 39 ≤ idx) (hhi : idx < 76) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 40
  · exact allRange_spec checkOpFlatPlan 1 39 1 (by norm_num) opShard1_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 41
    · exact allRange_spec checkOpFlatPlan 1 40 1 (by norm_num) opShard1_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 42
      · exact allRange_spec checkOpFlatPlan 1 41 1 (by norm_num) opShard1_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 43
        · exact allRange_spec checkOpFlatPlan 1 42 1 (by norm_num) opShard1_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 44
          · exact allRange_spec checkOpFlatPlan 1 43 1 (by norm_num) opShard1_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 45
            · exact allRange_spec checkOpFlatPlan 1 44 1 (by norm_num) opShard1_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 46
              · exact allRange_spec checkOpFlatPlan 1 45 1 (by norm_num) opShard1_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 47
                · exact allRange_spec checkOpFlatPlan 1 46 1 (by norm_num) opShard1_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 48
                  · exact allRange_spec checkOpFlatPlan 1 47 1 (by norm_num) opShard1_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 49
                    · exact allRange_spec checkOpFlatPlan 1 48 1 (by norm_num) opShard1_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 50
                      · exact allRange_spec checkOpFlatPlan 1 49 1 (by norm_num) opShard1_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 51
                        · exact allRange_spec checkOpFlatPlan 1 50 1 (by norm_num) opShard1_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 52
                          · exact allRange_spec checkOpFlatPlan 1 51 1 (by norm_num) opShard1_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 53
                            · exact allRange_spec checkOpFlatPlan 1 52 1 (by norm_num) opShard1_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 54
                              · exact allRange_spec checkOpFlatPlan 1 53 1 (by norm_num) opShard1_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 55
                                · exact allRange_spec checkOpFlatPlan 1 54 1 (by norm_num) opShard1_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 56
                                  · exact allRange_spec checkOpFlatPlan 1 55 1 (by norm_num) opShard1_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 57
                                    · exact allRange_spec checkOpFlatPlan 1 56 1 (by norm_num) opShard1_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 58
                                      · exact allRange_spec checkOpFlatPlan 1 57 1 (by norm_num) opShard1_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 59
                                        · exact allRange_spec checkOpFlatPlan 1 58 1 (by norm_num) opShard1_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 60
                                          · exact allRange_spec checkOpFlatPlan 1 59 1 (by norm_num) opShard1_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 61
                                            · exact allRange_spec checkOpFlatPlan 1 60 1 (by norm_num) opShard1_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 62
                                              · exact allRange_spec checkOpFlatPlan 1 61 1 (by norm_num) opShard1_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 63
                                                · exact allRange_spec checkOpFlatPlan 1 62 1 (by norm_num) opShard1_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 64
                                                  · exact allRange_spec checkOpFlatPlan 1 63 1 (by norm_num) opShard1_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 65
                                                    · exact allRange_spec checkOpFlatPlan 1 64 1 (by norm_num) opShard1_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 66
                                                      · exact allRange_spec checkOpFlatPlan 1 65 1 (by norm_num) opShard1_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 67
                                                        · exact allRange_spec checkOpFlatPlan 1 66 1 (by norm_num) opShard1_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 68
                                                          · exact allRange_spec checkOpFlatPlan 1 67 1 (by norm_num) opShard1_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 69
                                                            · exact allRange_spec checkOpFlatPlan 1 68 1 (by norm_num) opShard1_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 70
                                                              · exact allRange_spec checkOpFlatPlan 1 69 1 (by norm_num) opShard1_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 71
                                                                · exact allRange_spec checkOpFlatPlan 1 70 1 (by norm_num) opShard1_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 72
                                                                  · exact allRange_spec checkOpFlatPlan 1 71 1 (by norm_num) opShard1_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 73
                                                                    · exact allRange_spec checkOpFlatPlan 1 72 1 (by norm_num) opShard1_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 74
                                                                      · exact allRange_spec checkOpFlatPlan 1 73 1 (by norm_num) opShard1_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 75
                                                                        · exact allRange_spec checkOpFlatPlan 1 74 1 (by norm_num) opShard1_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          exact allRange_spec checkOpFlatPlan 1 75 1 (by norm_num) opShard1_c36 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

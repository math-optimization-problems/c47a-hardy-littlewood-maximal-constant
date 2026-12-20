module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard10


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard14_c0 :
    allRange checkOpFlatPlan 5 4833 9 = true := by decide +kernel
private theorem opShard14_c1 :
    allRange checkOpFlatPlan 5 4842 10 = true := by decide +kernel
private theorem opShard14_c2 :
    allRange checkOpFlatPlan 2 4852 2 = true := by decide +kernel
private theorem opShard14_c3 :
    allRange checkOpFlatPlan 5 4854 16 = true := by decide +kernel
private theorem opShard14_c4 :
    allRange checkOpFlatPlan 5 4870 16 = true := by decide +kernel
private theorem opShard14_c5 :
    allRange checkOpFlatPlan 5 4886 16 = true := by decide +kernel
private theorem opShard14_c6 :
    allRange checkOpFlatPlan 5 4902 16 = true := by decide +kernel
private theorem opShard14_c7 :
    allRange checkOpFlatPlan 2 4918 2 = true := by decide +kernel
private theorem opShard14_c8 :
    allRange checkOpFlatPlan 4 4920 5 = true := by decide +kernel
private theorem opShard14_c9 :
    allRange checkOpFlatPlan 5 4925 11 = true := by decide +kernel
private theorem opShard14_c10 :
    allRange checkOpFlatPlan 3 4936 4 = true := by decide +kernel
private theorem opShard14_c11 :
    allRange checkOpFlatPlan 5 4940 16 = true := by decide +kernel
private theorem opShard14_c12 :
    allRange checkOpFlatPlan 5 4956 16 = true := by decide +kernel
private theorem opShard14_c13 :
    allRange checkOpFlatPlan 5 4972 16 = true := by decide +kernel
private theorem opShard14_c14 :
    allRange checkOpFlatPlan 5 4988 15 = true := by decide +kernel
private theorem opShard14_c15 :
    allRange checkOpFlatPlan 2 5003 1 = true := by decide +kernel
private theorem opShard14_c16 :
    allRange checkOpFlatPlan 5 5004 9 = true := by decide +kernel
private theorem opShard14_c17 :
    allRange checkOpFlatPlan 5 5013 10 = true := by decide +kernel
private theorem opShard14_c18 :
    allRange checkOpFlatPlan 5 5023 16 = true := by decide +kernel
private theorem opShard14_c19 :
    allRange checkOpFlatPlan 5 5039 16 = true := by decide +kernel
private theorem opShard14_c20 :
    allRange checkOpFlatPlan 5 5055 16 = true := by decide +kernel
private theorem opShard14_c21 :
    allRange checkOpFlatPlan 5 5071 16 = true := by decide +kernel
private theorem opShard14_c22 :
    allRange checkOpFlatPlan 3 5087 3 = true := by decide +kernel
private theorem opShard14_c23 :
    allRange checkOpFlatPlan 3 5090 4 = true := by decide +kernel
private theorem opShard14_c24 :
    allRange checkOpFlatPlan 5 5094 10 = true := by decide +kernel
private theorem opShard14_c25 :
    allRange checkOpFlatPlan 2 5104 2 = true := by decide +kernel
private theorem opShard14_c26 :
    allRange checkOpFlatPlan 5 5106 16 = true := by decide +kernel
private theorem opShard14_c27 :
    allRange checkOpFlatPlan 5 5122 16 = true := by decide +kernel
private theorem opShard14_c28 :
    allRange checkOpFlatPlan 5 5138 16 = true := by decide +kernel
private theorem opShard14_c29 :
    allRange checkOpFlatPlan 5 5154 16 = true := by decide +kernel
private theorem opShard14_c30 :
    allRange checkOpFlatPlan 2 5170 2 = true := by decide +kernel
private theorem opShard14_c31 :
    allRange checkOpFlatPlan 2 5172 2 = true := by decide +kernel
private theorem opShard14_c32 :
    allRange checkOpFlatPlan 3 5174 3 = true := by decide +kernel
private theorem opShard14_c33 :
    allRange checkOpFlatPlan 4 5177 8 = true := by decide +kernel
private theorem opShard14_c34 :
    allRange checkOpFlatPlan 5 5185 13 = true := by decide +kernel
private theorem opShard14_c35 :
    allRange checkOpFlatPlan 5 5198 16 = true := by decide +kernel
private theorem opShard14_c36 :
    allRange checkOpFlatPlan 5 5214 16 = true := by decide +kernel
private theorem opShard14_c37 :
    allRange checkOpFlatPlan 5 5230 16 = true := by decide +kernel
private theorem opShard14_c38 :
    allRange checkOpFlatPlan 4 5246 5 = true := by decide +kernel
private theorem opShard14_c39 :
    allRange checkOpFlatPlan 2 5251 1 = true := by decide +kernel
private theorem opShard14_c40 :
    allRange checkOpFlatPlan 4 5252 6 = true := by decide +kernel
private theorem opShard14_c41 :
    allRange checkOpFlatPlan 4 5258 6 = true := by decide +kernel
private theorem opShard14_c42 :
    allRange checkOpFlatPlan 5 5264 12 = true := by decide +kernel
private theorem opShard14_c43 :
    allRange checkOpFlatPlan 5 5276 16 = true := by decide +kernel
private theorem opShard14_c44 :
    allRange checkOpFlatPlan 5 5292 16 = true := by decide +kernel
private theorem opShard14_c45 :
    allRange checkOpFlatPlan 5 5308 16 = true := by decide +kernel
private theorem opShard14_c46 :
    allRange checkOpFlatPlan 4 5324 7 = true := by decide +kernel

theorem opShard14_valid (idx : Nat) (hlo : 4833 ≤ idx) (hhi : idx < 5331) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 4842
  · exact allRange_spec checkOpFlatPlan 4 4833 9 (by norm_num) opShard14_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 4852
    · exact allRange_spec checkOpFlatPlan 4 4842 10 (by norm_num) opShard14_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 4854
      · exact allRange_spec checkOpFlatPlan 1 4852 2 (by norm_num) opShard14_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 4870
        · exact allRange_spec checkOpFlatPlan 4 4854 16 (by norm_num) opShard14_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 4886
          · exact allRange_spec checkOpFlatPlan 4 4870 16 (by norm_num) opShard14_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 4902
            · exact allRange_spec checkOpFlatPlan 4 4886 16 (by norm_num) opShard14_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 4918
              · exact allRange_spec checkOpFlatPlan 4 4902 16 (by norm_num) opShard14_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 4920
                · exact allRange_spec checkOpFlatPlan 1 4918 2 (by norm_num) opShard14_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 4925
                  · exact allRange_spec checkOpFlatPlan 3 4920 5 (by norm_num) opShard14_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 4936
                    · exact allRange_spec checkOpFlatPlan 4 4925 11 (by norm_num) opShard14_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 4940
                      · exact allRange_spec checkOpFlatPlan 2 4936 4 (by norm_num) opShard14_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 4956
                        · exact allRange_spec checkOpFlatPlan 4 4940 16 (by norm_num) opShard14_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 4972
                          · exact allRange_spec checkOpFlatPlan 4 4956 16 (by norm_num) opShard14_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 4988
                            · exact allRange_spec checkOpFlatPlan 4 4972 16 (by norm_num) opShard14_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 5003
                              · exact allRange_spec checkOpFlatPlan 4 4988 15 (by norm_num) opShard14_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 5004
                                · exact allRange_spec checkOpFlatPlan 1 5003 1 (by norm_num) opShard14_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 5013
                                  · exact allRange_spec checkOpFlatPlan 4 5004 9 (by norm_num) opShard14_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 5023
                                    · exact allRange_spec checkOpFlatPlan 4 5013 10 (by norm_num) opShard14_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 5039
                                      · exact allRange_spec checkOpFlatPlan 4 5023 16 (by norm_num) opShard14_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 5055
                                        · exact allRange_spec checkOpFlatPlan 4 5039 16 (by norm_num) opShard14_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 5071
                                          · exact allRange_spec checkOpFlatPlan 4 5055 16 (by norm_num) opShard14_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 5087
                                            · exact allRange_spec checkOpFlatPlan 4 5071 16 (by norm_num) opShard14_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 5090
                                              · exact allRange_spec checkOpFlatPlan 2 5087 3 (by norm_num) opShard14_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 5094
                                                · exact allRange_spec checkOpFlatPlan 2 5090 4 (by norm_num) opShard14_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 5104
                                                  · exact allRange_spec checkOpFlatPlan 4 5094 10 (by norm_num) opShard14_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 5106
                                                    · exact allRange_spec checkOpFlatPlan 1 5104 2 (by norm_num) opShard14_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 5122
                                                      · exact allRange_spec checkOpFlatPlan 4 5106 16 (by norm_num) opShard14_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 5138
                                                        · exact allRange_spec checkOpFlatPlan 4 5122 16 (by norm_num) opShard14_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 5154
                                                          · exact allRange_spec checkOpFlatPlan 4 5138 16 (by norm_num) opShard14_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 5170
                                                            · exact allRange_spec checkOpFlatPlan 4 5154 16 (by norm_num) opShard14_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 5172
                                                              · exact allRange_spec checkOpFlatPlan 1 5170 2 (by norm_num) opShard14_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 5174
                                                                · exact allRange_spec checkOpFlatPlan 1 5172 2 (by norm_num) opShard14_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 5177
                                                                  · exact allRange_spec checkOpFlatPlan 2 5174 3 (by norm_num) opShard14_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 5185
                                                                    · exact allRange_spec checkOpFlatPlan 3 5177 8 (by norm_num) opShard14_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 5198
                                                                      · exact allRange_spec checkOpFlatPlan 4 5185 13 (by norm_num) opShard14_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 5214
                                                                        · exact allRange_spec checkOpFlatPlan 4 5198 16 (by norm_num) opShard14_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 5230
                                                                          · exact allRange_spec checkOpFlatPlan 4 5214 16 (by norm_num) opShard14_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 5246
                                                                            · exact allRange_spec checkOpFlatPlan 4 5230 16 (by norm_num) opShard14_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 5251
                                                                              · exact allRange_spec checkOpFlatPlan 3 5246 5 (by norm_num) opShard14_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 5252
                                                                                · exact allRange_spec checkOpFlatPlan 1 5251 1 (by norm_num) opShard14_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 5258
                                                                                  · exact allRange_spec checkOpFlatPlan 3 5252 6 (by norm_num) opShard14_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 5264
                                                                                    · exact allRange_spec checkOpFlatPlan 3 5258 6 (by norm_num) opShard14_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      by_cases h42 : idx < 5276
                                                                                      · exact allRange_spec checkOpFlatPlan 4 5264 12 (by norm_num) opShard14_c42 idx (by omega) (by omega)
                                                                                      ·
                                                                                        by_cases h43 : idx < 5292
                                                                                        · exact allRange_spec checkOpFlatPlan 4 5276 16 (by norm_num) opShard14_c43 idx (by omega) (by omega)
                                                                                        ·
                                                                                          by_cases h44 : idx < 5308
                                                                                          · exact allRange_spec checkOpFlatPlan 4 5292 16 (by norm_num) opShard14_c44 idx (by omega) (by omega)
                                                                                          ·
                                                                                            by_cases h45 : idx < 5324
                                                                                            · exact allRange_spec checkOpFlatPlan 4 5308 16 (by norm_num) opShard14_c45 idx (by omega) (by omega)
                                                                                            ·
                                                                                              exact allRange_spec checkOpFlatPlan 3 5324 7 (by norm_num) opShard14_c46 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

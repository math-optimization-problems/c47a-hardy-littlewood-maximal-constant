module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard2_c0 :
    allRange checkOpFlatPlan 2 76 1 = true := by decide +kernel
private theorem opShard2_c1 :
    allRange checkOpFlatPlan 2 77 1 = true := by decide +kernel
private theorem opShard2_c2 :
    allRange checkOpFlatPlan 2 78 1 = true := by decide +kernel
private theorem opShard2_c3 :
    allRange checkOpFlatPlan 2 79 2 = true := by decide +kernel
private theorem opShard2_c4 :
    allRange checkOpFlatPlan 2 81 2 = true := by decide +kernel
private theorem opShard2_c5 :
    allRange checkOpFlatPlan 2 83 2 = true := by decide +kernel
private theorem opShard2_c6 :
    allRange checkOpFlatPlan 2 85 2 = true := by decide +kernel
private theorem opShard2_c7 :
    allRange checkOpFlatPlan 4 87 5 = true := by decide +kernel
private theorem opShard2_c8 :
    allRange checkOpFlatPlan 3 92 3 = true := by decide +kernel
private theorem opShard2_c9 :
    allRange checkOpFlatPlan 5 95 9 = true := by decide +kernel
private theorem opShard2_c10 :
    allRange checkOpFlatPlan 5 104 16 = true := by decide +kernel
private theorem opShard2_c11 :
    allRange checkOpFlatPlan 5 120 16 = true := by decide +kernel
private theorem opShard2_c12 :
    allRange checkOpFlatPlan 5 136 16 = true := by decide +kernel
private theorem opShard2_c13 :
    allRange checkOpFlatPlan 5 152 16 = true := by decide +kernel
private theorem opShard2_c14 :
    allRange checkOpFlatPlan 5 168 10 = true := by decide +kernel
private theorem opShard2_c15 :
    allRange checkOpFlatPlan 2 178 1 = true := by decide +kernel
private theorem opShard2_c16 :
    allRange checkOpFlatPlan 2 179 1 = true := by decide +kernel
private theorem opShard2_c17 :
    allRange checkOpFlatPlan 2 180 1 = true := by decide +kernel
private theorem opShard2_c18 :
    allRange checkOpFlatPlan 2 181 1 = true := by decide +kernel
private theorem opShard2_c19 :
    allRange checkOpFlatPlan 2 182 1 = true := by decide +kernel
private theorem opShard2_c20 :
    allRange checkOpFlatPlan 2 183 1 = true := by decide +kernel
private theorem opShard2_c21 :
    allRange checkOpFlatPlan 2 184 1 = true := by decide +kernel
private theorem opShard2_c22 :
    allRange checkOpFlatPlan 2 185 1 = true := by decide +kernel
private theorem opShard2_c23 :
    allRange checkOpFlatPlan 2 186 1 = true := by decide +kernel
private theorem opShard2_c24 :
    allRange checkOpFlatPlan 2 187 1 = true := by decide +kernel
private theorem opShard2_c25 :
    allRange checkOpFlatPlan 2 188 1 = true := by decide +kernel
private theorem opShard2_c26 :
    allRange checkOpFlatPlan 2 189 1 = true := by decide +kernel
private theorem opShard2_c27 :
    allRange checkOpFlatPlan 2 190 1 = true := by decide +kernel
private theorem opShard2_c28 :
    allRange checkOpFlatPlan 2 191 1 = true := by decide +kernel
private theorem opShard2_c29 :
    allRange checkOpFlatPlan 2 192 1 = true := by decide +kernel
private theorem opShard2_c30 :
    allRange checkOpFlatPlan 2 193 1 = true := by decide +kernel
private theorem opShard2_c31 :
    allRange checkOpFlatPlan 2 194 1 = true := by decide +kernel
private theorem opShard2_c32 :
    allRange checkOpFlatPlan 2 195 1 = true := by decide +kernel
private theorem opShard2_c33 :
    allRange checkOpFlatPlan 2 196 1 = true := by decide +kernel
private theorem opShard2_c34 :
    allRange checkOpFlatPlan 2 197 1 = true := by decide +kernel
private theorem opShard2_c35 :
    allRange checkOpFlatPlan 2 198 1 = true := by decide +kernel
private theorem opShard2_c36 :
    allRange checkOpFlatPlan 2 199 1 = true := by decide +kernel
private theorem opShard2_c37 :
    allRange checkOpFlatPlan 2 200 1 = true := by decide +kernel
private theorem opShard2_c38 :
    allRange checkOpFlatPlan 2 201 1 = true := by decide +kernel
private theorem opShard2_c39 :
    allRange checkOpFlatPlan 2 202 1 = true := by decide +kernel
private theorem opShard2_c40 :
    allRange checkOpFlatPlan 2 203 1 = true := by decide +kernel
private theorem opShard2_c41 :
    allRange checkOpFlatPlan 2 204 2 = true := by decide +kernel
private theorem opShard2_c42 :
    allRange checkOpFlatPlan 2 206 2 = true := by decide +kernel

theorem opShard2_valid (idx : Nat) (hlo : 76 ≤ idx) (hhi : idx < 208) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 77
  · exact allRange_spec checkOpFlatPlan 1 76 1 (by norm_num) opShard2_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 78
    · exact allRange_spec checkOpFlatPlan 1 77 1 (by norm_num) opShard2_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 79
      · exact allRange_spec checkOpFlatPlan 1 78 1 (by norm_num) opShard2_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 81
        · exact allRange_spec checkOpFlatPlan 1 79 2 (by norm_num) opShard2_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 83
          · exact allRange_spec checkOpFlatPlan 1 81 2 (by norm_num) opShard2_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 85
            · exact allRange_spec checkOpFlatPlan 1 83 2 (by norm_num) opShard2_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 87
              · exact allRange_spec checkOpFlatPlan 1 85 2 (by norm_num) opShard2_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 92
                · exact allRange_spec checkOpFlatPlan 3 87 5 (by norm_num) opShard2_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 95
                  · exact allRange_spec checkOpFlatPlan 2 92 3 (by norm_num) opShard2_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 104
                    · exact allRange_spec checkOpFlatPlan 4 95 9 (by norm_num) opShard2_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 120
                      · exact allRange_spec checkOpFlatPlan 4 104 16 (by norm_num) opShard2_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 136
                        · exact allRange_spec checkOpFlatPlan 4 120 16 (by norm_num) opShard2_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 152
                          · exact allRange_spec checkOpFlatPlan 4 136 16 (by norm_num) opShard2_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 168
                            · exact allRange_spec checkOpFlatPlan 4 152 16 (by norm_num) opShard2_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 178
                              · exact allRange_spec checkOpFlatPlan 4 168 10 (by norm_num) opShard2_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 179
                                · exact allRange_spec checkOpFlatPlan 1 178 1 (by norm_num) opShard2_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 180
                                  · exact allRange_spec checkOpFlatPlan 1 179 1 (by norm_num) opShard2_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 181
                                    · exact allRange_spec checkOpFlatPlan 1 180 1 (by norm_num) opShard2_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 182
                                      · exact allRange_spec checkOpFlatPlan 1 181 1 (by norm_num) opShard2_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 183
                                        · exact allRange_spec checkOpFlatPlan 1 182 1 (by norm_num) opShard2_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 184
                                          · exact allRange_spec checkOpFlatPlan 1 183 1 (by norm_num) opShard2_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 185
                                            · exact allRange_spec checkOpFlatPlan 1 184 1 (by norm_num) opShard2_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 186
                                              · exact allRange_spec checkOpFlatPlan 1 185 1 (by norm_num) opShard2_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 187
                                                · exact allRange_spec checkOpFlatPlan 1 186 1 (by norm_num) opShard2_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 188
                                                  · exact allRange_spec checkOpFlatPlan 1 187 1 (by norm_num) opShard2_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 189
                                                    · exact allRange_spec checkOpFlatPlan 1 188 1 (by norm_num) opShard2_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 190
                                                      · exact allRange_spec checkOpFlatPlan 1 189 1 (by norm_num) opShard2_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 191
                                                        · exact allRange_spec checkOpFlatPlan 1 190 1 (by norm_num) opShard2_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 192
                                                          · exact allRange_spec checkOpFlatPlan 1 191 1 (by norm_num) opShard2_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 193
                                                            · exact allRange_spec checkOpFlatPlan 1 192 1 (by norm_num) opShard2_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 194
                                                              · exact allRange_spec checkOpFlatPlan 1 193 1 (by norm_num) opShard2_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 195
                                                                · exact allRange_spec checkOpFlatPlan 1 194 1 (by norm_num) opShard2_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 196
                                                                  · exact allRange_spec checkOpFlatPlan 1 195 1 (by norm_num) opShard2_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 197
                                                                    · exact allRange_spec checkOpFlatPlan 1 196 1 (by norm_num) opShard2_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 198
                                                                      · exact allRange_spec checkOpFlatPlan 1 197 1 (by norm_num) opShard2_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 199
                                                                        · exact allRange_spec checkOpFlatPlan 1 198 1 (by norm_num) opShard2_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 200
                                                                          · exact allRange_spec checkOpFlatPlan 1 199 1 (by norm_num) opShard2_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 201
                                                                            · exact allRange_spec checkOpFlatPlan 1 200 1 (by norm_num) opShard2_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 202
                                                                              · exact allRange_spec checkOpFlatPlan 1 201 1 (by norm_num) opShard2_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 203
                                                                                · exact allRange_spec checkOpFlatPlan 1 202 1 (by norm_num) opShard2_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 204
                                                                                  · exact allRange_spec checkOpFlatPlan 1 203 1 (by norm_num) opShard2_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 206
                                                                                    · exact allRange_spec checkOpFlatPlan 1 204 2 (by norm_num) opShard2_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      exact allRange_spec checkOpFlatPlan 1 206 2 (by norm_num) opShard2_c42 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard2


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard6_c0 :
    allRange checkOpFlatPlan 5 872 13 = true := by decide +kernel
private theorem opShard6_c1 :
    allRange checkOpFlatPlan 5 885 15 = true := by decide +kernel
private theorem opShard6_c2 :
    allRange checkOpFlatPlan 5 900 16 = true := by decide +kernel
private theorem opShard6_c3 :
    allRange checkOpFlatPlan 5 916 16 = true := by decide +kernel
private theorem opShard6_c4 :
    allRange checkOpFlatPlan 5 932 16 = true := by decide +kernel
private theorem opShard6_c5 :
    allRange checkOpFlatPlan 5 948 10 = true := by decide +kernel
private theorem opShard6_c6 :
    allRange checkOpFlatPlan 3 958 3 = true := by decide +kernel
private theorem opShard6_c7 :
    allRange checkOpFlatPlan 4 961 5 = true := by decide +kernel
private theorem opShard6_c8 :
    allRange checkOpFlatPlan 4 966 5 = true := by decide +kernel
private theorem opShard6_c9 :
    allRange checkOpFlatPlan 4 971 6 = true := by decide +kernel
private theorem opShard6_c10 :
    allRange checkOpFlatPlan 4 977 7 = true := by decide +kernel
private theorem opShard6_c11 :
    allRange checkOpFlatPlan 4 984 7 = true := by decide +kernel
private theorem opShard6_c12 :
    allRange checkOpFlatPlan 4 991 7 = true := by decide +kernel
private theorem opShard6_c13 :
    allRange checkOpFlatPlan 4 998 7 = true := by decide +kernel
private theorem opShard6_c14 :
    allRange checkOpFlatPlan 5 1005 13 = true := by decide +kernel
private theorem opShard6_c15 :
    allRange checkOpFlatPlan 5 1018 14 = true := by decide +kernel
private theorem opShard6_c16 :
    allRange checkOpFlatPlan 4 1032 7 = true := by decide +kernel
private theorem opShard6_c17 :
    allRange checkOpFlatPlan 3 1039 3 = true := by decide +kernel
private theorem opShard6_c18 :
    allRange checkOpFlatPlan 5 1042 16 = true := by decide +kernel
private theorem opShard6_c19 :
    allRange checkOpFlatPlan 5 1058 16 = true := by decide +kernel
private theorem opShard6_c20 :
    allRange checkOpFlatPlan 5 1074 16 = true := by decide +kernel
private theorem opShard6_c21 :
    allRange checkOpFlatPlan 5 1090 16 = true := by decide +kernel
private theorem opShard6_c22 :
    allRange checkOpFlatPlan 4 1106 5 = true := by decide +kernel
private theorem opShard6_c23 :
    allRange checkOpFlatPlan 2 1111 1 = true := by decide +kernel
private theorem opShard6_c24 :
    allRange checkOpFlatPlan 3 1112 3 = true := by decide +kernel
private theorem opShard6_c25 :
    allRange checkOpFlatPlan 3 1115 4 = true := by decide +kernel
private theorem opShard6_c26 :
    allRange checkOpFlatPlan 4 1119 5 = true := by decide +kernel
private theorem opShard6_c27 :
    allRange checkOpFlatPlan 4 1124 7 = true := by decide +kernel
private theorem opShard6_c28 :
    allRange checkOpFlatPlan 4 1131 7 = true := by decide +kernel
private theorem opShard6_c29 :
    allRange checkOpFlatPlan 4 1138 7 = true := by decide +kernel
private theorem opShard6_c30 :
    allRange checkOpFlatPlan 5 1145 11 = true := by decide +kernel
private theorem opShard6_c31 :
    allRange checkOpFlatPlan 5 1156 16 = true := by decide +kernel
private theorem opShard6_c32 :
    allRange checkOpFlatPlan 5 1172 14 = true := by decide +kernel
private theorem opShard6_c33 :
    allRange checkOpFlatPlan 4 1186 7 = true := by decide +kernel
private theorem opShard6_c34 :
    allRange checkOpFlatPlan 5 1193 16 = true := by decide +kernel
private theorem opShard6_c35 :
    allRange checkOpFlatPlan 5 1209 16 = true := by decide +kernel
private theorem opShard6_c36 :
    allRange checkOpFlatPlan 5 1225 16 = true := by decide +kernel
private theorem opShard6_c37 :
    allRange checkOpFlatPlan 5 1241 16 = true := by decide +kernel
private theorem opShard6_c38 :
    allRange checkOpFlatPlan 3 1257 4 = true := by decide +kernel
private theorem opShard6_c39 :
    allRange checkOpFlatPlan 2 1261 1 = true := by decide +kernel

theorem opShard6_valid (idx : Nat) (hlo : 872 ≤ idx) (hhi : idx < 1262) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 885
  · exact allRange_spec checkOpFlatPlan 4 872 13 (by norm_num) opShard6_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 900
    · exact allRange_spec checkOpFlatPlan 4 885 15 (by norm_num) opShard6_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 916
      · exact allRange_spec checkOpFlatPlan 4 900 16 (by norm_num) opShard6_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 932
        · exact allRange_spec checkOpFlatPlan 4 916 16 (by norm_num) opShard6_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 948
          · exact allRange_spec checkOpFlatPlan 4 932 16 (by norm_num) opShard6_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 958
            · exact allRange_spec checkOpFlatPlan 4 948 10 (by norm_num) opShard6_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 961
              · exact allRange_spec checkOpFlatPlan 2 958 3 (by norm_num) opShard6_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 966
                · exact allRange_spec checkOpFlatPlan 3 961 5 (by norm_num) opShard6_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 971
                  · exact allRange_spec checkOpFlatPlan 3 966 5 (by norm_num) opShard6_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 977
                    · exact allRange_spec checkOpFlatPlan 3 971 6 (by norm_num) opShard6_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 984
                      · exact allRange_spec checkOpFlatPlan 3 977 7 (by norm_num) opShard6_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 991
                        · exact allRange_spec checkOpFlatPlan 3 984 7 (by norm_num) opShard6_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 998
                          · exact allRange_spec checkOpFlatPlan 3 991 7 (by norm_num) opShard6_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 1005
                            · exact allRange_spec checkOpFlatPlan 3 998 7 (by norm_num) opShard6_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 1018
                              · exact allRange_spec checkOpFlatPlan 4 1005 13 (by norm_num) opShard6_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 1032
                                · exact allRange_spec checkOpFlatPlan 4 1018 14 (by norm_num) opShard6_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 1039
                                  · exact allRange_spec checkOpFlatPlan 3 1032 7 (by norm_num) opShard6_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 1042
                                    · exact allRange_spec checkOpFlatPlan 2 1039 3 (by norm_num) opShard6_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 1058
                                      · exact allRange_spec checkOpFlatPlan 4 1042 16 (by norm_num) opShard6_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 1074
                                        · exact allRange_spec checkOpFlatPlan 4 1058 16 (by norm_num) opShard6_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 1090
                                          · exact allRange_spec checkOpFlatPlan 4 1074 16 (by norm_num) opShard6_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 1106
                                            · exact allRange_spec checkOpFlatPlan 4 1090 16 (by norm_num) opShard6_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 1111
                                              · exact allRange_spec checkOpFlatPlan 3 1106 5 (by norm_num) opShard6_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 1112
                                                · exact allRange_spec checkOpFlatPlan 1 1111 1 (by norm_num) opShard6_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 1115
                                                  · exact allRange_spec checkOpFlatPlan 2 1112 3 (by norm_num) opShard6_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 1119
                                                    · exact allRange_spec checkOpFlatPlan 2 1115 4 (by norm_num) opShard6_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 1124
                                                      · exact allRange_spec checkOpFlatPlan 3 1119 5 (by norm_num) opShard6_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 1131
                                                        · exact allRange_spec checkOpFlatPlan 3 1124 7 (by norm_num) opShard6_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 1138
                                                          · exact allRange_spec checkOpFlatPlan 3 1131 7 (by norm_num) opShard6_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 1145
                                                            · exact allRange_spec checkOpFlatPlan 3 1138 7 (by norm_num) opShard6_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 1156
                                                              · exact allRange_spec checkOpFlatPlan 4 1145 11 (by norm_num) opShard6_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 1172
                                                                · exact allRange_spec checkOpFlatPlan 4 1156 16 (by norm_num) opShard6_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 1186
                                                                  · exact allRange_spec checkOpFlatPlan 4 1172 14 (by norm_num) opShard6_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 1193
                                                                    · exact allRange_spec checkOpFlatPlan 3 1186 7 (by norm_num) opShard6_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 1209
                                                                      · exact allRange_spec checkOpFlatPlan 4 1193 16 (by norm_num) opShard6_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 1225
                                                                        · exact allRange_spec checkOpFlatPlan 4 1209 16 (by norm_num) opShard6_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 1241
                                                                          · exact allRange_spec checkOpFlatPlan 4 1225 16 (by norm_num) opShard6_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 1257
                                                                            · exact allRange_spec checkOpFlatPlan 4 1241 16 (by norm_num) opShard6_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 1261
                                                                              · exact allRange_spec checkOpFlatPlan 2 1257 4 (by norm_num) opShard6_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                exact allRange_spec checkOpFlatPlan 1 1261 1 (by norm_num) opShard6_c39 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard6


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard10_c0 :
    allRange checkOpFlatPlan 3 2582 3 = true := by decide +kernel
private theorem opShard10_c1 :
    allRange checkOpFlatPlan 5 2585 16 = true := by decide +kernel
private theorem opShard10_c2 :
    allRange checkOpFlatPlan 5 2601 16 = true := by decide +kernel
private theorem opShard10_c3 :
    allRange checkOpFlatPlan 5 2617 16 = true := by decide +kernel
private theorem opShard10_c4 :
    allRange checkOpFlatPlan 5 2633 16 = true := by decide +kernel
private theorem opShard10_c5 :
    allRange checkOpFlatPlan 3 2649 4 = true := by decide +kernel
private theorem opShard10_c6 :
    allRange checkOpFlatPlan 5 2653 10 = true := by decide +kernel
private theorem opShard10_c7 :
    allRange checkOpFlatPlan 5 2663 15 = true := by decide +kernel
private theorem opShard10_c8 :
    allRange checkOpFlatPlan 5 2678 16 = true := by decide +kernel
private theorem opShard10_c9 :
    allRange checkOpFlatPlan 5 2694 15 = true := by decide +kernel
private theorem opShard10_c10 :
    allRange checkOpFlatPlan 3 2709 4 = true := by decide +kernel
private theorem opShard10_c11 :
    allRange checkOpFlatPlan 5 2713 16 = true := by decide +kernel
private theorem opShard10_c12 :
    allRange checkOpFlatPlan 5 2729 16 = true := by decide +kernel
private theorem opShard10_c13 :
    allRange checkOpFlatPlan 5 2745 16 = true := by decide +kernel
private theorem opShard10_c14 :
    allRange checkOpFlatPlan 5 2761 16 = true := by decide +kernel
private theorem opShard10_c15 :
    allRange checkOpFlatPlan 2 2777 2 = true := by decide +kernel
private theorem opShard10_c16 :
    allRange checkOpFlatPlan 2 2779 2 = true := by decide +kernel
private theorem opShard10_c17 :
    allRange checkOpFlatPlan 3 2781 3 = true := by decide +kernel
private theorem opShard10_c18 :
    allRange checkOpFlatPlan 5 2784 9 = true := by decide +kernel
private theorem opShard10_c19 :
    allRange checkOpFlatPlan 5 2793 16 = true := by decide +kernel
private theorem opShard10_c20 :
    allRange checkOpFlatPlan 5 2809 16 = true := by decide +kernel
private theorem opShard10_c21 :
    allRange checkOpFlatPlan 5 2825 12 = true := by decide +kernel
private theorem opShard10_c22 :
    allRange checkOpFlatPlan 3 2837 3 = true := by decide +kernel
private theorem opShard10_c23 :
    allRange checkOpFlatPlan 5 2840 16 = true := by decide +kernel
private theorem opShard10_c24 :
    allRange checkOpFlatPlan 5 2856 16 = true := by decide +kernel
private theorem opShard10_c25 :
    allRange checkOpFlatPlan 5 2872 16 = true := by decide +kernel
private theorem opShard10_c26 :
    allRange checkOpFlatPlan 5 2888 16 = true := by decide +kernel
private theorem opShard10_c27 :
    allRange checkOpFlatPlan 5 2904 9 = true := by decide +kernel
private theorem opShard10_c28 :
    allRange checkOpFlatPlan 3 2913 4 = true := by decide +kernel
private theorem opShard10_c29 :
    allRange checkOpFlatPlan 4 2917 8 = true := by decide +kernel
private theorem opShard10_c30 :
    allRange checkOpFlatPlan 5 2925 16 = true := by decide +kernel
private theorem opShard10_c31 :
    allRange checkOpFlatPlan 5 2941 16 = true := by decide +kernel
private theorem opShard10_c32 :
    allRange checkOpFlatPlan 4 2957 6 = true := by decide +kernel
private theorem opShard10_c33 :
    allRange checkOpFlatPlan 5 2963 16 = true := by decide +kernel
private theorem opShard10_c34 :
    allRange checkOpFlatPlan 5 2979 16 = true := by decide +kernel
private theorem opShard10_c35 :
    allRange checkOpFlatPlan 5 2995 16 = true := by decide +kernel
private theorem opShard10_c36 :
    allRange checkOpFlatPlan 5 3011 16 = true := by decide +kernel
private theorem opShard10_c37 :
    allRange checkOpFlatPlan 5 3027 16 = true := by decide +kernel
private theorem opShard10_c38 :
    allRange checkOpFlatPlan 5 3043 16 = true := by decide +kernel
private theorem opShard10_c39 :
    allRange checkOpFlatPlan 5 3059 16 = true := by decide +kernel
private theorem opShard10_c40 :
    allRange checkOpFlatPlan 4 3075 8 = true := by decide +kernel
private theorem opShard10_c41 :
    allRange checkOpFlatPlan 4 3083 7 = true := by decide +kernel
private theorem opShard10_c42 :
    allRange checkOpFlatPlan 2 3090 2 = true := by decide +kernel

theorem opShard10_valid (idx : Nat) (hlo : 2582 ≤ idx) (hhi : idx < 3092) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 2585
  · exact allRange_spec checkOpFlatPlan 2 2582 3 (by norm_num) opShard10_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 2601
    · exact allRange_spec checkOpFlatPlan 4 2585 16 (by norm_num) opShard10_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 2617
      · exact allRange_spec checkOpFlatPlan 4 2601 16 (by norm_num) opShard10_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 2633
        · exact allRange_spec checkOpFlatPlan 4 2617 16 (by norm_num) opShard10_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 2649
          · exact allRange_spec checkOpFlatPlan 4 2633 16 (by norm_num) opShard10_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 2653
            · exact allRange_spec checkOpFlatPlan 2 2649 4 (by norm_num) opShard10_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 2663
              · exact allRange_spec checkOpFlatPlan 4 2653 10 (by norm_num) opShard10_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 2678
                · exact allRange_spec checkOpFlatPlan 4 2663 15 (by norm_num) opShard10_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 2694
                  · exact allRange_spec checkOpFlatPlan 4 2678 16 (by norm_num) opShard10_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 2709
                    · exact allRange_spec checkOpFlatPlan 4 2694 15 (by norm_num) opShard10_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 2713
                      · exact allRange_spec checkOpFlatPlan 2 2709 4 (by norm_num) opShard10_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 2729
                        · exact allRange_spec checkOpFlatPlan 4 2713 16 (by norm_num) opShard10_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 2745
                          · exact allRange_spec checkOpFlatPlan 4 2729 16 (by norm_num) opShard10_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 2761
                            · exact allRange_spec checkOpFlatPlan 4 2745 16 (by norm_num) opShard10_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 2777
                              · exact allRange_spec checkOpFlatPlan 4 2761 16 (by norm_num) opShard10_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 2779
                                · exact allRange_spec checkOpFlatPlan 1 2777 2 (by norm_num) opShard10_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 2781
                                  · exact allRange_spec checkOpFlatPlan 1 2779 2 (by norm_num) opShard10_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 2784
                                    · exact allRange_spec checkOpFlatPlan 2 2781 3 (by norm_num) opShard10_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 2793
                                      · exact allRange_spec checkOpFlatPlan 4 2784 9 (by norm_num) opShard10_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 2809
                                        · exact allRange_spec checkOpFlatPlan 4 2793 16 (by norm_num) opShard10_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 2825
                                          · exact allRange_spec checkOpFlatPlan 4 2809 16 (by norm_num) opShard10_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 2837
                                            · exact allRange_spec checkOpFlatPlan 4 2825 12 (by norm_num) opShard10_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 2840
                                              · exact allRange_spec checkOpFlatPlan 2 2837 3 (by norm_num) opShard10_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 2856
                                                · exact allRange_spec checkOpFlatPlan 4 2840 16 (by norm_num) opShard10_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 2872
                                                  · exact allRange_spec checkOpFlatPlan 4 2856 16 (by norm_num) opShard10_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 2888
                                                    · exact allRange_spec checkOpFlatPlan 4 2872 16 (by norm_num) opShard10_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 2904
                                                      · exact allRange_spec checkOpFlatPlan 4 2888 16 (by norm_num) opShard10_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 2913
                                                        · exact allRange_spec checkOpFlatPlan 4 2904 9 (by norm_num) opShard10_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 2917
                                                          · exact allRange_spec checkOpFlatPlan 2 2913 4 (by norm_num) opShard10_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 2925
                                                            · exact allRange_spec checkOpFlatPlan 3 2917 8 (by norm_num) opShard10_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 2941
                                                              · exact allRange_spec checkOpFlatPlan 4 2925 16 (by norm_num) opShard10_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 2957
                                                                · exact allRange_spec checkOpFlatPlan 4 2941 16 (by norm_num) opShard10_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 2963
                                                                  · exact allRange_spec checkOpFlatPlan 3 2957 6 (by norm_num) opShard10_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 2979
                                                                    · exact allRange_spec checkOpFlatPlan 4 2963 16 (by norm_num) opShard10_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 2995
                                                                      · exact allRange_spec checkOpFlatPlan 4 2979 16 (by norm_num) opShard10_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 3011
                                                                        · exact allRange_spec checkOpFlatPlan 4 2995 16 (by norm_num) opShard10_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 3027
                                                                          · exact allRange_spec checkOpFlatPlan 4 3011 16 (by norm_num) opShard10_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 3043
                                                                            · exact allRange_spec checkOpFlatPlan 4 3027 16 (by norm_num) opShard10_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 3059
                                                                              · exact allRange_spec checkOpFlatPlan 4 3043 16 (by norm_num) opShard10_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 3075
                                                                                · exact allRange_spec checkOpFlatPlan 4 3059 16 (by norm_num) opShard10_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 3083
                                                                                  · exact allRange_spec checkOpFlatPlan 3 3075 8 (by norm_num) opShard10_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 3090
                                                                                    · exact allRange_spec checkOpFlatPlan 3 3083 7 (by norm_num) opShard10_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      exact allRange_spec checkOpFlatPlan 1 3090 2 (by norm_num) opShard10_c42 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

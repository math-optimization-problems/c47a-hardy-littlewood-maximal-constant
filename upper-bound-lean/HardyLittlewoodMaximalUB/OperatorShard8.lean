module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard4


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard8_c0 :
    allRange checkOpFlatPlan 5 1683 16 = true := by decide +kernel
private theorem opShard8_c1 :
    allRange checkOpFlatPlan 2 1699 1 = true := by decide +kernel
private theorem opShard8_c2 :
    allRange checkOpFlatPlan 2 1700 1 = true := by decide +kernel
private theorem opShard8_c3 :
    allRange checkOpFlatPlan 3 1701 4 = true := by decide +kernel
private theorem opShard8_c4 :
    allRange checkOpFlatPlan 4 1705 7 = true := by decide +kernel
private theorem opShard8_c5 :
    allRange checkOpFlatPlan 4 1712 8 = true := by decide +kernel
private theorem opShard8_c6 :
    allRange checkOpFlatPlan 5 1720 16 = true := by decide +kernel
private theorem opShard8_c7 :
    allRange checkOpFlatPlan 5 1736 16 = true := by decide +kernel
private theorem opShard8_c8 :
    allRange checkOpFlatPlan 5 1752 14 = true := by decide +kernel
private theorem opShard8_c9 :
    allRange checkOpFlatPlan 4 1766 8 = true := by decide +kernel
private theorem opShard8_c10 :
    allRange checkOpFlatPlan 5 1774 16 = true := by decide +kernel
private theorem opShard8_c11 :
    allRange checkOpFlatPlan 5 1790 16 = true := by decide +kernel
private theorem opShard8_c12 :
    allRange checkOpFlatPlan 5 1806 16 = true := by decide +kernel
private theorem opShard8_c13 :
    allRange checkOpFlatPlan 5 1822 16 = true := by decide +kernel
private theorem opShard8_c14 :
    allRange checkOpFlatPlan 3 1838 3 = true := by decide +kernel
private theorem opShard8_c15 :
    allRange checkOpFlatPlan 2 1841 1 = true := by decide +kernel
private theorem opShard8_c16 :
    allRange checkOpFlatPlan 2 1842 2 = true := by decide +kernel
private theorem opShard8_c17 :
    allRange checkOpFlatPlan 3 1844 4 = true := by decide +kernel
private theorem opShard8_c18 :
    allRange checkOpFlatPlan 3 1848 4 = true := by decide +kernel
private theorem opShard8_c19 :
    allRange checkOpFlatPlan 5 1852 10 = true := by decide +kernel
private theorem opShard8_c20 :
    allRange checkOpFlatPlan 5 1862 16 = true := by decide +kernel
private theorem opShard8_c21 :
    allRange checkOpFlatPlan 5 1878 16 = true := by decide +kernel
private theorem opShard8_c22 :
    allRange checkOpFlatPlan 5 1894 15 = true := by decide +kernel
private theorem opShard8_c23 :
    allRange checkOpFlatPlan 4 1909 5 = true := by decide +kernel
private theorem opShard8_c24 :
    allRange checkOpFlatPlan 5 1914 16 = true := by decide +kernel
private theorem opShard8_c25 :
    allRange checkOpFlatPlan 5 1930 16 = true := by decide +kernel
private theorem opShard8_c26 :
    allRange checkOpFlatPlan 5 1946 16 = true := by decide +kernel
private theorem opShard8_c27 :
    allRange checkOpFlatPlan 5 1962 16 = true := by decide +kernel
private theorem opShard8_c28 :
    allRange checkOpFlatPlan 2 1978 2 = true := by decide +kernel
private theorem opShard8_c29 :
    allRange checkOpFlatPlan 3 1980 3 = true := by decide +kernel
private theorem opShard8_c30 :
    allRange checkOpFlatPlan 4 1983 6 = true := by decide +kernel
private theorem opShard8_c31 :
    allRange checkOpFlatPlan 5 1989 10 = true := by decide +kernel
private theorem opShard8_c32 :
    allRange checkOpFlatPlan 5 1999 16 = true := by decide +kernel
private theorem opShard8_c33 :
    allRange checkOpFlatPlan 5 2015 16 = true := by decide +kernel
private theorem opShard8_c34 :
    allRange checkOpFlatPlan 5 2031 15 = true := by decide +kernel
private theorem opShard8_c35 :
    allRange checkOpFlatPlan 4 2046 6 = true := by decide +kernel
private theorem opShard8_c36 :
    allRange checkOpFlatPlan 5 2052 16 = true := by decide +kernel
private theorem opShard8_c37 :
    allRange checkOpFlatPlan 5 2068 16 = true := by decide +kernel
private theorem opShard8_c38 :
    allRange checkOpFlatPlan 5 2084 16 = true := by decide +kernel
private theorem opShard8_c39 :
    allRange checkOpFlatPlan 5 2100 16 = true := by decide +kernel
private theorem opShard8_c40 :
    allRange checkOpFlatPlan 2 2116 2 = true := by decide +kernel
private theorem opShard8_c41 :
    allRange checkOpFlatPlan 2 2118 2 = true := by decide +kernel
private theorem opShard8_c42 :
    allRange checkOpFlatPlan 3 2120 3 = true := by decide +kernel
private theorem opShard8_c43 :
    allRange checkOpFlatPlan 2 2123 1 = true := by decide +kernel

theorem opShard8_valid (idx : Nat) (hlo : 1683 ≤ idx) (hhi : idx < 2124) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 1699
  · exact allRange_spec checkOpFlatPlan 4 1683 16 (by norm_num) opShard8_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 1700
    · exact allRange_spec checkOpFlatPlan 1 1699 1 (by norm_num) opShard8_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 1701
      · exact allRange_spec checkOpFlatPlan 1 1700 1 (by norm_num) opShard8_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 1705
        · exact allRange_spec checkOpFlatPlan 2 1701 4 (by norm_num) opShard8_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 1712
          · exact allRange_spec checkOpFlatPlan 3 1705 7 (by norm_num) opShard8_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 1720
            · exact allRange_spec checkOpFlatPlan 3 1712 8 (by norm_num) opShard8_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 1736
              · exact allRange_spec checkOpFlatPlan 4 1720 16 (by norm_num) opShard8_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 1752
                · exact allRange_spec checkOpFlatPlan 4 1736 16 (by norm_num) opShard8_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 1766
                  · exact allRange_spec checkOpFlatPlan 4 1752 14 (by norm_num) opShard8_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 1774
                    · exact allRange_spec checkOpFlatPlan 3 1766 8 (by norm_num) opShard8_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 1790
                      · exact allRange_spec checkOpFlatPlan 4 1774 16 (by norm_num) opShard8_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 1806
                        · exact allRange_spec checkOpFlatPlan 4 1790 16 (by norm_num) opShard8_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 1822
                          · exact allRange_spec checkOpFlatPlan 4 1806 16 (by norm_num) opShard8_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 1838
                            · exact allRange_spec checkOpFlatPlan 4 1822 16 (by norm_num) opShard8_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 1841
                              · exact allRange_spec checkOpFlatPlan 2 1838 3 (by norm_num) opShard8_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 1842
                                · exact allRange_spec checkOpFlatPlan 1 1841 1 (by norm_num) opShard8_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 1844
                                  · exact allRange_spec checkOpFlatPlan 1 1842 2 (by norm_num) opShard8_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 1848
                                    · exact allRange_spec checkOpFlatPlan 2 1844 4 (by norm_num) opShard8_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 1852
                                      · exact allRange_spec checkOpFlatPlan 2 1848 4 (by norm_num) opShard8_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 1862
                                        · exact allRange_spec checkOpFlatPlan 4 1852 10 (by norm_num) opShard8_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 1878
                                          · exact allRange_spec checkOpFlatPlan 4 1862 16 (by norm_num) opShard8_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 1894
                                            · exact allRange_spec checkOpFlatPlan 4 1878 16 (by norm_num) opShard8_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 1909
                                              · exact allRange_spec checkOpFlatPlan 4 1894 15 (by norm_num) opShard8_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 1914
                                                · exact allRange_spec checkOpFlatPlan 3 1909 5 (by norm_num) opShard8_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 1930
                                                  · exact allRange_spec checkOpFlatPlan 4 1914 16 (by norm_num) opShard8_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 1946
                                                    · exact allRange_spec checkOpFlatPlan 4 1930 16 (by norm_num) opShard8_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 1962
                                                      · exact allRange_spec checkOpFlatPlan 4 1946 16 (by norm_num) opShard8_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 1978
                                                        · exact allRange_spec checkOpFlatPlan 4 1962 16 (by norm_num) opShard8_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 1980
                                                          · exact allRange_spec checkOpFlatPlan 1 1978 2 (by norm_num) opShard8_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 1983
                                                            · exact allRange_spec checkOpFlatPlan 2 1980 3 (by norm_num) opShard8_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 1989
                                                              · exact allRange_spec checkOpFlatPlan 3 1983 6 (by norm_num) opShard8_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 1999
                                                                · exact allRange_spec checkOpFlatPlan 4 1989 10 (by norm_num) opShard8_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 2015
                                                                  · exact allRange_spec checkOpFlatPlan 4 1999 16 (by norm_num) opShard8_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 2031
                                                                    · exact allRange_spec checkOpFlatPlan 4 2015 16 (by norm_num) opShard8_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 2046
                                                                      · exact allRange_spec checkOpFlatPlan 4 2031 15 (by norm_num) opShard8_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 2052
                                                                        · exact allRange_spec checkOpFlatPlan 3 2046 6 (by norm_num) opShard8_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 2068
                                                                          · exact allRange_spec checkOpFlatPlan 4 2052 16 (by norm_num) opShard8_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 2084
                                                                            · exact allRange_spec checkOpFlatPlan 4 2068 16 (by norm_num) opShard8_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 2100
                                                                              · exact allRange_spec checkOpFlatPlan 4 2084 16 (by norm_num) opShard8_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 2116
                                                                                · exact allRange_spec checkOpFlatPlan 4 2100 16 (by norm_num) opShard8_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 2118
                                                                                  · exact allRange_spec checkOpFlatPlan 1 2116 2 (by norm_num) opShard8_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 2120
                                                                                    · exact allRange_spec checkOpFlatPlan 1 2118 2 (by norm_num) opShard8_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      by_cases h42 : idx < 2123
                                                                                      · exact allRange_spec checkOpFlatPlan 2 2120 3 (by norm_num) opShard8_c42 idx (by omega) (by omega)
                                                                                      ·
                                                                                        exact allRange_spec checkOpFlatPlan 1 2123 1 (by norm_num) opShard8_c43 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard1


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard5_c0 :
    allRange checkOpFlatPlan 2 655 1 = true := by decide +kernel
private theorem opShard5_c1 :
    allRange checkOpFlatPlan 2 656 2 = true := by decide +kernel
private theorem opShard5_c2 :
    allRange checkOpFlatPlan 2 658 2 = true := by decide +kernel
private theorem opShard5_c3 :
    allRange checkOpFlatPlan 2 660 2 = true := by decide +kernel
private theorem opShard5_c4 :
    allRange checkOpFlatPlan 2 662 2 = true := by decide +kernel
private theorem opShard5_c5 :
    allRange checkOpFlatPlan 2 664 2 = true := by decide +kernel
private theorem opShard5_c6 :
    allRange checkOpFlatPlan 3 666 4 = true := by decide +kernel
private theorem opShard5_c7 :
    allRange checkOpFlatPlan 4 670 6 = true := by decide +kernel
private theorem opShard5_c8 :
    allRange checkOpFlatPlan 4 676 7 = true := by decide +kernel
private theorem opShard5_c9 :
    allRange checkOpFlatPlan 4 683 7 = true := by decide +kernel
private theorem opShard5_c10 :
    allRange checkOpFlatPlan 4 690 7 = true := by decide +kernel
private theorem opShard5_c11 :
    allRange checkOpFlatPlan 4 697 7 = true := by decide +kernel
private theorem opShard5_c12 :
    allRange checkOpFlatPlan 4 704 7 = true := by decide +kernel
private theorem opShard5_c13 :
    allRange checkOpFlatPlan 5 711 9 = true := by decide +kernel
private theorem opShard5_c14 :
    allRange checkOpFlatPlan 5 720 9 = true := by decide +kernel
private theorem opShard5_c15 :
    allRange checkOpFlatPlan 4 729 5 = true := by decide +kernel
private theorem opShard5_c16 :
    allRange checkOpFlatPlan 2 734 1 = true := by decide +kernel
private theorem opShard5_c17 :
    allRange checkOpFlatPlan 5 735 16 = true := by decide +kernel
private theorem opShard5_c18 :
    allRange checkOpFlatPlan 5 751 16 = true := by decide +kernel
private theorem opShard5_c19 :
    allRange checkOpFlatPlan 5 767 16 = true := by decide +kernel
private theorem opShard5_c20 :
    allRange checkOpFlatPlan 5 783 16 = true := by decide +kernel
private theorem opShard5_c21 :
    allRange checkOpFlatPlan 4 799 6 = true := by decide +kernel
private theorem opShard5_c22 :
    allRange checkOpFlatPlan 2 805 2 = true := by decide +kernel
private theorem opShard5_c23 :
    allRange checkOpFlatPlan 2 807 2 = true := by decide +kernel
private theorem opShard5_c24 :
    allRange checkOpFlatPlan 2 809 2 = true := by decide +kernel
private theorem opShard5_c25 :
    allRange checkOpFlatPlan 2 811 1 = true := by decide +kernel
private theorem opShard5_c26 :
    allRange checkOpFlatPlan 2 812 1 = true := by decide +kernel
private theorem opShard5_c27 :
    allRange checkOpFlatPlan 2 813 1 = true := by decide +kernel
private theorem opShard5_c28 :
    allRange checkOpFlatPlan 3 814 3 = true := by decide +kernel
private theorem opShard5_c29 :
    allRange checkOpFlatPlan 2 817 2 = true := by decide +kernel
private theorem opShard5_c30 :
    allRange checkOpFlatPlan 3 819 4 = true := by decide +kernel
private theorem opShard5_c31 :
    allRange checkOpFlatPlan 4 823 7 = true := by decide +kernel
private theorem opShard5_c32 :
    allRange checkOpFlatPlan 4 830 7 = true := by decide +kernel
private theorem opShard5_c33 :
    allRange checkOpFlatPlan 4 837 7 = true := by decide +kernel
private theorem opShard5_c34 :
    allRange checkOpFlatPlan 4 844 7 = true := by decide +kernel
private theorem opShard5_c35 :
    allRange checkOpFlatPlan 4 851 8 = true := by decide +kernel
private theorem opShard5_c36 :
    allRange checkOpFlatPlan 5 859 13 = true := by decide +kernel

theorem opShard5_valid (idx : Nat) (hlo : 655 ≤ idx) (hhi : idx < 872) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 656
  · exact allRange_spec checkOpFlatPlan 1 655 1 (by norm_num) opShard5_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 658
    · exact allRange_spec checkOpFlatPlan 1 656 2 (by norm_num) opShard5_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 660
      · exact allRange_spec checkOpFlatPlan 1 658 2 (by norm_num) opShard5_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 662
        · exact allRange_spec checkOpFlatPlan 1 660 2 (by norm_num) opShard5_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 664
          · exact allRange_spec checkOpFlatPlan 1 662 2 (by norm_num) opShard5_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 666
            · exact allRange_spec checkOpFlatPlan 1 664 2 (by norm_num) opShard5_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 670
              · exact allRange_spec checkOpFlatPlan 2 666 4 (by norm_num) opShard5_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 676
                · exact allRange_spec checkOpFlatPlan 3 670 6 (by norm_num) opShard5_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 683
                  · exact allRange_spec checkOpFlatPlan 3 676 7 (by norm_num) opShard5_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 690
                    · exact allRange_spec checkOpFlatPlan 3 683 7 (by norm_num) opShard5_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 697
                      · exact allRange_spec checkOpFlatPlan 3 690 7 (by norm_num) opShard5_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 704
                        · exact allRange_spec checkOpFlatPlan 3 697 7 (by norm_num) opShard5_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 711
                          · exact allRange_spec checkOpFlatPlan 3 704 7 (by norm_num) opShard5_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 720
                            · exact allRange_spec checkOpFlatPlan 4 711 9 (by norm_num) opShard5_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 729
                              · exact allRange_spec checkOpFlatPlan 4 720 9 (by norm_num) opShard5_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 734
                                · exact allRange_spec checkOpFlatPlan 3 729 5 (by norm_num) opShard5_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 735
                                  · exact allRange_spec checkOpFlatPlan 1 734 1 (by norm_num) opShard5_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 751
                                    · exact allRange_spec checkOpFlatPlan 4 735 16 (by norm_num) opShard5_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 767
                                      · exact allRange_spec checkOpFlatPlan 4 751 16 (by norm_num) opShard5_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 783
                                        · exact allRange_spec checkOpFlatPlan 4 767 16 (by norm_num) opShard5_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 799
                                          · exact allRange_spec checkOpFlatPlan 4 783 16 (by norm_num) opShard5_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 805
                                            · exact allRange_spec checkOpFlatPlan 3 799 6 (by norm_num) opShard5_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 807
                                              · exact allRange_spec checkOpFlatPlan 1 805 2 (by norm_num) opShard5_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 809
                                                · exact allRange_spec checkOpFlatPlan 1 807 2 (by norm_num) opShard5_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 811
                                                  · exact allRange_spec checkOpFlatPlan 1 809 2 (by norm_num) opShard5_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 812
                                                    · exact allRange_spec checkOpFlatPlan 1 811 1 (by norm_num) opShard5_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 813
                                                      · exact allRange_spec checkOpFlatPlan 1 812 1 (by norm_num) opShard5_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 814
                                                        · exact allRange_spec checkOpFlatPlan 1 813 1 (by norm_num) opShard5_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 817
                                                          · exact allRange_spec checkOpFlatPlan 2 814 3 (by norm_num) opShard5_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 819
                                                            · exact allRange_spec checkOpFlatPlan 1 817 2 (by norm_num) opShard5_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 823
                                                              · exact allRange_spec checkOpFlatPlan 2 819 4 (by norm_num) opShard5_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 830
                                                                · exact allRange_spec checkOpFlatPlan 3 823 7 (by norm_num) opShard5_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 837
                                                                  · exact allRange_spec checkOpFlatPlan 3 830 7 (by norm_num) opShard5_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 844
                                                                    · exact allRange_spec checkOpFlatPlan 3 837 7 (by norm_num) opShard5_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 851
                                                                      · exact allRange_spec checkOpFlatPlan 3 844 7 (by norm_num) opShard5_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 859
                                                                        · exact allRange_spec checkOpFlatPlan 3 851 8 (by norm_num) opShard5_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          exact allRange_spec checkOpFlatPlan 4 859 13 (by norm_num) opShard5_c36 idx (by omega) (by omega)

end C47aHardyLittlewoodUB

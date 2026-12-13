module

public import HardyLittlewoodMaximal.CoverOct0
public import HardyLittlewoodMaximal.CoverOct1
public import HardyLittlewoodMaximal.CoverOct2
public import HardyLittlewoodMaximal.CoverOct3
public import HardyLittlewoodMaximal.CoverOct4
public import HardyLittlewoodMaximal.CoverOct5
public import HardyLittlewoodMaximal.CoverOct6
public import HardyLittlewoodMaximal.CoverOct7


@[expose] public section

namespace C47aHardyLittlewood.Cert

theorem total_area_eq :
    (((oct0Result.area + oct1Result.area) + oct2Result.area) + oct3Result.area) +
    (((oct4Result.area + oct5Result.area) + oct6Result.area) + oct7Result.area) = TOTAL_AREA := by
  decide

theorem cert_beats_17080333_10000000 :
    17080333 * (SCALE * TOT_MASS) ≤ 10000000 * TOTAL_AREA := by
  decide

end C47aHardyLittlewood.Cert

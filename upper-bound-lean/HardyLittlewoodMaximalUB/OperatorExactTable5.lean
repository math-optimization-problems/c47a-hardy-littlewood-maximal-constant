module

public import HardyLittlewoodMaximalUB.OperatorExactCore
import HardyLittlewoodMaximalUB.OperatorExactTable1


@[expose] public section

namespace C47aHardyLittlewoodUB

def exactGrp_5_0 : List (ℤ × Cubic4) :=
  [(4, (-47443768777505250424, 263344929087111711, -979173244500224, 7255775883689)), (5, (-46607489086697721520, 258335247214637525, -877551211262022, 4339629985957)), (6, (-45562680567147393001, 249877929625787355, -789420312095807, 6353405520189)), (7, (-44345196202588643776, 241547253387753346, -671995259014650, 4791861250304))]

private theorem exactGrp_5_0_ok :
    checkExactGroup 147 3 158 exactGrp_5_0 = true := by decide +kernel

def exactGrp_5_1 : List (ℤ × Cubic4) :=
  [(4, (-46921011963010750564, 259431637690691601, -949382166317788, 2782201836327)), (5, (-46094356373599418906, 254804269148294277, -867299213000884, -890903135025)), (6, (-45066087769009374570, 246727141333050003, -770857376900572, -63344518335)), (7, (-43864804495361429809, 238848074794642073, -666422672346215, -2840257717385)), (8, (-42669243898432819669, 232294061421757846, -589331245718157, -2921725848924)), (9, (-41261248859870349600, 224751453936001027, -486645584237596, -5745217831321)), (10, (-39835529437345642913, 218176259454393114, -385994848105131, -7391239130202)), (11, (-38290658122658016614, 210933857211568076, -245730508135564, -9557436115352)), (12, (-36586326800272594282, 201798350251676201, -20433256438554, -13837724591117)), (13, (-34634159885370365390, 183689467872171724, 513304067521958, -20557725289626)), (14, (-32540262911434772362, 153601499304095834, 1726105063210716, -37112338505648))]

private theorem exactGrp_5_1_ok :
    checkExactGroup 148 3 158 exactGrp_5_1 = true := by decide +kernel

def exactGrp_5_2 : List (ℤ × Cubic4) :=
  [(4, (-46405997088186284266, 255585057659304942, -946930175046392, -2150747360602)), (5, (-45588286186795497311, 251250587406622904, -890821202249449, -7300810338722)), (6, (-44575772769220854841, 243574064142348381, -792038775873737, -7323713992203)), (7, (-43389849393140533055, 236079139290945179, -708938072767823, -11786983533741)), (8, (-42207078076619492846, 229840141402273793, -637521511841858, -13649431907911)), (9, (-40813768618150312331, 222680759437855029, -559719136356595, -19300040127943)), (10, (-39400820756540092313, 216470397211788261, -480273898525477, -24863330668423))]

private theorem exactGrp_5_2_ok :
    checkExactGroup 149 3 158 exactGrp_5_2 = true := by decide +kernel

def exactGrp_5_3 : List (ℤ × Cubic4) :=
  [(7, (-40275827706946776158, 210997716095899943, -595504620632682, 674577126767)), (8, (-39174688908325374531, 205735473921417237, -542551891873437, -731495713873)), (9, (-37886385863505901142, 198386776632863373, -476607463870386, -829123857479)), (10, (-36567984096526321485, 191675401665422421, -408886731597553, -1641662254383))]

private theorem exactGrp_5_3_ok :
    checkExactGroup 156 3 155 exactGrp_5_3 = true := by decide +kernel

def exactGrp_5_4 : List (ℤ × Cubic4) :=
  [(4, (-39606878194145027528, 201894859143285801, -574921172312526, 5843645919443)), (5, (-38913214526018686397, 199122385814583194, -530727398564873, 4648797125264)), (6, (-38071444886575047384, 194382668518719319, -478295600616638, 5358152841929)), (7, (-37086729689635986926, 189153729142007235, -417122769975542, 4776836229689)), (9, (-34888720977955063692, 178077414723442559, -298156567442452, 5481227901575)), (10, (-33675634547113027406, 171847511521748270, -221810127947112, 6257391197770)), (11, (-32367322156982735994, 164968071924099168, -130005854253508, 6785867433624)), (12, (-30965195659775337923, 156302414174235476, 5985772085677, 8090646539288)), (13, (-29455000476471762991, 145041619608286913, 206057880373559, 9848211887759)), (14, (-27958913497418435154, 132929372030632418, 530494202135838, 10037278054014)), (15, (-26768316591198690588, 129621440232059468, 840893734456532, 13477239419888)), (16, (-25281941880536016625, 114599287243541243, 1527594176561533, 20563565341541))]

private theorem exactGrp_5_4_ok :
    checkExactGroup 164 3 158 exactGrp_5_4 = true := by decide +kernel

def exactGrp_5_5 : List (ℤ × Cubic4) :=
  [(4, (-39205395114772221744, 199608723577473882, -544010818626986, 4563375939386)), (5, (-38517099078574640910, 197007888033582889, -508438663956096, 2813503584001)), (6, (-37684587190603988634, 192491901494247446, -452893484896376, 3169944046254)), (7, (-36710086066381086945, 187503495779969924, -396680374780217, 2064207964272)), (9, (-34533728511089212320, 176929258594012426, -276836234722954, 1633308932410)), (10, (-33332794128953431022, 171008718687919246, -198053033283004, 1688046704266)), (11, (-32037877140165104637, 164492673569190749, -106366086607513, 1125224818845)), (12, (-30652528292507859482, 156383564977114749, 34007295454504, 1319038117681)), (13, (-29164035383931225947, 145945704535882623, 239598438515169, 1460742967831)), (14, (-27690891986420056049, 135109662475424793, 557077726945715, -977235025571)), (15, (-26505671883718555601, 133042860063700048, 870784880364483, -3178895777980)), (16, (-25046569162668327378, 120794167114454637, 1559851863770642, -9042368341987))]

private theorem exactGrp_5_5_ok :
    checkExactGroup 165 3 158 exactGrp_5_5 = true := by decide +kernel

def exactGrp_5_6 : List (ℤ × Cubic4) :=
  [(14, (-26298913503939619865, 142827554582285112, 426085811709525, -5275495692478)), (15, (-25112477120517159582, 144826946650487426, 649917497709522, -7554566799292)), (16, (-23727285399854079726, 141589485311341763, 1139426593716068, -10777746520467)), (17, (-22248729462746689845, 137065143824599813, 1987227272628575, -5495865413079))]

private theorem exactGrp_5_6_ok :
    checkExactGroup 170 3 148 exactGrp_5_6 = true := by decide +kernel

def exactGrp_5_7 : List (ℤ × Cubic4) :=
  [(14, (-26011624454952630949, 144426304661579173, 373609294363191, -12011218232671)), (15, (-24820332275200768739, 147267025632409279, 574134274631081, -17355584237717)), (16, (-23439696922381052755, 145923770808420525, 1027613090621133, -25814362214071)), (17, (-21966796943034102362, 144771123452226503, 1846534737123044, -38944252811885))]

private theorem exactGrp_5_7_ok :
    checkExactGroup 171 3 148 exactGrp_5_7 = true := by decide +kernel

def lookupExactS5 (n aNum : ℤ) (dw : Nat) : Option Cubic4 :=
  if aNum == 147 && dw == 3 then lookupExactList n exactGrp_5_0
  else if aNum == 148 && dw == 3 then lookupExactList n exactGrp_5_1
  else if aNum == 149 && dw == 3 then lookupExactList n exactGrp_5_2
  else if aNum == 156 && dw == 3 then lookupExactList n exactGrp_5_3
  else if aNum == 164 && dw == 3 then lookupExactList n exactGrp_5_4
  else if aNum == 165 && dw == 3 then lookupExactList n exactGrp_5_5
  else if aNum == 170 && dw == 3 then lookupExactList n exactGrp_5_6
  else if aNum == 171 && dw == 3 then lookupExactList n exactGrp_5_7
  else none

lemma lookupExactS5_sound {n aNum : ℤ} {dw : Nat} {c : Cubic4}
    (h : lookupExactS5 n aNum dw = some c) : exactConv n aNum dw = c := by
  unfold lookupExactS5 at h
  by_cases h0 : (aNum == 147 && dw == 3) = true
  · simp only [h0, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    exact lookupExactGroup_sound exactGrp_5_0_ok h
  · simp only [h0] at h
    by_cases h1 : (aNum == 148 && dw == 3) = true
    · simp only [h1, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact lookupExactGroup_sound exactGrp_5_1_ok h
    · simp only [h1] at h
      by_cases h2 : (aNum == 149 && dw == 3) = true
      · simp only [h2, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact lookupExactGroup_sound exactGrp_5_2_ok h
      · simp only [h2] at h
        by_cases h3 : (aNum == 156 && dw == 3) = true
        · simp only [h3, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          rcases h3 with ⟨rfl, rfl⟩
          exact lookupExactGroup_sound exactGrp_5_3_ok h
        · simp only [h3] at h
          by_cases h4 : (aNum == 164 && dw == 3) = true
          · simp only [h4, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h4
            rcases h4 with ⟨rfl, rfl⟩
            exact lookupExactGroup_sound exactGrp_5_4_ok h
          · simp only [h4] at h
            by_cases h5 : (aNum == 165 && dw == 3) = true
            · simp only [h5, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h5
              rcases h5 with ⟨rfl, rfl⟩
              exact lookupExactGroup_sound exactGrp_5_5_ok h
            · simp only [h5] at h
              by_cases h6 : (aNum == 170 && dw == 3) = true
              · simp only [h6, ↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at h6
                rcases h6 with ⟨rfl, rfl⟩
                exact lookupExactGroup_sound exactGrp_5_6_ok h
              · simp only [h6] at h
                by_cases h7 : (aNum == 171 && dw == 3) = true
                · simp only [h7, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, beq_iff_eq] at h7
                  rcases h7 with ⟨rfl, rfl⟩
                  exact lookupExactGroup_sound exactGrp_5_7_ok h
                · simp only [h7] at h
                  cases h

end C47aHardyLittlewoodUB

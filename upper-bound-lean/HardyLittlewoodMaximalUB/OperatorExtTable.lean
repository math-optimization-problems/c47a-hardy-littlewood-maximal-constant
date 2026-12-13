module

public import HardyLittlewoodMaximalUB.OperatorExtBridge


@[expose] public section

namespace C47aHardyLittlewoodUB

structure ExtRow where
  xn : Nat
  xd : Nat
  yn : Nat
  yd : Nat
  lb : Nat

def extCount : Nat := 263

def extRow (idx : Nat) : ExtRow :=
  if idx < 263 then
    if idx < 131 then
      if idx < 65 then
        if idx < 32 then
          if idx < 16 then
            if idx < 8 then
              if idx < 4 then
                if idx == 0 then ⟨53, 64, 53, 64, 20610602457291⟩
                else if idx == 1 then ⟨27, 32, 13, 16, 20610772563700⟩
                else if idx == 2 then ⟨27, 32, 53, 64, 13754988512521⟩
                else ⟨109, 128, 103, 128, 20610985527945⟩
              else
                if idx == 4 then ⟨109, 128, 13, 16, 16033549998948⟩
                else if idx == 5 then ⟨55, 64, 51, 64, 20611284297574⟩
                else if idx == 6 then ⟨55, 64, 13, 16, 13755209448343⟩
                else ⟨7, 8, 25, 32, 20612995371113⟩
            else
              if idx < 12 then
                if idx == 8 then ⟨7, 8, 51, 64, 13755653194446⟩
                else if idx == 9 then ⟨57, 64, 49, 64, 20615157864658⟩
                else if idx == 10 then ⟨57, 64, 25, 32, 13756323526352⟩
                else ⟨29, 32, 3, 4, 20617546711821⟩
              else
                if idx == 12 then ⟨29, 32, 49, 64, 13757226174419⟩
                else if idx == 13 then ⟨59, 64, 47, 64, 20620164494028⟩
                else if idx == 14 then ⟨59, 64, 3, 4, 13758368906545⟩
                else ⟨15, 16, 23, 32, 20623015969692⟩
          else
            if idx < 24 then
              if idx < 20 then
                if idx == 16 then ⟨15, 16, 47, 64, 13759761641657⟩
                else if idx == 17 then ⟨121, 128, 23, 32, 16043629339631⟩
                else if idx == 18 then ⟨243, 256, 45, 64, 26977642435918⟩
                else ⟨61, 64, 45, 64, 20626108175560⟩
              else
                if idx == 20 then ⟨61, 64, 91, 128, 16045169761965⟩
                else if idx == 21 then ⟨61, 64, 23, 32, 13761416597722⟩
                else if idx == 22 then ⟨245, 256, 89, 128, 26979492488478⟩
                else ⟨245, 256, 45, 64, 17816129789641⟩
            else
              if idx < 28 then
                if idx == 24 then ⟨123, 128, 89, 128, 20627747407415⟩
                else if idx == 25 then ⟨123, 128, 45, 64, 16046795154677⟩
                else if idx == 26 then ⟨123, 128, 23, 32, 12254852881826⟩
                else ⟨247, 256, 11, 16, 26981417453788⟩
              else
                if idx == 28 then ⟨247, 256, 89, 128, 17816964711764⟩
                else if idx == 29 then ⟨31, 32, 175, 256, 26982408455799⟩
                else if idx == 30 then ⟨31, 32, 11, 16, 20629450564731⟩
                else ⟨31, 32, 177, 256, 17817916622936⟩
        else
          if idx < 48 then
            if idx < 40 then
              if idx < 36 then
                if idx == 32 then ⟨31, 32, 89, 128, 16048507122890⟩
                else if idx == 33 then ⟨31, 32, 45, 64, 13763348478208⟩
                else if idx == 34 then ⟨31, 32, 23, 32, 11144729341366⟩
                else ⟨249, 256, 87, 128, 26983418722304⟩
              else
                if idx == 36 then ⟨249, 256, 175, 256, 20630326605033⟩
                else if idx == 37 then ⟨249, 256, 11, 16, 17818891898645⟩
                else if idx == 38 then ⟨125, 128, 87, 128, 20631219235992⟩
                else ⟨125, 128, 11, 16, 16050307469700⟩
            else
              if idx < 44 then
                if idx == 40 then ⟨125, 128, 45, 64, 12258247060347⟩
                else if idx == 41 then ⟨251, 256, 43, 64, 26985497877272⟩
                else if idx == 42 then ⟨251, 256, 87, 128, 17820913411295⟩
                else ⟨63, 64, 43, 64, 20633055185602⟩
              else
                if idx == 44 then ⟨63, 64, 87, 128, 16052198204182⟩
                else if idx == 45 then ⟨63, 64, 11, 16, 13765574703049⟩
                else if idx == 46 then ⟨63, 64, 45, 64, 11148802372589⟩
                else ⟨253, 256, 43, 64, 17823031123924⟩
          else
            if idx < 56 then
              if idx < 52 then
                if idx == 48 then ⟨127, 128, 85, 128, 20634960362055⟩
                else if idx == 49 then ⟨127, 128, 43, 64, 16054181550707⟩
                else if idx == 50 then ⟨255, 256, 21, 32, 26989897192990⟩
                else ⟨255, 256, 85, 128, 17825247139372⟩
              else
                if idx == 52 then ⟨1, 1, 21, 32, 20636936906980⟩
                else if idx == 53 then ⟨1, 1, 85, 128, 16056259959118⟩
                else if idx == 54 then ⟨1, 1, 43, 64, 13768572966318⟩
                else ⟨1, 1, 11, 16, 11153159761778⟩
            else
              if idx < 60 then
                if idx == 56 then ⟨257, 256, 21, 32, 17827563799554⟩
                else if idx == 57 then ⟨129, 128, 83, 128, 20638987165178⟩
                else if idx == 58 then ⟨129, 128, 21, 32, 16059117757529⟩
                else ⟨259, 256, 41, 64, 26994632255770⟩
              else
                if idx < 62 then
                  if idx == 60 then ⟨259, 256, 83, 128, 17829983697119⟩
                  else ⟨65, 64, 41, 64, 20641113695864⟩
                else
                  if idx == 62 then ⟨65, 64, 83, 128, 16062493443185⟩
                  else if idx == 63 then ⟨65, 64, 21, 32, 13772492237030⟩
                  else ⟨65, 64, 43, 64, 11157813157138⟩
      else
        if idx < 98 then
          if idx < 81 then
            if idx < 73 then
              if idx < 69 then
                if idx == 65 then ⟨261, 256, 41, 64, 17832509688560⟩
                else if idx == 66 then ⟨131, 128, 81, 128, 20643319284687⟩
                else if idx == 67 then ⟨131, 128, 41, 64, 16065924512937⟩
                else ⟨263, 256, 5, 8, 26999723633303⟩
              else
                if idx == 69 then ⟨33, 32, 5, 8, 20645606957399⟩
                else if idx == 70 then ⟨33, 32, 81, 128, 16069412054431⟩
                else if idx == 71 then ⟨33, 32, 41, 64, 13777028447444⟩
                else ⟨33, 32, 21, 32, 11162776811547⟩
            else
              if idx < 77 then
                if idx == 73 then ⟨133, 128, 79, 128, 20647979994558⟩
                else if idx == 74 then ⟨133, 128, 5, 8, 16072957309700⟩
                else if idx == 75 then ⟨67, 64, 39, 64, 20650441947896⟩
                else ⟨67, 64, 79, 128, 16076561683070⟩
              else
                if idx == 77 then ⟨67, 64, 5, 8, 13783496452049⟩
                else if idx == 78 then ⟨67, 64, 41, 64, 11168067827448⟩
                else if idx == 79 then ⟨135, 128, 77, 128, 20652996658410⟩
                else ⟨135, 128, 39, 64, 16080226749934⟩
          else
            if idx < 89 then
              if idx < 85 then
                if idx == 81 then ⟨17, 16, 19, 32, 20655648276030⟩
                else if idx == 82 then ⟨17, 16, 39, 64, 13790318893855⟩
                else if idx == 83 then ⟨17, 16, 5, 8, 11173706454926⟩
                else ⟨137, 128, 19, 32, 16087746179377⟩
              else
                if idx == 85 then ⟨69, 64, 37, 64, 20663676234974⟩
                else if idx == 86 then ⟨69, 64, 19, 32, 13797514350163⟩
                else if idx == 87 then ⟨69, 64, 39, 64, 11179716452256⟩
                else ⟨139, 128, 37, 64, 16095532012552⟩
            else
              if idx < 93 then
                if idx == 89 then ⟨35, 32, 9, 16, 20671901481308⟩
                else if idx == 90 then ⟨35, 32, 37, 64, 13805105335217⟩
                else if idx == 91 then ⟨35, 32, 19, 32, 11186125521770⟩
                else ⟨71, 64, 35, 64, 20680341578575⟩
              else
                if idx < 95 then
                  if idx == 93 then ⟨71, 64, 9, 16, 13813118779075⟩
                  else ⟨9, 8, 17, 32, 20689017763730⟩
                else
                  if idx == 95 then ⟨9, 8, 35, 64, 13821586610656⟩
                  else if idx == 96 then ⟨73, 64, 33, 64, 20697955541141⟩
                  else ⟨73, 64, 17, 32, 13830546467557⟩
        else
          if idx < 114 then
            if idx < 106 then
              if idx < 102 then
                if idx == 98 then ⟨37, 32, 1, 2, 20707185402939⟩
                else if idx == 99 then ⟨37, 32, 33, 64, 13840042562781⟩
                else if idx == 100 then ⟨75, 64, 31, 64, 20716743705592⟩
                else ⟨75, 64, 1, 2, 13850684075258⟩
              else
                if idx == 102 then ⟨19, 16, 15, 32, 20726673740907⟩
                else if idx == 103 then ⟨19, 16, 31, 64, 13864027623425⟩
                else if idx == 104 then ⟨77, 64, 29, 64, 20738442215719⟩
                else ⟨77, 64, 15, 32, 13877768123187⟩
            else
              if idx < 110 then
                if idx == 106 then ⟨39, 32, 7, 16, 20751742846073⟩
                else if idx == 107 then ⟨39, 32, 29, 64, 13891943955628⟩
                else if idx == 108 then ⟨79, 64, 27, 64, 20765729898086⟩
                else ⟨79, 64, 7, 16, 13906601116596⟩
              else
                if idx == 110 then ⟨5, 4, 13, 32, 20780489551691⟩
                else if idx == 111 then ⟨5, 4, 27, 64, 13921794679057⟩
                else if idx == 112 then ⟨81, 64, 25, 64, 20796500800372⟩
                else ⟨81, 64, 13, 32, 13937590604834⟩
          else
            if idx < 122 then
              if idx < 118 then
                if idx == 114 then ⟨41, 32, 3, 8, 20814753958081⟩
                else if idx == 115 then ⟨41, 32, 25, 64, 13954068005840⟩
                else if idx == 116 then ⟨83, 64, 23, 64, 20833673748888⟩
                else ⟨83, 64, 3, 8, 13971321990530⟩
              else
                if idx == 118 then ⟨21, 16, 11, 32, 20853359344520⟩
                else if idx == 119 then ⟨21, 16, 23, 64, 13989467286945⟩
                else if idx == 120 then ⟨85, 64, 21, 64, 20873934184255⟩
                else ⟨85, 64, 11, 32, 14008642915031⟩
            else
              if idx < 126 then
                if idx == 122 then ⟨43, 32, 5, 16, 20895552484372⟩
                else if idx == 123 then ⟨43, 32, 21, 64, 14029018312894⟩
                else if idx == 124 then ⟨87, 64, 19, 64, 20918407942773⟩
                else ⟨87, 64, 5, 16, 14052715892888⟩
              else
                if idx < 128 then
                  if idx == 126 then ⟨11, 8, 9, 32, 20946487688229⟩
                  else ⟨11, 8, 19, 64, 14077452311554⟩
                else
                  if idx == 128 then ⟨89, 64, 17, 64, 20984523257864⟩
                  else if idx == 129 then ⟨89, 64, 9, 32, 14104785751842⟩
                  else ⟨45, 32, 1, 4, 21008782306245⟩
    else
      if idx < 197 then
        if idx < 164 then
          if idx < 147 then
            if idx < 139 then
              if idx < 135 then
                if idx == 131 then ⟨45, 32, 17, 64, 14141941665052⟩
                else if idx == 132 then ⟨91, 64, 15, 64, 21011616318168⟩
                else if idx == 133 then ⟨91, 64, 1, 4, 14162730722464⟩
                else ⟨23, 16, 7, 32, 20992990380841⟩
              else
                if idx == 135 then ⟨23, 16, 15, 64, 14166382149739⟩
                else if idx == 136 then ⟨93, 64, 13, 64, 20952590477251⟩
                else if idx == 137 then ⟨93, 64, 7, 32, 14153264960583⟩
                else ⟨47, 32, 3, 16, 20891288789149⟩
            else
              if idx < 143 then
                if idx == 139 then ⟨47, 32, 13, 64, 14119273674857⟩
                else if idx == 140 then ⟨95, 64, 11, 64, 20807418252274⟩
                else if idx == 141 then ⟨95, 64, 3, 16, 14063981202627⟩
                else ⟨3, 2, 5, 32, 20696182730336⟩
              else
                if idx == 143 then ⟨3, 2, 11, 64, 13985951234223⟩
                else if idx == 144 then ⟨97, 64, 9, 64, 20556950101238⟩
                else if idx == 145 then ⟨97, 64, 5, 32, 13883615168113⟩
                else ⟨49, 32, 1, 8, 20389567440486⟩
          else
            if idx < 155 then
              if idx < 151 then
                if idx == 147 then ⟨49, 32, 9, 64, 13757920672452⟩
                else if idx == 148 then ⟨99, 64, 7, 64, 20176867784632⟩
                else if idx == 149 then ⟨99, 64, 1, 8, 13601029843026⟩
                else ⟨25, 16, 3, 32, 19908858199187⟩
              else
                if idx == 151 then ⟨25, 16, 7, 64, 13406958811374⟩
                else if idx == 152 then ⟨101, 64, 5, 64, 19575783208326⟩
                else if idx == 153 then ⟨101, 64, 3, 32, 13179377121197⟩
                else ⟨51, 32, 1, 16, 19146629897669⟩
            else
              if idx < 159 then
                if idx == 155 then ⟨51, 32, 5, 64, 12891032359929⟩
                else if idx == 156 then ⟨51, 32, 3, 32, 10706112439536⟩
                else if idx == 157 then ⟨103, 64, 3, 64, 18560875248907⟩
                else ⟨103, 64, 1, 16, 12527526387392⟩
              else
                if idx < 161 then
                  if idx == 159 then ⟨103, 64, 5, 64, 10467289766609⟩
                  else ⟨13, 8, 1, 32, 17690660453148⟩
                else
                  if idx == 161 then ⟨13, 8, 3, 64, 12068213603906⟩
                  else if idx == 162 then ⟨13, 8, 1, 16, 10203003845036⟩
                  else ⟨13, 8, 3, 32, 8300927040678⟩
        else
          if idx < 180 then
            if idx < 172 then
              if idx < 168 then
                if idx == 164 then ⟨105, 64, 1, 64, 16193931178716⟩
                else if idx == 165 then ⟨105, 64, 1, 32, 11523789311880⟩
                else if idx == 166 then ⟨105, 64, 3, 64, 9935189446425⟩
                else ⟨53, 32, 1, 64, 11322219579347⟩
              else
                if idx == 168 then ⟨53, 32, 1, 32, 9883273900811⟩
                else if idx == 169 then ⟨53, 32, 1, 16, 8238838216840⟩
                else if idx == 170 then ⟨53, 32, 3, 32, 7176193059010⟩
                else ⟨53, 32, 1, 8, 6356152963512⟩
            else
              if idx < 176 then
                if idx == 172 then ⟨53, 32, 5, 32, 5702689874709⟩
                else if idx == 173 then ⟨107, 64, 1, 64, 9945996775006⟩
                else if idx == 174 then ⟨27, 16, 1, 32, 8366352136428⟩
                else ⟨27, 16, 1, 16, 7307824111073⟩
              else
                if idx == 176 then ⟨27, 16, 3, 32, 6492267795986⟩
                else if idx == 177 then ⟨27, 16, 1, 8, 5843126912265⟩
                else if idx == 178 then ⟨27, 16, 5, 32, 5273269543079⟩
                else ⟨27, 16, 3, 16, 4761877814464⟩
          else
            if idx < 188 then
              if idx < 184 then
                if idx == 180 then ⟨55, 32, 1, 32, 7431439671779⟩
                else if idx == 181 then ⟨55, 32, 1, 16, 6619972849820⟩
                else if idx == 182 then ⟨55, 32, 3, 32, 5974757756822⟩
                else ⟨55, 32, 1, 8, 5409189362888⟩
              else
                if idx == 184 then ⟨55, 32, 5, 32, 4902435777277⟩
                else if idx == 185 then ⟨55, 32, 3, 16, 4453475239549⟩
                else if idx == 186 then ⟨55, 32, 7, 32, 4035975032615⟩
                else ⟨7, 4, 1, 32, 6740012297695⟩
            else
              if idx < 192 then
                if idx == 188 then ⟨7, 4, 1, 16, 6098373115010⟩
                else if idx == 189 then ⟨7, 4, 3, 32, 5536711375393⟩
                else if idx == 190 then ⟨7, 4, 1, 8, 5034180289685⟩
                else ⟨7, 4, 5, 32, 4589485043439⟩
              else
                if idx < 194 then
                  if idx == 192 then ⟨7, 4, 3, 16, 4176577526896⟩
                  else ⟨7, 4, 7, 32, 3787942698078⟩
                else
                  if idx == 194 then ⟨7, 4, 1, 4, 3434216186014⟩
                  else if idx == 195 then ⟨57, 32, 1, 32, 6214672227632⟩
                  else ⟨57, 32, 1, 16, 5656578727436⟩
      else
        if idx < 230 then
          if idx < 213 then
            if idx < 205 then
              if idx < 201 then
                if idx == 197 then ⟨57, 32, 3, 32, 5157902666425⟩
                else if idx == 198 then ⟨57, 32, 1, 8, 4717091741537⟩
                else if idx == 199 then ⟨57, 32, 5, 32, 4308364166545⟩
                else ⟨57, 32, 3, 16, 3924241035327⟩
              else
                if idx == 201 then ⟨57, 32, 7, 32, 3575066744244⟩
                else if idx == 202 then ⟨57, 32, 1, 4, 3252858913125⟩
                else if idx == 203 then ⟨29, 16, 1, 32, 5769449819510⟩
                else ⟨29, 16, 1, 16, 5274302692022⟩
            else
              if idx < 209 then
                if idx == 205 then ⟨29, 16, 3, 32, 4837038916586⟩
                else if idx == 206 then ⟨29, 16, 1, 8, 4432126443919⟩
                else if idx == 207 then ⟨29, 16, 5, 32, 4052118939789⟩
                else ⟨29, 16, 3, 16, 3707086062823⟩
              else
                if idx == 209 then ⟨29, 16, 7, 32, 3389084269604⟩
                else if idx == 210 then ⟨29, 16, 1, 4, 3086906620699⟩
                else if idx == 211 then ⟨59, 32, 1, 32, 5384001467070⟩
                else ⟨59, 32, 1, 16, 4949985359585⟩
          else
            if idx < 221 then
              if idx < 217 then
                if idx == 213 then ⟨59, 32, 3, 32, 4548564305052⟩
                else if idx == 214 then ⟨59, 32, 1, 8, 4172321447119⟩
                else if idx == 215 then ⟨59, 32, 5, 32, 3831066966303⟩
                else ⟨59, 32, 3, 16, 3516893429490⟩
              else
                if idx == 217 then ⟨59, 32, 7, 32, 3218747105345⟩
                else if idx == 218 then ⟨59, 32, 1, 4, 2934158872798⟩
                else if idx == 219 then ⟨15, 8, 1, 32, 5056516805479⟩
                else ⟨15, 8, 1, 16, 4658298997524⟩
            else
              if idx < 225 then
                if idx == 221 then ⟨15, 8, 3, 32, 4285508647433⟩
                else if idx == 222 then ⟨15, 8, 1, 8, 3947710587199⟩
                else if idx == 223 then ⟨15, 8, 5, 32, 3637031086496⟩
                else ⟨15, 8, 3, 16, 3342559849696⟩
              else
                if idx < 227 then
                  if idx == 225 then ⟨15, 8, 7, 32, 3061840942469⟩
                  else ⟨15, 8, 1, 4, 2792803373821⟩
                else
                  if idx == 227 then ⟨15, 8, 9, 32, 2533674978769⟩
                  else if idx == 228 then ⟨61, 32, 1, 32, 4761883813331⟩
                  else ⟨61, 32, 1, 16, 4392267440255⟩
        else
          if idx < 246 then
            if idx < 238 then
              if idx < 234 then
                if idx == 230 then ⟨61, 32, 3, 32, 4057639232959⟩
                else if idx == 231 then ⟨61, 32, 1, 8, 3750157023494⟩
                else if idx == 232 then ⟨61, 32, 5, 32, 3459045096502⟩
                else ⟨61, 32, 3, 16, 3181859096587⟩
              else
                if idx == 234 then ⟨61, 32, 7, 32, 2916540667011⟩
                else if idx == 235 then ⟨61, 32, 1, 4, 2661331446291⟩
                else if idx == 236 then ⟨31, 16, 1, 32, 4493121389968⟩
                else ⟨31, 16, 1, 16, 4161407144949⟩
            else
              if idx < 242 then
                if idx == 238 then ⟨31, 16, 3, 32, 3856857863346⟩
                else if idx == 239 then ⟨31, 16, 1, 8, 3568824357104⟩
                else if idx == 240 then ⟨31, 16, 5, 32, 3294872485380⟩
                else ⟨31, 16, 3, 16, 3032955020696⟩
              else
                if idx == 242 then ⟨31, 16, 7, 32, 2781325742092⟩
                else if idx == 243 then ⟨63, 32, 1, 32, 4259509541933⟩
                else if idx == 244 then ⟨63, 32, 1, 16, 3957656920670⟩
                else ⟨63, 32, 3, 32, 3672451158684⟩
          else
            if idx < 254 then
              if idx < 250 then
                if idx == 246 then ⟨63, 32, 1, 8, 3401467165718⟩
                else if idx == 247 then ⟨63, 32, 5, 32, 3142667562069⟩
                else if idx == 248 then ⟨63, 32, 3, 16, 2894316853933⟩
                else ⟨2, 1, 1, 32, 4053022503379⟩
              else
                if idx == 250 then ⟨2, 1, 1, 16, 3770420077671⟩
                else if idx == 251 then ⟨2, 1, 3, 32, 3502165944477⟩
                else if idx == 252 then ⟨2, 1, 1, 8, 3246231474954⟩
                else ⟨2, 1, 5, 32, 3000890694998⟩
            else
              if idx < 258 then
                if idx == 254 then ⟨65, 32, 1, 32, 3863174370183⟩
                else if idx == 255 then ⟨65, 32, 1, 16, 3597436672895⟩
                else if idx == 256 then ⟨65, 32, 3, 32, 3344141028148⟩
                else ⟨65, 32, 1, 8, 3101569944707⟩
              else
                if idx < 260 then
                  if idx == 258 then ⟨33, 16, 1, 32, 3687699269268⟩
                  else ⟨33, 16, 1, 16, 3436839201380⟩
                else
                  if idx == 260 then ⟨33, 16, 3, 32, 3196822340926⟩
                  else if idx == 261 then ⟨67, 32, 1, 32, 3524724156964⟩
                  else ⟨67, 32, 1, 16, 3287067700837⟩
  else ⟨2, 1, 2, 1, 0⟩

def extRowCheck (idx : Nat) : Bool :=
  let r := extRow idx
  let zs1 := extNodesGen r.xn r.xd r.yn r.yd
  let zs2 := extNodesGen r.yn r.yd r.xn r.xd
  extListCheck r.xn r.xd r.yn r.yd zs1 &&
  extListCheck r.yn r.yd r.xn r.xd zs2 &&
  decide (0 < r.xn ∧ 0 < r.xd ∧ 0 < r.yn ∧ 0 < r.yd ∧
    33 * r.xd * r.yd < 20 * (r.xn * r.yd + r.yn * r.xd) ∧
    r.lb ≤ extTotalCEval r.xn r.xd r.yn r.yd zs1 zs2)

theorem extTable_valid_0 : allRange extRowCheck 8 0 66 = true := by decide +kernel
theorem extTable_valid_1 : allRange extRowCheck 8 66 66 = true := by decide +kernel
theorem extTable_valid_2 : allRange extRowCheck 8 132 66 = true := by decide +kernel
theorem extTable_valid_3 : allRange extRowCheck 8 198 65 = true := by decide +kernel

def extLexLt (xn1 xd1 yn1 yd1 xn2 xd2 yn2 yd2 : Nat) : Bool :=
  let c1 := xn1 * xd2
  let c2 := xn2 * xd1
  if c1 < c2 then true
  else if c1 > c2 then false
  else yn1 * yd2 < yn2 * yd1

def lookupExtRec : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _, _, _, _ => lo
  | fuel + 1, lo, hi, xn, xd, yn, yd =>
      if hi ≤ lo then lo
      else
        let mid := (lo + hi) / 2
        let rm := extRow mid
        if extLexLt rm.xn rm.xd rm.yn rm.yd xn xd yn yd then
          lookupExtRec fuel (mid + 1) hi xn xd yn yd
        else
          lookupExtRec fuel lo mid xn xd yn yd

def lookupExt (xn xd yn yd : Nat) : Nat := lookupExtRec 9 0 262 xn xd yn yd

lemma extRow_sound {idx : Nat} (hidx : idx < extCount) :
    let r := extRow idx
    let x : ℝ := (r.xn : ℝ) / r.xd
    let y : ℝ := (r.yn : ℝ) / r.yd
    0 < x ∧ 0 < y ∧ rVal < x + y ∧
      ((r.lb : Nat) : ℝ) / opScale ≤ ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) x y := by
  have hrow : extRowCheck idx = true := by
    by_cases h0 : idx < 66
    · exact allRange_spec extRowCheck 7 0 66 (by norm_num) extTable_valid_0 idx (Nat.zero_le _) h0
    · by_cases h1 : idx < 132
      · exact allRange_spec extRowCheck 7 66 66 (by norm_num) extTable_valid_1 idx (by omega) (by omega)
      · by_cases h2 : idx < 198
        · exact allRange_spec extRowCheck 7 132 66 (by norm_num) extTable_valid_2 idx (by omega) (by omega)
        · exact allRange_spec extRowCheck 7 198 65 (by norm_num) extTable_valid_3 idx (by omega) (by dsimp [extCount] at hidx; omega)
  unfold extRowCheck at hrow
  simp only [Bool.and_eq_true, decide_eq_true_iff] at hrow
  rcases hrow with ⟨⟨hv1, hv2⟩, hx, hxd, hy, hyd, hxy, hlb⟩
  have hxdR : (0 : ℝ) < (extRow idx).xd := Nat.cast_pos.mpr hxd
  have hydR : (0 : ℝ) < (extRow idx).yd := Nat.cast_pos.mpr hyd
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hrxy : rVal < ((extRow idx).xn : ℝ) / (extRow idx).xd + ((extRow idx).yn : ℝ) / (extRow idx).yd := by
    dsimp [rVal]
    have hsum : ((extRow idx).xn : ℝ) / (extRow idx).xd + ((extRow idx).yn : ℝ) / (extRow idx).yd =
        (((extRow idx).xn * (extRow idx).yd + (extRow idx).yn * (extRow idx).xd : Nat) : ℝ) /
          (((extRow idx).xd * (extRow idx).yd : Nat) : ℝ) := by
      push_cast; field_simp [hxdR.ne', hydR.ne']
    rw [hsum, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have h := Nat.cast_lt (α := ℝ).mpr hxy; push_cast at h ⊢; linarith
  have hmain := extTotalCEval_sound hx hxd hy hyd hxy _ _ hv1 hv2
  refine ⟨by positivity, by positivity, hrxy, ?_⟩
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlb) hsc.le) hmain

lemma extRow_antitone_sound {idx : Nat} (hidx : idx < extCount) {x y : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hxy : rVal < x + y)
    (hxle : x ≤ ((extRow idx).xn : ℝ) / (extRow idx).xd)
    (hyle : y ≤ ((extRow idx).yn : ℝ) / (extRow idx).yd) :
    (((extRow idx).lb : Nat) : ℝ) / opScale ≤ ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) x y := by
  obtain ⟨hx1, hy1, hxy1, hlb⟩ := extRow_sound hidx
  refine le_trans hlb ?_
  rw [aOp_kRad_exterior hx0 hy0 hxy, aOp_kRad_exterior hx1 hy1 hxy1]
  have h1 := extLine_antitone hx0 hxle hy0 hyle hxy
  have h2 := extLine_antitone hy0 hyle hx0 hxle (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [cRadNum, coeffDen]; positivity)

end C47aHardyLittlewoodUB

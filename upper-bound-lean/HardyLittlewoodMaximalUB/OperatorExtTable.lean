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

def extCount : Nat := 451

def extRow (idx : Nat) : ExtRow :=
  if idx < 451 then
    if idx < 225 then
      if idx < 112 then
        if idx < 56 then
          if idx < 28 then
            if idx < 14 then
              if idx < 7 then
                if idx < 3 then
                  if idx == 0 then ⟨53, 64, 53, 64, 20808997825033⟩
                  else if idx == 1 then ⟨107, 128, 53, 64, 16184831523928⟩
                  else ⟨27, 32, 13, 16, 20809199161343⟩
                else
                  if idx < 5 then
                    if idx == 3 then ⟨27, 32, 53, 64, 13876735082287⟩
                    else ⟨27, 32, 27, 32, 11230795117007⟩
                  else
                    if idx == 5 then ⟨109, 128, 13, 16, 16185112635611⟩
                    else ⟨55, 64, 51, 64, 20809804838628⟩
              else
                if idx < 10 then
                  if idx == 7 then ⟨55, 64, 13, 16, 13877286647824⟩
                  else if idx == 8 then ⟨55, 64, 53, 64, 11230950480768⟩
                  else ⟨7, 8, 25, 32, 20811005020045⟩
                else
                  if idx < 12 then
                    if idx == 10 then ⟨7, 8, 51, 64, 13878590840068⟩
                    else ⟨7, 8, 13, 16, 11231802663280⟩
                  else
                    if idx == 12 then ⟨57, 64, 49, 64, 20812603772841⟩
                    else ⟨57, 64, 25, 32, 13880260820475⟩
            else
              if idx < 21 then
                if idx < 17 then
                  if idx == 14 then ⟨57, 64, 51, 64, 11233130072785⟩
                  else if idx == 15 then ⟨29, 32, 3, 4, 20814554273509⟩
                  else ⟨29, 32, 49, 64, 13882298950919⟩
                else
                  if idx < 19 then
                    if idx == 17 then ⟨29, 32, 25, 32, 11234845739278⟩
                    else ⟨59, 64, 47, 64, 20816866015573⟩
                  else
                    if idx == 19 then ⟨59, 64, 3, 4, 13884710523935⟩
                    else ⟨15, 16, 23, 32, 20819551752022⟩
              else
                if idx < 24 then
                  if idx == 21 then ⟨15, 16, 47, 64, 13887503855504⟩
                  else if idx == 22 then ⟨121, 128, 23, 32, 16197072993399⟩
                  else ⟨243, 256, 45, 64, 27243121975963⟩
                else
                  if idx < 26 then
                    if idx == 24 then ⟨61, 64, 45, 64, 20822627711177⟩
                    else ⟨61, 64, 91, 128, 16198828124358⟩
                  else
                    if idx == 26 then ⟨245, 256, 89, 128, 27245182850184⟩
                    else ⟨245, 256, 45, 64, 17989823512614⟩
          else
            if idx < 42 then
              if idx < 35 then
                if idx < 31 then
                  if idx == 28 then ⟨123, 128, 89, 128, 20824318113015⟩
                  else if idx == 29 then ⟨123, 128, 45, 64, 16200686809657⟩
                  else ⟨247, 256, 11, 16, 27247338081057⟩
                else
                  if idx < 33 then
                    if idx == 31 then ⟨247, 256, 89, 128, 17991630843026⟩
                    else ⟨31, 32, 175, 256, 27248451659134⟩
                  else
                    if idx == 33 then ⟨31, 32, 11, 16, 20826249912747⟩
                    else ⟨31, 32, 89, 128, 16202651153126⟩
              else
                if idx < 38 then
                  if idx == 35 then ⟨31, 32, 45, 64, 13894285073368⟩
                  else if idx == 36 then ⟨31, 32, 23, 32, 11245731701686⟩
                  else ⟨249, 256, 87, 128, 27249589550586⟩
                else
                  if idx < 40 then
                    if idx == 38 then ⟨249, 256, 11, 16, 17993779290401⟩
                    else ⟨125, 128, 87, 128, 20828302886473⟩
                  else
                    if idx == 40 then ⟨125, 128, 11, 16, 16204723501819⟩
                    else ⟨251, 256, 43, 64, 27251939379604⟩
            else
              if idx < 49 then
                if idx < 45 then
                  if idx == 42 then ⟨251, 256, 87, 128, 17996042583312⟩
                  else if idx == 43 then ⟨63, 64, 43, 64, 20830443083099⟩
                  else ⟨63, 64, 87, 128, 16206906456712⟩
                else
                  if idx < 47 then
                    if idx == 45 then ⟨63, 64, 11, 16, 13898306246109⟩
                    else ⟨63, 64, 45, 64, 11249916276116⟩
                  else
                    if idx == 47 then ⟨253, 256, 85, 128, 27254389937846⟩
                    else ⟨253, 256, 43, 64, 17998423135288⟩
              else
                if idx < 52 then
                  if idx == 49 then ⟨127, 128, 85, 128, 20832673095894⟩
                  else if idx == 50 then ⟨127, 128, 43, 64, 16209202884381⟩
                  else ⟨255, 256, 21, 32, 27256943855504⟩
                else
                  if idx < 54 then
                    if idx == 52 then ⟨255, 256, 85, 128, 18000923639197⟩
                    else ⟨1, 1, 21, 32, 20835283897288⟩
                  else
                    if idx == 54 then ⟨1, 1, 85, 128, 16211615930026⟩
                    else ⟨1, 1, 43, 64, 13902877188499⟩
        else
          if idx < 84 then
            if idx < 70 then
              if idx < 63 then
                if idx < 59 then
                  if idx == 56 then ⟨1, 1, 11, 16, 11254739178102⟩
                  else if idx == 57 then ⟨257, 256, 21, 32, 18003547080124⟩
                  else ⟨129, 128, 83, 128, 20838081520675⟩
                else
                  if idx < 61 then
                    if idx == 59 then ⟨129, 128, 21, 32, 16214294992645⟩
                    else ⟨259, 256, 41, 64, 27262373669341⟩
                  else
                    if idx == 61 then ⟨65, 64, 41, 64, 20840998994871⟩
                    else ⟨65, 64, 83, 128, 16217172617337⟩
              else
                if idx < 66 then
                  if idx == 63 then ⟨65, 64, 21, 32, 13908016068553⟩
                  else if idx == 64 then ⟨65, 64, 43, 64, 11260002727553⟩
                  else ⟨131, 128, 81, 128, 20844039544795⟩
                else
                  if idx < 68 then
                    if idx == 66 then ⟨131, 128, 41, 64, 16220148773489⟩
                    else ⟨263, 256, 5, 8, 27268255590599⟩
                  else
                    if idx == 68 then ⟨33, 32, 5, 8, 20847206720590⟩
                    else ⟨33, 32, 81, 128, 16223226465699⟩
            else
              if idx < 77 then
                if idx < 73 then
                  if idx == 70 then ⟨33, 32, 21, 32, 11265974788642⟩
                  else if idx == 71 then ⟨133, 128, 79, 128, 20850504415511⟩
                  else ⟨133, 128, 5, 8, 16226408974116⟩
                else
                  if idx < 75 then
                    if idx == 73 then ⟨67, 64, 39, 64, 20853936886284⟩
                    else ⟨67, 64, 5, 8, 13920207001177⟩
                  else
                    if idx == 75 then ⟨67, 64, 41, 64, 11272416112271⟩
                    else ⟨135, 128, 39, 64, 16233103034783⟩
              else
                if idx < 80 then
                  if idx == 77 then ⟨17, 16, 19, 32, 20861225134748⟩
                  else if idx == 78 then ⟨17, 16, 39, 64, 13927289132641⟩
                  else ⟨137, 128, 19, 32, 16240263351172⟩
                else
                  if idx < 82 then
                    if idx == 80 then ⟨69, 64, 37, 64, 20869591201201⟩
                    else ⟨69, 64, 19, 32, 13934952351536⟩
                  else
                    if idx == 82 then ⟨139, 128, 37, 64, 16247927920417⟩
                    else ⟨35, 32, 9, 16, 20878459003863⟩
          else
            if idx < 98 then
              if idx < 91 then
                if idx < 87 then
                  if idx == 84 then ⟨35, 32, 37, 64, 13943510192960⟩
                  else if idx == 85 then ⟨141, 128, 9, 16, 16256141124822⟩
                  else ⟨71, 64, 35, 64, 20887869981568⟩
                else
                  if idx < 89 then
                    if idx == 87 then ⟨71, 64, 9, 16, 13952699140530⟩
                    else ⟨143, 128, 35, 64, 16265348802339⟩
                  else
                    if idx == 89 then ⟨9, 8, 17, 32, 20897873024332⟩
                    else ⟨9, 8, 35, 64, 13962484026394⟩
              else
                if idx < 94 then
                  if idx == 91 then ⟨145, 128, 17, 32, 16276396403774⟩
                  else if idx == 92 then ⟨73, 64, 33, 64, 20908525638057⟩
                  else ⟨73, 64, 17, 32, 13972916448072⟩
                else
                  if idx < 96 then
                    if idx == 94 then ⟨147, 128, 33, 64, 16288061376362⟩
                    else ⟨37, 32, 1, 2, 20919895370986⟩
                  else
                    if idx == 96 then ⟨37, 32, 33, 64, 13984056768032⟩
                    else ⟨75, 64, 31, 64, 20932586231607⟩
            else
              if idx < 105 then
                if idx < 101 then
                  if idx == 98 then ⟨75, 64, 1, 2, 13996092860187⟩
                  else if idx == 99 then ⟨19, 16, 15, 32, 20946326168697⟩
                  else ⟨19, 16, 31, 64, 14009353325189⟩
                else
                  if idx < 103 then
                    if idx == 101 then ⟨77, 64, 29, 64, 20961162668196⟩
                    else ⟨77, 64, 15, 32, 14023377837461⟩
                  else
                    if idx == 103 then ⟨39, 32, 7, 16, 20977128734298⟩
                    else ⟨39, 32, 29, 64, 14038716240819⟩
              else
                if idx < 108 then
                  if idx == 105 then ⟨79, 64, 27, 64, 20994105396914⟩
                  else if idx == 106 then ⟨79, 64, 7, 16, 14055074268688⟩
                  else ⟨5, 4, 13, 32, 21012221356304⟩
                else
                  if idx < 110 then
                    if idx == 108 then ⟨5, 4, 27, 64, 14072571151830⟩
                    else ⟨81, 64, 25, 64, 21031711465619⟩
                  else
                    if idx == 110 then ⟨81, 64, 13, 32, 14091933628859⟩
                    else ⟨41, 32, 3, 8, 21052859841409⟩
      else
        if idx < 168 then
          if idx < 140 then
            if idx < 126 then
              if idx < 119 then
                if idx < 115 then
                  if idx == 112 then ⟨41, 32, 25, 64, 14112889305560⟩
                  else if idx == 113 then ⟨83, 64, 23, 64, 21075444543200⟩
                  else ⟨83, 64, 3, 8, 14135144683792⟩
                else
                  if idx < 117 then
                    if idx == 115 then ⟨21, 16, 11, 32, 21099691714767⟩
                    else ⟨21, 16, 23, 64, 14158882883371⟩
                  else
                    if idx == 117 then ⟨85, 64, 21, 64, 21126349974125⟩
                    else ⟨85, 64, 11, 32, 14184325341455⟩
              else
                if idx < 122 then
                  if idx == 119 then ⟨43, 32, 5, 16, 21154895908035⟩
                  else if idx == 120 then ⟨43, 32, 21, 64, 14211741518129⟩
                  else ⟨87, 64, 19, 64, 21185674259031⟩
                else
                  if idx < 124 then
                    if idx == 122 then ⟨87, 64, 5, 16, 14241794269967⟩
                    else ⟨11, 8, 9, 32, 21219789855825⟩
                  else
                    if idx == 124 then ⟨11, 8, 19, 64, 14274211735110⟩
                    else ⟨89, 64, 17, 64, 21255105818762⟩
            else
              if idx < 133 then
                if idx < 129 then
                  if idx == 126 then ⟨89, 64, 9, 32, 14309944651960⟩
                  else if idx == 127 then ⟨45, 32, 1, 4, 21272820821246⟩
                  else ⟨45, 32, 17, 64, 14345425272225⟩
                else
                  if idx < 131 then
                    if idx == 129 then ⟨91, 64, 15, 64, 21271142011843⟩
                    else ⟨91, 64, 1, 4, 14362511881198⟩
                  else
                    if idx == 131 then ⟨23, 16, 7, 32, 21249064463205⟩
                    else ⟨23, 16, 15, 64, 14360908069933⟩
              else
                if idx < 136 then
                  if idx == 133 then ⟨93, 64, 13, 64, 21205427127201⟩
                  else if idx == 134 then ⟨93, 64, 7, 32, 14340466939966⟩
                  else ⟨47, 32, 3, 16, 21139893784499⟩
                else
                  if idx < 138 then
                    if idx == 136 then ⟨47, 32, 13, 64, 14300114896310⟩
                    else ⟨95, 64, 11, 64, 21050879088519⟩
                  else
                    if idx == 138 then ⟨95, 64, 3, 16, 14240580288625⟩
                    else ⟨3, 2, 5, 32, 20936633167746⟩
          else
            if idx < 154 then
              if idx < 147 then
                if idx < 143 then
                  if idx == 140 then ⟨3, 2, 11, 64, 14159484907561⟩
                  else if idx == 141 then ⟨193, 128, 19, 128, 20868646831594⟩
                  else ⟨193, 128, 5, 32, 16334797232818⟩
                else
                  if idx < 145 then
                    if idx == 143 then ⟨97, 64, 9, 64, 20793191519829⟩
                    else ⟨97, 64, 5, 32, 14054282190578⟩
                  else
                    if idx == 145 then ⟨97, 64, 11, 64, 11554093299493⟩
                    else ⟨195, 128, 17, 128, 20709551246188⟩
              else
                if idx < 150 then
                  if idx == 147 then ⟨195, 128, 9, 64, 16198029605683⟩
                  else if idx == 148 then ⟨49, 32, 1, 8, 20616256236080⟩
                  else ⟨49, 32, 17, 128, 16117616421424⟩
                else
                  if idx < 152 then
                    if idx == 150 then ⟨49, 32, 9, 64, 13923309167918⟩
                    else ⟨49, 32, 5, 32, 11459319703112⟩
                  else
                    if idx == 152 then ⟨197, 128, 15, 128, 20512925197462⟩
                    else ⟨197, 128, 1, 8, 16028727615933⟩
            else
              if idx < 161 then
                if idx < 157 then
                  if idx == 154 then ⟨99, 64, 7, 64, 20399203828865⟩
                  else if idx == 155 then ⟨99, 64, 1, 8, 13762538041875⟩
                  else ⟨99, 64, 9, 64, 11342916784477⟩
                else
                  if idx < 159 then
                    if idx == 157 then ⟨199, 128, 7, 64, 15822576231008⟩
                    else ⟨25, 16, 3, 32, 20129024220972⟩
                  else
                    if idx == 159 then ⟨25, 16, 13, 128, 15701509705424⟩
                    else ⟨25, 16, 7, 64, 13566164267526⟩
              else
                if idx < 164 then
                  if idx == 161 then ⟨25, 16, 1, 8, 11201003514176⟩
                  else if idx == 162 then ⟨25, 16, 5, 32, 8796446511098⟩
                  else ⟨25, 16, 3, 16, 7397638200546⟩
                else
                  if idx < 166 then
                    if idx == 164 then ⟨201, 128, 11, 128, 19969530120860⟩
                    else ⟨201, 128, 3, 32, 15567136524002⟩
                  else
                    if idx == 166 then ⟨201, 128, 7, 64, 12098570539786⟩
                    else ⟨101, 64, 5, 64, 19789709260988⟩
        else
          if idx < 196 then
            if idx < 182 then
              if idx < 175 then
                if idx < 171 then
                  if idx == 168 then ⟨101, 64, 11, 128, 15416999755289⟩
                  else if idx == 169 then ⟨101, 64, 3, 32, 13327487428261⟩
                  else ⟨101, 64, 7, 64, 11029753428766⟩
                else
                  if idx < 173 then
                    if idx == 171 then ⟨203, 128, 9, 128, 19585292734308⟩
                    else ⟨203, 128, 5, 64, 15249255685357⟩
                  else
                    if idx == 173 then ⟨203, 128, 11, 128, 13188202134965⟩
                    else ⟨203, 128, 3, 32, 11876677967256⟩
              else
                if idx < 178 then
                  if idx == 175 then ⟨51, 32, 1, 16, 19351647784980⟩
                  else if idx == 176 then ⟨51, 32, 9, 128, 15059431340888⟩
                  else ⟨51, 32, 5, 64, 13034402204672⟩
                else
                  if idx < 180 then
                    if idx == 178 then ⟨51, 32, 3, 32, 10825738501116⟩
                    else ⟨51, 32, 1, 8, 8612803273496⟩
                  else
                    if idx == 180 then ⟨51, 32, 5, 32, 7323250234797⟩
                    else ⟨205, 128, 7, 128, 19079676652316⟩
            else
              if idx < 189 then
                if idx < 185 then
                  if idx == 182 then ⟨205, 128, 1, 16, 14844871227560⟩
                  else if idx == 183 then ⟨205, 128, 9, 128, 12861467088162⟩
                  else ⟨205, 128, 5, 64, 11607869164306⟩
                else
                  if idx < 187 then
                    if idx == 185 then ⟨103, 64, 3, 64, 18758861585469⟩
                    else ⟨103, 64, 7, 128, 14597978310663⟩
                  else
                    if idx == 187 then ⟨103, 64, 1, 16, 12667408301951⟩
                    else ⟨103, 64, 5, 64, 10585649815596⟩
              else
                if idx < 192 then
                  if idx == 189 then ⟨413, 256, 3, 64, 16012508820795⟩
                  else if idx == 190 then ⟨207, 128, 5, 128, 18369052916180⟩
                  else ⟨207, 128, 3, 64, 14312314435455⟩
                else
                  if idx < 194 then
                    if idx == 192 then ⟨207, 128, 7, 128, 12448906493660⟩
                    else ⟨207, 128, 1, 16, 11283579523216⟩
                  else
                    if idx == 194 then ⟨415, 256, 5, 128, 15648206749944⟩
                    else ⟨13, 8, 1, 32, 17882390748995⟩
          else
            if idx < 210 then
              if idx < 203 then
                if idx < 199 then
                  if idx == 196 then ⟨13, 8, 5, 128, 13974589587917⟩
                  else if idx == 197 then ⟨13, 8, 3, 64, 12203815214719⟩
                  else ⟨13, 8, 1, 16, 10310913027047⟩
                else
                  if idx < 201 then
                    if idx == 199 then ⟨13, 8, 3, 32, 8394611084378⟩
                    else ⟨13, 8, 1, 8, 7241910869094⟩
                  else
                    if idx == 201 then ⟨13, 8, 5, 32, 6382572599335⟩
                    else ⟨417, 256, 1, 32, 15202403884821⟩
              else
                if idx < 206 then
                  if idx == 203 then ⟨417, 256, 5, 128, 12805674162321⟩
                  else if idx == 204 then ⟨209, 128, 3, 128, 17248820137778⟩
                  else ⟨209, 128, 1, 32, 13573244132674⟩
                else
                  if idx < 208 then
                    if idx == 206 then ⟨209, 128, 5, 128, 11931378168315⟩
                    else ⟨209, 128, 3, 64, 10904943425847⟩
                  else
                    if idx == 208 then ⟨419, 256, 3, 128, 14641398288982⟩
                    else ⟨419, 256, 1, 32, 12457257091626⟩
            else
              if idx < 217 then
                if idx < 213 then
                  if idx == 210 then ⟨105, 64, 1, 64, 16364825089947⟩
                  else if idx == 211 then ⟨105, 64, 5, 256, 14307395627146⟩
                  else ⟨105, 64, 3, 128, 13102246526414⟩
                else
                  if idx < 215 then
                    if idx == 213 then ⟨105, 64, 1, 32, 11644024192425⟩
                    else ⟨105, 64, 3, 64, 10037578763614⟩
                  else
                    if idx == 215 then ⟨421, 256, 1, 64, 13943654803412⟩
                    else ⟨421, 256, 5, 256, 12856841976323⟩
              else
                if idx < 221 then
                  if idx < 219 then
                    if idx == 217 then ⟨421, 256, 3, 128, 12098081166863⟩
                    else ⟨211, 128, 1, 128, 15149724082631⟩
                  else
                    if idx == 219 then ⟨211, 128, 1, 64, 12662004189720⟩
                    else ⟨211, 128, 3, 128, 11425092436638⟩
                else
                  if idx < 223 then
                    if idx == 221 then ⟨211, 128, 1, 32, 10590681780213⟩
                    else ⟨53, 32, 1, 64, 11440982954065⟩
                  else
                    if idx == 223 then ⟨53, 32, 1, 32, 9984366329434⟩
                    else ⟨53, 32, 1, 16, 8328889701687⟩
    else
      if idx < 338 then
        if idx < 281 then
          if idx < 253 then
            if idx < 239 then
              if idx < 232 then
                if idx < 228 then
                  if idx == 225 then ⟨53, 32, 3, 32, 7262440194807⟩
                  else if idx == 226 then ⟨53, 32, 1, 8, 6446190019015⟩
                  else ⟨53, 32, 5, 32, 5775321535235⟩
                else
                  if idx < 230 then
                    if idx == 228 then ⟨107, 64, 1, 64, 10046514886863⟩
                    else ⟨27, 16, 1, 32, 8455188877598⟩
                  else
                    if idx == 230 then ⟨27, 16, 1, 16, 7392780024365⟩
                    else ⟨27, 16, 3, 32, 6580826653427⟩
              else
                if idx < 235 then
                  if idx == 232 then ⟨27, 16, 1, 8, 5914441322216⟩
                  else if idx == 233 then ⟨27, 16, 5, 32, 5346052941596⟩
                  else ⟨27, 16, 3, 16, 4838712416110⟩
                else
                  if idx < 237 then
                    if idx == 235 then ⟨55, 32, 1, 32, 7515190299828⟩
                    else ⟨55, 32, 1, 16, 6707152391990⟩
                  else
                    if idx == 237 then ⟨55, 32, 3, 32, 6044845759401⟩
                    else ⟨55, 32, 1, 8, 5480650223500⟩
            else
              if idx < 246 then
                if idx < 242 then
                  if idx == 239 then ⟨55, 32, 5, 32, 4977790479698⟩
                  else if idx == 240 then ⟨55, 32, 3, 16, 4524202342408⟩
                  else ⟨55, 32, 7, 32, 4109892267146⟩
                else
                  if idx < 244 then
                    if idx == 242 then ⟨7, 4, 1, 32, 6825902100511⟩
                    else ⟨7, 4, 1, 16, 6167316749031⟩
                  else
                    if idx == 244 then ⟨7, 4, 3, 32, 5606939028882⟩
                    else ⟨7, 4, 1, 8, 5108155824481⟩
              else
                if idx < 249 then
                  if idx == 246 then ⟨7, 4, 5, 32, 4658842346055⟩
                  else if idx == 247 then ⟨7, 4, 3, 16, 4248996742316⟩
                  else ⟨7, 4, 7, 32, 3867880990932⟩
                else
                  if idx < 251 then
                    if idx == 249 then ⟨7, 4, 1, 4, 3513777084850⟩
                    else ⟨57, 32, 1, 32, 6282545810846⟩
                  else
                    if idx == 251 then ⟨57, 32, 1, 16, 5725654015873⟩
                    else ⟨57, 32, 3, 32, 5230590121378⟩
          else
            if idx < 267 then
              if idx < 260 then
                if idx < 256 then
                  if idx == 253 then ⟨57, 32, 1, 8, 4785171323244⟩
                  else if idx == 254 then ⟨57, 32, 5, 32, 4379386933616⟩
                  else ⟨57, 32, 3, 16, 4002565509989⟩
                else
                  if idx < 258 then
                    if idx == 256 then ⟨57, 32, 7, 32, 3652927110259⟩
                    else ⟨57, 32, 1, 4, 3324236488532⟩
                  else
                    if idx == 258 then ⟨29, 16, 1, 32, 5837446121381⟩
                    else ⟨29, 16, 1, 16, 5345784684478⟩
              else
                if idx < 263 then
                  if idx == 260 then ⟨29, 16, 3, 32, 4903924144734⟩
                  else if idx == 261 then ⟨29, 16, 1, 8, 4501844641327⟩
                  else ⟨29, 16, 5, 32, 4128936338270⟩
                else
                  if idx < 265 then
                    if idx == 263 then ⟨29, 16, 3, 16, 3783360062681⟩
                    else ⟨29, 16, 7, 32, 3458923023752⟩
                  else
                    if idx == 265 then ⟨29, 16, 1, 4, 3150051414344⟩
                    else ⟨59, 32, 1, 32, 5454353145745⟩
            else
              if idx < 274 then
                if idx < 270 then
                  if idx == 267 then ⟨59, 32, 1, 16, 5015751937671⟩
                  else if idx == 268 then ⟨59, 32, 3, 32, 4617061295296⟩
                  else ⟨59, 32, 1, 8, 4247728569271⟩
                else
                  if idx < 272 then
                    if idx == 270 then ⟨59, 32, 5, 32, 3905857980878⟩
                    else ⟨59, 32, 3, 16, 3585295794728⟩
                  else
                    if idx == 272 then ⟨59, 32, 7, 32, 3280526421578⟩
                    else ⟨59, 32, 1, 4, 2990171195876⟩
              else
                if idx < 277 then
                  if idx == 274 then ⟨15, 8, 1, 32, 5121233669597⟩
                  else if idx == 275 then ⟨15, 8, 1, 16, 4725650631594⟩
                  else ⟨15, 8, 3, 32, 4359593529291⟩
                else
                  if idx < 279 then
                    if idx == 277 then ⟨15, 8, 1, 8, 4021112507493⟩
                    else ⟨15, 8, 5, 32, 3704089897070⟩
                  else
                    if idx == 279 then ⟨15, 8, 3, 16, 3403063916947⟩
                    else ⟨15, 8, 7, 32, 3116646301823⟩
        else
          if idx < 309 then
            if idx < 295 then
              if idx < 288 then
                if idx < 284 then
                  if idx == 281 then ⟨15, 8, 1, 4, 2849244342601⟩
                  else if idx == 282 then ⟨15, 8, 9, 32, 2592207946564⟩
                  else ⟨61, 32, 1, 32, 4828159292712⟩
                else
                  if idx < 286 then
                    if idx == 284 then ⟨61, 32, 1, 16, 4465110364576⟩
                    else ⟨61, 32, 3, 32, 4129737568866⟩
                  else
                    if idx == 286 then ⟨61, 32, 1, 8, 3815956659426⟩
                    else ⟨61, 32, 5, 32, 3518355746982⟩
              else
                if idx < 291 then
                  if idx == 288 then ⟨61, 32, 3, 16, 3235536623143⟩
                  else if idx == 289 then ⟨61, 32, 7, 32, 2971783757702⟩
                  else ⟨61, 32, 1, 4, 2718584371163⟩
                else
                  if idx < 293 then
                    if idx == 291 then ⟨61, 32, 9, 32, 2474501192296⟩
                    else ⟨31, 16, 1, 32, 4564795756508⟩
                  else
                    if idx == 293 then ⟨31, 16, 1, 16, 4232279978217⟩
                    else ⟨31, 16, 3, 32, 3921475230477⟩
            else
              if idx < 302 then
                if idx < 298 then
                  if idx == 295 then ⟨31, 16, 1, 8, 3627016020701⟩
                  else if idx == 296 then ⟨31, 16, 5, 32, 3347493999884⟩
                  else ⟨31, 16, 3, 16, 3087077341664⟩
                else
                  if idx < 300 then
                    if idx == 298 then ⟨31, 16, 7, 32, 2837381883763⟩
                    else ⟨31, 16, 1, 4, 2596980866665⟩
                  else
                    if idx == 300 then ⟨31, 16, 9, 32, 2364655258218⟩
                    else ⟨63, 32, 1, 32, 4329228348791⟩
              else
                if idx < 305 then
                  if idx == 302 then ⟨63, 32, 1, 16, 4021162294111⟩
                  else if idx == 303 then ⟨63, 32, 3, 32, 3729591715461⟩
                  else ⟨63, 32, 1, 8, 3453098038025⟩
                else
                  if idx < 307 then
                    if idx == 305 then ⟨63, 32, 5, 32, 3195739221807⟩
                    else ⟨63, 32, 3, 16, 2949251835866⟩
                  else
                    if idx == 307 then ⟨63, 32, 7, 32, 2712218264963⟩
                    else ⟨63, 32, 1, 4, 2483429013507⟩
          else
            if idx < 323 then
              if idx < 316 then
                if idx < 312 then
                  if idx == 309 then ⟨63, 32, 9, 32, 2261849959079⟩
                  else if idx == 310 then ⟨2, 1, 1, 32, 4115480256350⟩
                  else ⟨2, 1, 1, 16, 3826571592317⟩
                else
                  if idx < 314 then
                    if idx == 312 then ⟨2, 1, 3, 32, 3552865831508⟩
                    else ⟨2, 1, 1, 8, 3298316391406⟩
                  else
                    if idx == 314 then ⟨2, 1, 5, 32, 3054773396366⟩
                    else ⟨2, 1, 3, 16, 2820827218775⟩
              else
                if idx < 319 then
                  if idx == 316 then ⟨2, 1, 7, 32, 2595276654126⟩
                  else if idx == 317 then ⟨2, 1, 1, 4, 2377096088086⟩
                  else ⟨2, 1, 9, 32, 2165412225814⟩
                else
                  if idx < 321 then
                    if idx == 319 then ⟨65, 32, 1, 32, 3918393727324⟩
                    else ⟨65, 32, 1, 16, 3647260154951⟩
                  else
                    if idx == 321 then ⟨65, 32, 3, 32, 3395297625297⟩
                    else ⟨65, 32, 1, 8, 3154463266939⟩
            else
              if idx < 330 then
                if idx < 326 then
                  if idx == 323 then ⟨65, 32, 5, 32, 2923354456624⟩
                  else if idx == 324 then ⟨65, 32, 3, 16, 2700777226219⟩
                  else ⟨65, 32, 7, 32, 2485713342941⟩
                else
                  if idx < 328 then
                    if idx == 326 then ⟨65, 32, 1, 4, 2277296906524⟩
                    else ⟨65, 32, 9, 32, 2075027227894⟩
                  else
                    if idx == 328 then ⟨33, 16, 1, 32, 3736696401242⟩
                    else ⟨33, 16, 1, 16, 3487121011704⟩
              else
                if idx < 334 then
                  if idx < 332 then
                    if idx == 330 then ⟨33, 16, 3, 32, 3248783869438⟩
                    else ⟨33, 16, 1, 8, 3020288515961⟩
                  else
                    if idx == 332 then ⟨33, 16, 5, 32, 2800447321831⟩
                    else ⟨33, 16, 3, 16, 2588248481224⟩
                else
                  if idx < 336 then
                    if idx == 334 then ⟨33, 16, 7, 32, 2382832480523⟩
                    else ⟨33, 16, 1, 4, 2183700258457⟩
                  else
                    if idx == 336 then ⟨33, 16, 9, 32, 1992500637441⟩
                    else ⟨67, 32, 1, 32, 3574180344188⟩
      else
        if idx < 394 then
          if idx < 366 then
            if idx < 352 then
              if idx < 345 then
                if idx < 341 then
                  if idx == 338 then ⟨67, 32, 1, 16, 3338150278480⟩
                  else if idx == 339 then ⟨67, 32, 3, 32, 3112067271312⟩
                  else ⟨67, 32, 1, 8, 2894749264671⟩
                else
                  if idx < 343 then
                    if idx == 341 then ⟨67, 32, 5, 32, 2685190066888⟩
                    else ⟨67, 32, 3, 16, 2482535697157⟩
                  else
                    if idx == 343 then ⟨67, 32, 7, 32, 2286288090370⟩
                    else ⟨67, 32, 1, 4, 2098055836973⟩
              else
                if idx < 348 then
                  if idx == 345 then ⟨67, 32, 9, 32, 1914624076316⟩
                  else if idx == 346 then ⟨67, 32, 5, 16, 1735412502773⟩
                  else ⟨17, 8, 1, 32, 3422936118322⟩
                else
                  if idx < 350 then
                    if idx == 348 then ⟨17, 8, 1, 16, 3199084323632⟩
                    else ⟨17, 8, 3, 32, 2984098041249⟩
                  else
                    if idx == 350 then ⟨17, 8, 1, 8, 2776975998903⟩
                    else ⟨17, 8, 5, 32, 2576869022001⟩
            else
              if idx < 359 then
                if idx < 355 then
                  if idx == 352 then ⟨17, 8, 3, 16, 2383279526740⟩
                  else if idx == 353 then ⟨17, 8, 7, 32, 2197777637759⟩
                  else ⟨17, 8, 1, 4, 2017200886467⟩
                else
                  if idx < 357 then
                    if idx == 355 then ⟨17, 8, 9, 32, 1840976292122⟩
                    else ⟨17, 8, 5, 16, 1668585828151⟩
                  else
                    if idx == 357 then ⟨69, 32, 1, 32, 3281694446532⟩
                    else ⟨69, 32, 1, 16, 3068867196502⟩
              else
                if idx < 362 then
                  if idx == 359 then ⟨69, 32, 3, 32, 2863999900600⟩
                  else if idx == 360 then ⟨69, 32, 1, 8, 2666247569911⟩
                  else ⟨69, 32, 5, 32, 2475112682032⟩
                else
                  if idx < 364 then
                    if idx == 362 then ⟨69, 32, 3, 16, 2292128583052⟩
                    else ⟨69, 32, 7, 32, 2114181966939⟩
                  else
                    if idx == 364 then ⟨69, 32, 1, 4, 1940706285239⟩
                    else ⟨69, 32, 9, 32, 1771190325334⟩
          else
            if idx < 380 then
              if idx < 373 then
                if idx < 369 then
                  if idx == 366 then ⟨69, 32, 5, 16, 1605171397739⟩
                  else if idx == 367 then ⟨35, 16, 1, 32, 3149393869929⟩
                  else ⟨35, 16, 1, 16, 2946616566263⟩
                else
                  if idx < 371 then
                    if idx == 369 then ⟨35, 16, 3, 32, 2751045002080⟩
                    else ⟨35, 16, 1, 8, 2562181374442⟩
                  else
                    if idx == 371 then ⟨35, 16, 5, 32, 2381523857943⟩
                    else ⟨35, 16, 3, 16, 2206005376418⟩
              else
                if idx < 376 then
                  if idx == 373 then ⟨35, 16, 7, 32, 2035065050350⟩
                  else if idx == 374 then ⟨35, 16, 1, 4, 1868197656669⟩
                  else ⟨35, 16, 9, 32, 1704946820189⟩
                else
                  if idx < 378 then
                    if idx == 376 then ⟨35, 16, 5, 16, 1544899674537⟩
                    else ⟨71, 32, 1, 32, 3025146623248⟩
                  else
                    if idx == 378 then ⟨71, 32, 1, 16, 2831598563590⟩
                    else ⟨71, 32, 3, 32, 2644840574675⟩
            else
              if idx < 387 then
                if idx < 383 then
                  if idx == 380 then ⟨71, 32, 1, 8, 2466337187429⟩
                  else if idx == 381 then ⟨71, 32, 5, 32, 2293064883163⟩
                  else ⟨71, 32, 3, 16, 2124467795679⟩
                else
                  if idx < 385 then
                    if idx == 383 then ⟨71, 32, 7, 32, 1960045985294⟩
                    else ⟨71, 32, 1, 4, 1799348630677⟩
                  else
                    if idx == 385 then ⟨71, 32, 9, 32, 1641968684643⟩
                    else ⟨71, 32, 5, 16, 1487667438431⟩
              else
                if idx < 390 then
                  if idx == 387 then ⟨9, 4, 1, 32, 2908213404146⟩
                  else if idx == 388 then ⟨9, 4, 1, 16, 2723411070219⟩
                  else ⟨9, 4, 3, 32, 2546905874583⟩
                else
                  if idx < 392 then
                    if idx == 390 then ⟨9, 4, 1, 8, 2375715413029⟩
                    else ⟨9, 4, 5, 32, 2209288267528⟩
                  else
                    if idx == 392 then ⟨9, 4, 3, 16, 2047129174261⟩
                    else ⟨9, 4, 7, 32, 1888792213181⟩
        else
          if idx < 422 then
            if idx < 408 then
              if idx < 401 then
                if idx < 397 then
                  if idx == 394 then ⟨9, 4, 1, 4, 1733875456299⟩
                  else if idx == 395 then ⟨9, 4, 9, 32, 1582143065765⟩
                  else ⟨9, 4, 5, 16, 1436221110724⟩
                else
                  if idx < 399 then
                    if idx == 397 then ⟨73, 32, 1, 32, 2798183473741⟩
                    else ⟨73, 32, 1, 16, 2623535121883⟩
                  else
                    if idx == 399 then ⟨73, 32, 3, 32, 2454277713268⟩
                    else ⟨73, 32, 1, 8, 2289863788753⟩
              else
                if idx < 404 then
                  if idx == 401 then ⟨73, 32, 5, 32, 2129802235713⟩
                  else if idx == 402 then ⟨73, 32, 3, 16, 1973651473363⟩
                  else ⟨73, 32, 7, 32, 1821014091215⟩
                else
                  if idx < 406 then
                    if idx == 404 then ⟨73, 32, 1, 4, 1671656609552⟩
                    else ⟨73, 32, 9, 32, 1528153743194⟩
                  else
                    if idx == 406 then ⟨73, 32, 5, 16, 1387259258281⟩
                    else ⟨37, 16, 1, 32, 2696501751949⟩
            else
              if idx < 415 then
                if idx < 411 then
                  if idx == 408 then ⟨37, 16, 1, 16, 2529042360186⟩
                  else if idx == 409 then ⟨37, 16, 3, 32, 2366499580105⟩
                  else ⟨37, 16, 1, 8, 2208385995511⟩
                else
                  if idx < 413 then
                    if idx == 411 then ⟨37, 16, 5, 32, 2054263878716⟩
                    else ⟨37, 16, 3, 16, 1903739817954⟩
                  else
                    if idx == 413 then ⟨37, 16, 7, 32, 1756582258797⟩
                    else ⟨37, 16, 1, 4, 1615316924817⟩
              else
                if idx < 418 then
                  if idx == 415 then ⟨37, 16, 9, 32, 1476752713397⟩
                  else if idx == 416 then ⟨75, 32, 1, 32, 2600273216330⟩
                  else ⟨75, 32, 1, 16, 2439472481152⟩
                else
                  if idx < 420 then
                    if idx == 418 then ⟨75, 32, 3, 32, 2283171101754⟩
                    else ⟨75, 32, 1, 8, 2130934781724⟩
                  else
                    if idx == 420 then ⟨75, 32, 5, 32, 1982373658804⟩
                    else ⟨75, 32, 3, 16, 1837257737992⟩
          else
            if idx < 436 then
              if idx < 429 then
                if idx < 425 then
                  if idx == 422 then ⟨75, 32, 7, 32, 1698065978226⟩
                  else if idx == 423 then ⟨75, 32, 1, 4, 1561659354730⟩
                  else ⟨19, 8, 1, 32, 2509034165529⟩
                else
                  if idx < 427 then
                    if idx == 425 then ⟨19, 8, 1, 16, 2354421482669⟩
                    else ⟨19, 8, 3, 32, 2203941142023⟩
                  else
                    if idx == 427 then ⟨19, 8, 1, 8, 2057206440692⟩
                    else ⟨19, 8, 5, 32, 1913988633007⟩
              else
                if idx < 432 then
                  if idx == 429 then ⟨19, 8, 3, 16, 1776722011282⟩
                  else if idx == 430 then ⟨19, 8, 7, 32, 1642316825187⟩
                  else ⟨77, 32, 1, 32, 2422377339984⟩
                else
                  if idx < 434 then
                    if idx == 432 then ⟨77, 32, 1, 16, 2273534743030⟩
                    else ⟨77, 32, 3, 32, 2128502254884⟩
                  else
                    if idx == 434 then ⟨77, 32, 1, 8, 1987052115992⟩
                    else ⟨77, 32, 5, 32, 1851575928773⟩
            else
              if idx < 443 then
                if idx < 439 then
                  if idx == 436 then ⟨77, 32, 3, 16, 1719030636926⟩
                  else if idx == 437 then ⟨39, 16, 1, 32, 2339944981285⟩
                  else ⟨39, 16, 1, 16, 2196501452050⟩
                else
                  if idx < 441 then
                    if idx == 439 then ⟨39, 16, 3, 32, 2056700164121⟩
                    else ⟨39, 16, 1, 8, 1922891893034⟩
                  else
                    if idx == 441 then ⟨39, 16, 5, 32, 1792077895238⟩
                    else ⟨79, 32, 1, 32, 2261423243909⟩
              else
                if idx < 447 then
                  if idx < 445 then
                    if idx == 443 then ⟨79, 32, 1, 16, 2123162351075⟩
                    else ⟨79, 32, 3, 32, 1990910319712⟩
                  else
                    if idx == 445 then ⟨79, 32, 1, 8, 1861710516592⟩
                    else ⟨5, 2, 1, 32, 2186648275566⟩
                else
                  if idx < 449 then
                    if idx == 447 then ⟨5, 2, 1, 16, 2055850480026⟩
                    else ⟨5, 2, 3, 32, 1928158019399⟩
                  else
                    if idx == 449 then ⟨81, 32, 1, 32, 2117912768410⟩
                    else ⟨81, 32, 1, 16, 1991629951970⟩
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

private theorem extTable_valid_0 : allRange extRowCheck 7 0 37 = true := by decide +kernel
private theorem extTable_valid_1 : allRange extRowCheck 7 37 37 = true := by decide +kernel
private theorem extTable_valid_2 : allRange extRowCheck 7 74 37 = true := by decide +kernel
private theorem extTable_valid_3 : allRange extRowCheck 7 111 37 = true := by decide +kernel
private theorem extTable_valid_4 : allRange extRowCheck 7 148 37 = true := by decide +kernel
private theorem extTable_valid_5 : allRange extRowCheck 7 185 38 = true := by decide +kernel
private theorem extTable_valid_6 : allRange extRowCheck 7 223 38 = true := by decide +kernel
private theorem extTable_valid_7 : allRange extRowCheck 7 261 38 = true := by decide +kernel
private theorem extTable_valid_8 : allRange extRowCheck 7 299 38 = true := by decide +kernel
private theorem extTable_valid_9 : allRange extRowCheck 7 337 38 = true := by decide +kernel
private theorem extTable_valid_10 : allRange extRowCheck 7 375 38 = true := by decide +kernel
private theorem extTable_valid_11 : allRange extRowCheck 7 413 38 = true := by decide +kernel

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

def lookupExt (xn xd yn yd : Nat) : Nat := lookupExtRec 10 0 450 xn xd yn yd

lemma extRow_sound {idx : Nat} (hidx : idx < extCount) :
    let r := extRow idx
    let x : ℝ := (r.xn : ℝ) / r.xd
    let y : ℝ := (r.yn : ℝ) / r.yd
    0 < x ∧ 0 < y ∧ rVal < x + y ∧
      ((r.lb : Nat) : ℝ) / opScale ≤ ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) x y := by
  have hrow : extRowCheck idx = true := by
    by_cases h0 : idx < 37
    · exact allRange_spec extRowCheck 6 0 37 (by norm_num) extTable_valid_0 idx (Nat.zero_le _) h0
    ·
      by_cases h1 : idx < 74
      · exact allRange_spec extRowCheck 6 37 37 (by norm_num) extTable_valid_1 idx (by omega) h1
      ·
        by_cases h2 : idx < 111
        · exact allRange_spec extRowCheck 6 74 37 (by norm_num) extTable_valid_2 idx (by omega) h2
        ·
          by_cases h3 : idx < 148
          · exact allRange_spec extRowCheck 6 111 37 (by norm_num) extTable_valid_3 idx (by omega) h3
          ·
            by_cases h4 : idx < 185
            · exact allRange_spec extRowCheck 6 148 37 (by norm_num) extTable_valid_4 idx (by omega) h4
            ·
              by_cases h5 : idx < 223
              · exact allRange_spec extRowCheck 6 185 38 (by norm_num) extTable_valid_5 idx (by omega) h5
              ·
                by_cases h6 : idx < 261
                · exact allRange_spec extRowCheck 6 223 38 (by norm_num) extTable_valid_6 idx (by omega) h6
                ·
                  by_cases h7 : idx < 299
                  · exact allRange_spec extRowCheck 6 261 38 (by norm_num) extTable_valid_7 idx (by omega) h7
                  ·
                    by_cases h8 : idx < 337
                    · exact allRange_spec extRowCheck 6 299 38 (by norm_num) extTable_valid_8 idx (by omega) h8
                    ·
                      by_cases h9 : idx < 375
                      · exact allRange_spec extRowCheck 6 337 38 (by norm_num) extTable_valid_9 idx (by omega) h9
                      ·
                        by_cases h10 : idx < 413
                        · exact allRange_spec extRowCheck 6 375 38 (by norm_num) extTable_valid_10 idx (by omega) h10
                        ·
                          exact allRange_spec extRowCheck 6 413 38 (by norm_num) extTable_valid_11 idx (by omega) (by dsimp [extCount] at hidx; omega)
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

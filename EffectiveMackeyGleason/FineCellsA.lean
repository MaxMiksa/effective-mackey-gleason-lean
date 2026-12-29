import EffectiveMackeyGleason.FineCellsBase

namespace EffectiveMackeyGleason.FineGrid

set_option maxHeartbeats 40000000

theorem rows0to16 : Segment 0 16 :=
  (join (join (join (join (single (j:=0) ⟨fineDigits 0, by decide +kernel⟩)
    (single (j:=1) ⟨fineDigits 1, by decide +kernel⟩))
    (join (single (j:=2) ⟨fineDigits 2, by decide +kernel⟩)
    (single (j:=3) ⟨fineDigits 3, by decide +kernel⟩)))
    (join (join (single (j:=4) ⟨fineDigits 4, by decide +kernel⟩)
    (single (j:=5) ⟨fineDigits 5, by decide +kernel⟩))
    (join (single (j:=6) ⟨fineDigits 6, by decide +kernel⟩)
    (single (j:=7) ⟨fineDigits 7, by decide +kernel⟩))))
    (join (join (join (single (j:=8) ⟨fineDigits 8, by decide +kernel⟩)
    (single (j:=9) ⟨fineDigits 9, by decide +kernel⟩))
    (join (single (j:=10) ⟨fineDigits 10, by decide +kernel⟩)
    (single (j:=11) ⟨fineDigits 11, by decide +kernel⟩)))
    (join (join (single (j:=12) ⟨fineDigits 12, by decide +kernel⟩)
    (single (j:=13) ⟨fineDigits 13, by decide +kernel⟩))
    (join (single (j:=14) ⟨fineDigits 14, by decide +kernel⟩)
    (single (j:=15) ⟨fineDigits 15, by decide +kernel⟩)))))

theorem rows16to32 : Segment 16 32 :=
  (join (join (join (join (single (j:=16) ⟨fineDigits 16, by decide +kernel⟩)
    (single (j:=17) ⟨fineDigits 17, by decide +kernel⟩))
    (join (single (j:=18) ⟨fineDigits 18, by decide +kernel⟩)
    (single (j:=19) ⟨fineDigits 19, by decide +kernel⟩)))
    (join (join (single (j:=20) ⟨fineDigits 20, by decide +kernel⟩)
    (single (j:=21) ⟨fineDigits 21, by decide +kernel⟩))
    (join (single (j:=22) ⟨fineDigits 22, by decide +kernel⟩)
    (single (j:=23) ⟨fineDigits 23, by decide +kernel⟩))))
    (join (join (join (single (j:=24) ⟨fineDigits 24, by decide +kernel⟩)
    (single (j:=25) ⟨fineDigits 25, by decide +kernel⟩))
    (join (single (j:=26) ⟨fineDigits 26, by decide +kernel⟩)
    (single (j:=27) ⟨fineDigits 27, by decide +kernel⟩)))
    (join (join (single (j:=28) ⟨fineDigits 28, by decide +kernel⟩)
    (single (j:=29) ⟨fineDigits 29, by decide +kernel⟩))
    (join (single (j:=30) ⟨fineDigits 30, by decide +kernel⟩)
    (single (j:=31) ⟨fineDigits 31, by decide +kernel⟩)))))

theorem rows0to32 : Segment 0 32 :=
  (join rows0to16 rows16to32)

theorem rows32to48 : Segment 32 48 :=
  (join (join (join (join (single (j:=32) ⟨fineDigits 32, by decide +kernel⟩)
    (single (j:=33) ⟨fineDigits 33, by decide +kernel⟩))
    (join (single (j:=34) ⟨fineDigits 34, by decide +kernel⟩)
    (single (j:=35) ⟨fineDigits 35, by decide +kernel⟩)))
    (join (join (single (j:=36) ⟨fineDigits 36, by decide +kernel⟩)
    (single (j:=37) ⟨fineDigits 37, by decide +kernel⟩))
    (join (single (j:=38) ⟨fineDigits 38, by decide +kernel⟩)
    (single (j:=39) ⟨fineDigits 39, by decide +kernel⟩))))
    (join (join (join (single (j:=40) ⟨fineDigits 40, by decide +kernel⟩)
    (single (j:=41) ⟨fineDigits 41, by decide +kernel⟩))
    (join (single (j:=42) ⟨fineDigits 42, by decide +kernel⟩)
    (single (j:=43) ⟨fineDigits 43, by decide +kernel⟩)))
    (join (join (single (j:=44) ⟨fineDigits 44, by decide +kernel⟩)
    (single (j:=45) ⟨fineDigits 45, by decide +kernel⟩))
    (join (single (j:=46) ⟨fineDigits 46, by decide +kernel⟩)
    (single (j:=47) ⟨fineDigits 47, by decide +kernel⟩)))))

theorem rows48to64 : Segment 48 64 :=
  (join (join (join (join (single (j:=48) ⟨fineDigits 48, by decide +kernel⟩)
    (single (j:=49) ⟨fineDigits 49, by decide +kernel⟩))
    (join (single (j:=50) ⟨fineDigits 50, by decide +kernel⟩)
    (single (j:=51) ⟨fineDigits 51, by decide +kernel⟩)))
    (join (join (single (j:=52) ⟨fineDigits 52, by decide +kernel⟩)
    (single (j:=53) ⟨fineDigits 53, by decide +kernel⟩))
    (join (single (j:=54) ⟨fineDigits 54, by decide +kernel⟩)
    (single (j:=55) ⟨fineDigits 55, by decide +kernel⟩))))
    (join (join (join (single (j:=56) ⟨fineDigits 56, by decide +kernel⟩)
    (single (j:=57) ⟨fineDigits 57, by decide +kernel⟩))
    (join (single (j:=58) ⟨fineDigits 58, by decide +kernel⟩)
    (single (j:=59) ⟨fineDigits 59, by decide +kernel⟩)))
    (join (join (single (j:=60) ⟨fineDigits 60, by decide +kernel⟩)
    (single (j:=61) ⟨fineDigits 61, by decide +kernel⟩))
    (join (single (j:=62) ⟨fineDigits 62, by decide +kernel⟩)
    (single (j:=63) ⟨fineDigits 63, by decide +kernel⟩)))))

theorem rows32to64 : Segment 32 64 :=
  (join rows32to48 rows48to64)

theorem rows0to64 : Segment 0 64 :=
  (join rows0to32 rows32to64)

theorem rows64to80 : Segment 64 80 :=
  (join (join (join (join (single (j:=64) ⟨fineDigits 64, by decide +kernel⟩)
    (single (j:=65) ⟨fineDigits 65, by decide +kernel⟩))
    (join (single (j:=66) ⟨fineDigits 66, by decide +kernel⟩)
    (single (j:=67) ⟨fineDigits 67, by decide +kernel⟩)))
    (join (join (single (j:=68) ⟨fineDigits 68, by decide +kernel⟩)
    (single (j:=69) ⟨fineDigits 69, by decide +kernel⟩))
    (join (single (j:=70) ⟨fineDigits 70, by decide +kernel⟩)
    (single (j:=71) ⟨fineDigits 71, by decide +kernel⟩))))
    (join (join (join (single (j:=72) ⟨fineDigits 72, by decide +kernel⟩)
    (single (j:=73) ⟨fineDigits 73, by decide +kernel⟩))
    (join (single (j:=74) ⟨fineDigits 74, by decide +kernel⟩)
    (single (j:=75) ⟨fineDigits 75, by decide +kernel⟩)))
    (join (join (single (j:=76) ⟨fineDigits 76, by decide +kernel⟩)
    (single (j:=77) ⟨fineDigits 77, by decide +kernel⟩))
    (join (single (j:=78) ⟨fineDigits 78, by decide +kernel⟩)
    (single (j:=79) ⟨fineDigits 79, by decide +kernel⟩)))))

theorem rows80to96 : Segment 80 96 :=
  (join (join (join (join (single (j:=80) ⟨fineDigits 80, by decide +kernel⟩)
    (single (j:=81) ⟨fineDigits 81, by decide +kernel⟩))
    (join (single (j:=82) ⟨fineDigits 82, by decide +kernel⟩)
    (single (j:=83) ⟨fineDigits 83, by decide +kernel⟩)))
    (join (join (single (j:=84) ⟨fineDigits 84, by decide +kernel⟩)
    (single (j:=85) ⟨fineDigits 85, by decide +kernel⟩))
    (join (single (j:=86) ⟨fineDigits 86, by decide +kernel⟩)
    (single (j:=87) ⟨fineDigits 87, by decide +kernel⟩))))
    (join (join (join (single (j:=88) ⟨fineDigits 88, by decide +kernel⟩)
    (single (j:=89) ⟨fineDigits 89, by decide +kernel⟩))
    (join (single (j:=90) ⟨fineDigits 90, by decide +kernel⟩)
    (single (j:=91) ⟨fineDigits 91, by decide +kernel⟩)))
    (join (join (single (j:=92) ⟨fineDigits 92, by decide +kernel⟩)
    (single (j:=93) ⟨fineDigits 93, by decide +kernel⟩))
    (join (single (j:=94) ⟨fineDigits 94, by decide +kernel⟩)
    (single (j:=95) ⟨fineDigits 95, by decide +kernel⟩)))))

theorem rows64to96 : Segment 64 96 :=
  (join rows64to80 rows80to96)

theorem rows96to112 : Segment 96 112 :=
  (join (join (join (join (single (j:=96) ⟨fineDigits 96, by decide +kernel⟩)
    (single (j:=97) ⟨fineDigits 97, by decide +kernel⟩))
    (join (single (j:=98) ⟨fineDigits 98, by decide +kernel⟩)
    (single (j:=99) ⟨fineDigits 99, by decide +kernel⟩)))
    (join (join (single (j:=100) ⟨fineDigits 100, by decide +kernel⟩)
    (single (j:=101) ⟨fineDigits 101, by decide +kernel⟩))
    (join (single (j:=102) ⟨fineDigits 102, by decide +kernel⟩)
    (single (j:=103) ⟨fineDigits 103, by decide +kernel⟩))))
    (join (join (join (single (j:=104) ⟨fineDigits 104, by decide +kernel⟩)
    (single (j:=105) ⟨fineDigits 105, by decide +kernel⟩))
    (join (single (j:=106) ⟨fineDigits 106, by decide +kernel⟩)
    (single (j:=107) ⟨fineDigits 107, by decide +kernel⟩)))
    (join (join (single (j:=108) ⟨fineDigits 108, by decide +kernel⟩)
    (single (j:=109) ⟨fineDigits 109, by decide +kernel⟩))
    (join (single (j:=110) ⟨fineDigits 110, by decide +kernel⟩)
    (single (j:=111) ⟨fineDigits 111, by decide +kernel⟩)))))

theorem rows112to128 : Segment 112 128 :=
  (join (join (join (join (single (j:=112) ⟨fineDigits 112, by decide +kernel⟩)
    (single (j:=113) ⟨fineDigits 113, by decide +kernel⟩))
    (join (single (j:=114) ⟨fineDigits 114, by decide +kernel⟩)
    (single (j:=115) ⟨fineDigits 115, by decide +kernel⟩)))
    (join (join (single (j:=116) ⟨fineDigits 116, by decide +kernel⟩)
    (single (j:=117) ⟨fineDigits 117, by decide +kernel⟩))
    (join (single (j:=118) ⟨fineDigits 118, by decide +kernel⟩)
    (single (j:=119) ⟨fineDigits 119, by decide +kernel⟩))))
    (join (join (join (single (j:=120) ⟨fineDigits 120, by decide +kernel⟩)
    (single (j:=121) ⟨fineDigits 121, by decide +kernel⟩))
    (join (single (j:=122) ⟨fineDigits 122, by decide +kernel⟩)
    (single (j:=123) ⟨fineDigits 123, by decide +kernel⟩)))
    (join (join (single (j:=124) ⟨fineDigits 124, by decide +kernel⟩)
    (single (j:=125) ⟨fineDigits 125, by decide +kernel⟩))
    (join (single (j:=126) ⟨fineDigits 126, by decide +kernel⟩)
    (single (j:=127) ⟨fineDigits 127, by decide +kernel⟩)))))

theorem rows96to128 : Segment 96 128 :=
  (join rows96to112 rows112to128)

theorem rows64to128 : Segment 64 128 :=
  (join rows64to96 rows96to128)

theorem rows0to128 : Segment 0 128 :=
  (join rows0to64 rows64to128)

theorem rows128to144 : Segment 128 144 :=
  (join (join (join (join (single (j:=128) ⟨fineDigits 128, by decide +kernel⟩)
    (single (j:=129) ⟨fineDigits 129, by decide +kernel⟩))
    (join (single (j:=130) ⟨fineDigits 130, by decide +kernel⟩)
    (single (j:=131) ⟨fineDigits 131, by decide +kernel⟩)))
    (join (join (single (j:=132) ⟨fineDigits 132, by decide +kernel⟩)
    (single (j:=133) ⟨fineDigits 133, by decide +kernel⟩))
    (join (single (j:=134) ⟨fineDigits 134, by decide +kernel⟩)
    (single (j:=135) ⟨fineDigits 135, by decide +kernel⟩))))
    (join (join (join (single (j:=136) ⟨fineDigits 136, by decide +kernel⟩)
    (single (j:=137) ⟨fineDigits 137, by decide +kernel⟩))
    (join (single (j:=138) ⟨fineDigits 138, by decide +kernel⟩)
    (single (j:=139) ⟨fineDigits 139, by decide +kernel⟩)))
    (join (join (single (j:=140) ⟨fineDigits 140, by decide +kernel⟩)
    (single (j:=141) ⟨fineDigits 141, by decide +kernel⟩))
    (join (single (j:=142) ⟨fineDigits 142, by decide +kernel⟩)
    (single (j:=143) ⟨fineDigits 143, by decide +kernel⟩)))))

theorem rows144to160 : Segment 144 160 :=
  (join (join (join (join (single (j:=144) ⟨fineDigits 144, by decide +kernel⟩)
    (single (j:=145) ⟨fineDigits 145, by decide +kernel⟩))
    (join (single (j:=146) ⟨fineDigits 146, by decide +kernel⟩)
    (single (j:=147) ⟨fineDigits 147, by decide +kernel⟩)))
    (join (join (single (j:=148) ⟨fineDigits 148, by decide +kernel⟩)
    (single (j:=149) ⟨fineDigits 149, by decide +kernel⟩))
    (join (single (j:=150) ⟨fineDigits 150, by decide +kernel⟩)
    (single (j:=151) ⟨fineDigits 151, by decide +kernel⟩))))
    (join (join (join (single (j:=152) ⟨fineDigits 152, by decide +kernel⟩)
    (single (j:=153) ⟨fineDigits 153, by decide +kernel⟩))
    (join (single (j:=154) ⟨fineDigits 154, by decide +kernel⟩)
    (single (j:=155) ⟨fineDigits 155, by decide +kernel⟩)))
    (join (join (single (j:=156) ⟨fineDigits 156, by decide +kernel⟩)
    (single (j:=157) ⟨fineDigits 157, by decide +kernel⟩))
    (join (single (j:=158) ⟨fineDigits 158, by decide +kernel⟩)
    (single (j:=159) ⟨fineDigits 159, by decide +kernel⟩)))))

theorem rows128to160 : Segment 128 160 :=
  (join rows128to144 rows144to160)

theorem rows160to176 : Segment 160 176 :=
  (join (join (join (join (single (j:=160) ⟨fineDigits 160, by decide +kernel⟩)
    (single (j:=161) ⟨fineDigits 161, by decide +kernel⟩))
    (join (single (j:=162) ⟨fineDigits 162, by decide +kernel⟩)
    (single (j:=163) ⟨fineDigits 163, by decide +kernel⟩)))
    (join (join (single (j:=164) ⟨fineDigits 164, by decide +kernel⟩)
    (single (j:=165) ⟨fineDigits 165, by decide +kernel⟩))
    (join (single (j:=166) ⟨fineDigits 166, by decide +kernel⟩)
    (single (j:=167) ⟨fineDigits 167, by decide +kernel⟩))))
    (join (join (join (single (j:=168) ⟨fineDigits 168, by decide +kernel⟩)
    (single (j:=169) ⟨fineDigits 169, by decide +kernel⟩))
    (join (single (j:=170) ⟨fineDigits 170, by decide +kernel⟩)
    (single (j:=171) ⟨fineDigits 171, by decide +kernel⟩)))
    (join (join (single (j:=172) ⟨fineDigits 172, by decide +kernel⟩)
    (single (j:=173) ⟨fineDigits 173, by decide +kernel⟩))
    (join (single (j:=174) ⟨fineDigits 174, by decide +kernel⟩)
    (single (j:=175) ⟨fineDigits 175, by decide +kernel⟩)))))

theorem rows176to192 : Segment 176 192 :=
  (join (join (join (join (single (j:=176) ⟨fineDigits 176, by decide +kernel⟩)
    (single (j:=177) ⟨fineDigits 177, by decide +kernel⟩))
    (join (single (j:=178) ⟨fineDigits 178, by decide +kernel⟩)
    (single (j:=179) ⟨fineDigits 179, by decide +kernel⟩)))
    (join (join (single (j:=180) ⟨fineDigits 180, by decide +kernel⟩)
    (single (j:=181) ⟨fineDigits 181, by decide +kernel⟩))
    (join (single (j:=182) ⟨fineDigits 182, by decide +kernel⟩)
    (single (j:=183) ⟨fineDigits 183, by decide +kernel⟩))))
    (join (join (join (single (j:=184) ⟨fineDigits 184, by decide +kernel⟩)
    (single (j:=185) ⟨fineDigits 185, by decide +kernel⟩))
    (join (single (j:=186) ⟨fineDigits 186, by decide +kernel⟩)
    (single (j:=187) ⟨fineDigits 187, by decide +kernel⟩)))
    (join (join (single (j:=188) ⟨fineDigits 188, by decide +kernel⟩)
    (single (j:=189) ⟨fineDigits 189, by decide +kernel⟩))
    (join (single (j:=190) ⟨fineDigits 190, by decide +kernel⟩)
    (single (j:=191) ⟨fineDigits 191, by decide +kernel⟩)))))

theorem rows160to192 : Segment 160 192 :=
  (join rows160to176 rows176to192)

theorem rows128to192 : Segment 128 192 :=
  (join rows128to160 rows160to192)

theorem rows192to208 : Segment 192 208 :=
  (join (join (join (join (single (j:=192) ⟨fineDigits 192, by decide +kernel⟩)
    (single (j:=193) ⟨fineDigits 193, by decide +kernel⟩))
    (join (single (j:=194) ⟨fineDigits 194, by decide +kernel⟩)
    (single (j:=195) ⟨fineDigits 195, by decide +kernel⟩)))
    (join (join (single (j:=196) ⟨fineDigits 196, by decide +kernel⟩)
    (single (j:=197) ⟨fineDigits 197, by decide +kernel⟩))
    (join (single (j:=198) ⟨fineDigits 198, by decide +kernel⟩)
    (single (j:=199) ⟨fineDigits 199, by decide +kernel⟩))))
    (join (join (join (single (j:=200) ⟨fineDigits 200, by decide +kernel⟩)
    (single (j:=201) ⟨fineDigits 201, by decide +kernel⟩))
    (join (single (j:=202) ⟨fineDigits 202, by decide +kernel⟩)
    (single (j:=203) ⟨fineDigits 203, by decide +kernel⟩)))
    (join (join (single (j:=204) ⟨fineDigits 204, by decide +kernel⟩)
    (single (j:=205) ⟨fineDigits 205, by decide +kernel⟩))
    (join (single (j:=206) ⟨fineDigits 206, by decide +kernel⟩)
    (single (j:=207) ⟨fineDigits 207, by decide +kernel⟩)))))

theorem rows208to224 : Segment 208 224 :=
  (join (join (join (join (single (j:=208) ⟨fineDigits 208, by decide +kernel⟩)
    (single (j:=209) ⟨fineDigits 209, by decide +kernel⟩))
    (join (single (j:=210) ⟨fineDigits 210, by decide +kernel⟩)
    (single (j:=211) ⟨fineDigits 211, by decide +kernel⟩)))
    (join (join (single (j:=212) ⟨fineDigits 212, by decide +kernel⟩)
    (single (j:=213) ⟨fineDigits 213, by decide +kernel⟩))
    (join (single (j:=214) ⟨fineDigits 214, by decide +kernel⟩)
    (single (j:=215) ⟨fineDigits 215, by decide +kernel⟩))))
    (join (join (join (single (j:=216) ⟨fineDigits 216, by decide +kernel⟩)
    (single (j:=217) ⟨fineDigits 217, by decide +kernel⟩))
    (join (single (j:=218) ⟨fineDigits 218, by decide +kernel⟩)
    (single (j:=219) ⟨fineDigits 219, by decide +kernel⟩)))
    (join (join (single (j:=220) ⟨fineDigits 220, by decide +kernel⟩)
    (single (j:=221) ⟨fineDigits 221, by decide +kernel⟩))
    (join (single (j:=222) ⟨fineDigits 222, by decide +kernel⟩)
    (single (j:=223) ⟨fineDigits 223, by decide +kernel⟩)))))

theorem rows192to224 : Segment 192 224 :=
  (join rows192to208 rows208to224)

theorem rows224to240 : Segment 224 240 :=
  (join (join (join (join (single (j:=224) ⟨fineDigits 224, by decide +kernel⟩)
    (single (j:=225) ⟨fineDigits 225, by decide +kernel⟩))
    (join (single (j:=226) ⟨fineDigits 226, by decide +kernel⟩)
    (single (j:=227) ⟨fineDigits 227, by decide +kernel⟩)))
    (join (join (single (j:=228) ⟨fineDigits 228, by decide +kernel⟩)
    (single (j:=229) ⟨fineDigits 229, by decide +kernel⟩))
    (join (single (j:=230) ⟨fineDigits 230, by decide +kernel⟩)
    (single (j:=231) ⟨fineDigits 231, by decide +kernel⟩))))
    (join (join (join (single (j:=232) ⟨fineDigits 232, by decide +kernel⟩)
    (single (j:=233) ⟨fineDigits 233, by decide +kernel⟩))
    (join (single (j:=234) ⟨fineDigits 234, by decide +kernel⟩)
    (single (j:=235) ⟨fineDigits 235, by decide +kernel⟩)))
    (join (join (single (j:=236) ⟨fineDigits 236, by decide +kernel⟩)
    (single (j:=237) ⟨fineDigits 237, by decide +kernel⟩))
    (join (single (j:=238) ⟨fineDigits 238, by decide +kernel⟩)
    (single (j:=239) ⟨fineDigits 239, by decide +kernel⟩)))))

theorem rows240to256 : Segment 240 256 :=
  (join (join (join (join (single (j:=240) ⟨fineDigits 240, by decide +kernel⟩)
    (single (j:=241) ⟨fineDigits 241, by decide +kernel⟩))
    (join (single (j:=242) ⟨fineDigits 242, by decide +kernel⟩)
    (single (j:=243) ⟨fineDigits 243, by decide +kernel⟩)))
    (join (join (single (j:=244) ⟨fineDigits 244, by decide +kernel⟩)
    (single (j:=245) ⟨fineDigits 245, by decide +kernel⟩))
    (join (single (j:=246) ⟨fineDigits 246, by decide +kernel⟩)
    (single (j:=247) ⟨fineDigits 247, by decide +kernel⟩))))
    (join (join (join (single (j:=248) ⟨fineDigits 248, by decide +kernel⟩)
    (single (j:=249) ⟨fineDigits 249, by decide +kernel⟩))
    (join (single (j:=250) ⟨fineDigits 250, by decide +kernel⟩)
    (single (j:=251) ⟨fineDigits 251, by decide +kernel⟩)))
    (join (join (single (j:=252) ⟨fineDigits 252, by decide +kernel⟩)
    (single (j:=253) ⟨fineDigits 253, by decide +kernel⟩))
    (join (single (j:=254) ⟨fineDigits 254, by decide +kernel⟩)
    (single (j:=255) ⟨fineDigits 255, by decide +kernel⟩)))))

theorem rows224to256 : Segment 224 256 :=
  (join rows224to240 rows240to256)

theorem rows192to256 : Segment 192 256 :=
  (join rows192to224 rows224to256)

theorem rows128to256 : Segment 128 256 :=
  (join rows128to192 rows192to256)

theorem rows0to256 : Segment 0 256 :=
  (join rows0to128 rows128to256)

end EffectiveMackeyGleason.FineGrid

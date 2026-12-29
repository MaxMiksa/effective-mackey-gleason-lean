import Lean

/-!
Integer certificates for the mirror envelope. Each row uses one numeral
containing two 37-bit fields per mesh point. The numeral generator supplies
witnesses only. The kernel checks both cube inequalities and the entire
cleared cost inequality by reduction, independently for each row.
-/

namespace EffectiveMackeyGleason.MirrorGrid

def m : Nat := 512
def scale : Nat := 68719476736
def L : Nat := 51200
def t (j : Nat) := max (71680 - 280*j) (max 43008 (29184 + 54*j))
def P (j : Nat) := Nat.mul 137438953472 (t j)

def sq (x : Nat) := Nat.mul x x
def cube (x : Nat) := Nat.mul (sq x) x
def a (j i : Nat) := sq (Nat.mul (Nat.mul (Nat.add 512 i) (Nat.sub 262144 (Nat.mul j i))) 134217728)
def b (j i : Nat) := sq (Nat.mul (Nat.mul (Nat.sub 512 i) (Nat.add 262144 (Nat.mul (Nat.add j 1) i))) 134217728)

def left (d i : Nat) := Nat.mod (Nat.shiftRight d (Nat.mul 74 i)) 137438953472
def right (d i : Nat) := Nat.mod (Nat.shiftRight d (Nat.add (Nat.mul 74 i) 37)) 137438953472
def err (x r : Nat) := Nat.add (Nat.sub x (cube r)) (Nat.sub (Nat.add (cube (Nat.sub r 1)) 1) x)
def y (d i : Nat) := Nat.add (left d i) (right d i)
def v (d i : Nat) := Nat.mul 26214400 (y d i)
-- Difference of two squared positive parts handles all three sign cases.
def term (j d i : Nat) :=
  Nat.sub (sq (Nat.sub (Nat.add (P j) (v d (Nat.add i 1))) (v d i)))
    (sq (Nat.sub (v d (Nat.add i 1)) (v d i)))

-- The subtree at (n,i) starts at 2^n * i and has length 2^n.
def block (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => f i
  | n+1, i => Nat.add (block f n (Nat.add i i)) (block f n (Nat.add (Nat.add i i) 1))

def error (j d : Nat) := block (fun i => Nat.add (err (a j i) (left d i)) (err (b j i) (right d i))) 9 0
def total (j d : Nat) := Nat.sub (block (term j d) 9 0) (term j d 511)

def U (j : Nat) := 2 * P j * scale
def Q (j : Nat) := 2 * m * U j
def R (j : Nat) := 124 * (m + j + 1)
def excess (j d : Nat) :=
  (12699 * (Q j * L) + 100000 * (t j * U j + total j d)) * R j -
  100000 * (t j * 61 * m) * Q j

def checkRow (j d : Nat) := Nat.add (error j d) (excess j d)
def Valid (j : Nat) : Prop := ∃ d, checkRow j d = 0

private def estimate (x : Nat) : Nat :=
  let r := (List.range 20).foldl (fun r _ => (2*r + x/(r*r))/3) 137438953472
  if r^3 < x then r+1 else r

private def digits (j : Nat) : Nat :=
  (List.range 512).foldr (fun i d =>
    (((d <<< 37) + estimate (b j i)) <<< 37) + estimate (a j i)) 0

elab "mirrorDigits " j:num : term => return Lean.mkRawNatLit (digits j.getNat)

def Segment (s e : Nat) : Prop := ∀ j, s ≤ j → j < e → Valid j

theorem single {j : Nat} (h : Valid j) : Segment j (j+1) := by
  intro k hk he
  rwa [show k = j by omega]

theorem join {s p e : Nat} (h : Segment s p) (g : Segment p e) :
    Segment s e := by
  intro j hj he
  by_cases hp : j < p
  · exact h j hj hp
  · exact g j (by omega) he

set_option maxHeartbeats 40000000

theorem rows000to016 : Segment 0 16 :=
  (join (join (join (join (single (j:=0) ⟨mirrorDigits 0, by decide +kernel⟩) (single (j:=1) ⟨mirrorDigits 1, by decide +kernel⟩)) (join (single (j:=2) ⟨mirrorDigits 2, by decide +kernel⟩) (single (j:=3) ⟨mirrorDigits 3, by decide +kernel⟩))) (join (join (single (j:=4) ⟨mirrorDigits 4, by decide +kernel⟩) (single (j:=5) ⟨mirrorDigits 5, by decide +kernel⟩)) (join (single (j:=6) ⟨mirrorDigits 6, by decide +kernel⟩) (single (j:=7) ⟨mirrorDigits 7, by decide +kernel⟩)))) (join (join (join (single (j:=8) ⟨mirrorDigits 8, by decide +kernel⟩) (single (j:=9) ⟨mirrorDigits 9, by decide +kernel⟩)) (join (single (j:=10) ⟨mirrorDigits 10, by decide +kernel⟩) (single (j:=11) ⟨mirrorDigits 11, by decide +kernel⟩))) (join (join (single (j:=12) ⟨mirrorDigits 12, by decide +kernel⟩) (single (j:=13) ⟨mirrorDigits 13, by decide +kernel⟩)) (join (single (j:=14) ⟨mirrorDigits 14, by decide +kernel⟩) (single (j:=15) ⟨mirrorDigits 15, by decide +kernel⟩)))))

theorem rows016to032 : Segment 16 32 :=
  (join (join (join (join (single (j:=16) ⟨mirrorDigits 16, by decide +kernel⟩) (single (j:=17) ⟨mirrorDigits 17, by decide +kernel⟩)) (join (single (j:=18) ⟨mirrorDigits 18, by decide +kernel⟩) (single (j:=19) ⟨mirrorDigits 19, by decide +kernel⟩))) (join (join (single (j:=20) ⟨mirrorDigits 20, by decide +kernel⟩) (single (j:=21) ⟨mirrorDigits 21, by decide +kernel⟩)) (join (single (j:=22) ⟨mirrorDigits 22, by decide +kernel⟩) (single (j:=23) ⟨mirrorDigits 23, by decide +kernel⟩)))) (join (join (join (single (j:=24) ⟨mirrorDigits 24, by decide +kernel⟩) (single (j:=25) ⟨mirrorDigits 25, by decide +kernel⟩)) (join (single (j:=26) ⟨mirrorDigits 26, by decide +kernel⟩) (single (j:=27) ⟨mirrorDigits 27, by decide +kernel⟩))) (join (join (single (j:=28) ⟨mirrorDigits 28, by decide +kernel⟩) (single (j:=29) ⟨mirrorDigits 29, by decide +kernel⟩)) (join (single (j:=30) ⟨mirrorDigits 30, by decide +kernel⟩) (single (j:=31) ⟨mirrorDigits 31, by decide +kernel⟩)))))

theorem rows000to032 : Segment 0 32 :=
  (join rows000to016 rows016to032)

theorem rows032to048 : Segment 32 48 :=
  (join (join (join (join (single (j:=32) ⟨mirrorDigits 32, by decide +kernel⟩) (single (j:=33) ⟨mirrorDigits 33, by decide +kernel⟩)) (join (single (j:=34) ⟨mirrorDigits 34, by decide +kernel⟩) (single (j:=35) ⟨mirrorDigits 35, by decide +kernel⟩))) (join (join (single (j:=36) ⟨mirrorDigits 36, by decide +kernel⟩) (single (j:=37) ⟨mirrorDigits 37, by decide +kernel⟩)) (join (single (j:=38) ⟨mirrorDigits 38, by decide +kernel⟩) (single (j:=39) ⟨mirrorDigits 39, by decide +kernel⟩)))) (join (join (join (single (j:=40) ⟨mirrorDigits 40, by decide +kernel⟩) (single (j:=41) ⟨mirrorDigits 41, by decide +kernel⟩)) (join (single (j:=42) ⟨mirrorDigits 42, by decide +kernel⟩) (single (j:=43) ⟨mirrorDigits 43, by decide +kernel⟩))) (join (join (single (j:=44) ⟨mirrorDigits 44, by decide +kernel⟩) (single (j:=45) ⟨mirrorDigits 45, by decide +kernel⟩)) (join (single (j:=46) ⟨mirrorDigits 46, by decide +kernel⟩) (single (j:=47) ⟨mirrorDigits 47, by decide +kernel⟩)))))

theorem rows048to064 : Segment 48 64 :=
  (join (join (join (join (single (j:=48) ⟨mirrorDigits 48, by decide +kernel⟩) (single (j:=49) ⟨mirrorDigits 49, by decide +kernel⟩)) (join (single (j:=50) ⟨mirrorDigits 50, by decide +kernel⟩) (single (j:=51) ⟨mirrorDigits 51, by decide +kernel⟩))) (join (join (single (j:=52) ⟨mirrorDigits 52, by decide +kernel⟩) (single (j:=53) ⟨mirrorDigits 53, by decide +kernel⟩)) (join (single (j:=54) ⟨mirrorDigits 54, by decide +kernel⟩) (single (j:=55) ⟨mirrorDigits 55, by decide +kernel⟩)))) (join (join (join (single (j:=56) ⟨mirrorDigits 56, by decide +kernel⟩) (single (j:=57) ⟨mirrorDigits 57, by decide +kernel⟩)) (join (single (j:=58) ⟨mirrorDigits 58, by decide +kernel⟩) (single (j:=59) ⟨mirrorDigits 59, by decide +kernel⟩))) (join (join (single (j:=60) ⟨mirrorDigits 60, by decide +kernel⟩) (single (j:=61) ⟨mirrorDigits 61, by decide +kernel⟩)) (join (single (j:=62) ⟨mirrorDigits 62, by decide +kernel⟩) (single (j:=63) ⟨mirrorDigits 63, by decide +kernel⟩)))))

theorem rows032to064 : Segment 32 64 :=
  (join rows032to048 rows048to064)

theorem rows000to064 : Segment 0 64 :=
  (join rows000to032 rows032to064)

theorem rows064to080 : Segment 64 80 :=
  (join (join (join (join (single (j:=64) ⟨mirrorDigits 64, by decide +kernel⟩) (single (j:=65) ⟨mirrorDigits 65, by decide +kernel⟩)) (join (single (j:=66) ⟨mirrorDigits 66, by decide +kernel⟩) (single (j:=67) ⟨mirrorDigits 67, by decide +kernel⟩))) (join (join (single (j:=68) ⟨mirrorDigits 68, by decide +kernel⟩) (single (j:=69) ⟨mirrorDigits 69, by decide +kernel⟩)) (join (single (j:=70) ⟨mirrorDigits 70, by decide +kernel⟩) (single (j:=71) ⟨mirrorDigits 71, by decide +kernel⟩)))) (join (join (join (single (j:=72) ⟨mirrorDigits 72, by decide +kernel⟩) (single (j:=73) ⟨mirrorDigits 73, by decide +kernel⟩)) (join (single (j:=74) ⟨mirrorDigits 74, by decide +kernel⟩) (single (j:=75) ⟨mirrorDigits 75, by decide +kernel⟩))) (join (join (single (j:=76) ⟨mirrorDigits 76, by decide +kernel⟩) (single (j:=77) ⟨mirrorDigits 77, by decide +kernel⟩)) (join (single (j:=78) ⟨mirrorDigits 78, by decide +kernel⟩) (single (j:=79) ⟨mirrorDigits 79, by decide +kernel⟩)))))

theorem rows080to096 : Segment 80 96 :=
  (join (join (join (join (single (j:=80) ⟨mirrorDigits 80, by decide +kernel⟩) (single (j:=81) ⟨mirrorDigits 81, by decide +kernel⟩)) (join (single (j:=82) ⟨mirrorDigits 82, by decide +kernel⟩) (single (j:=83) ⟨mirrorDigits 83, by decide +kernel⟩))) (join (join (single (j:=84) ⟨mirrorDigits 84, by decide +kernel⟩) (single (j:=85) ⟨mirrorDigits 85, by decide +kernel⟩)) (join (single (j:=86) ⟨mirrorDigits 86, by decide +kernel⟩) (single (j:=87) ⟨mirrorDigits 87, by decide +kernel⟩)))) (join (join (join (single (j:=88) ⟨mirrorDigits 88, by decide +kernel⟩) (single (j:=89) ⟨mirrorDigits 89, by decide +kernel⟩)) (join (single (j:=90) ⟨mirrorDigits 90, by decide +kernel⟩) (single (j:=91) ⟨mirrorDigits 91, by decide +kernel⟩))) (join (join (single (j:=92) ⟨mirrorDigits 92, by decide +kernel⟩) (single (j:=93) ⟨mirrorDigits 93, by decide +kernel⟩)) (join (single (j:=94) ⟨mirrorDigits 94, by decide +kernel⟩) (single (j:=95) ⟨mirrorDigits 95, by decide +kernel⟩)))))

theorem rows064to096 : Segment 64 96 :=
  (join rows064to080 rows080to096)

theorem rows096to112 : Segment 96 112 :=
  (join (join (join (join (single (j:=96) ⟨mirrorDigits 96, by decide +kernel⟩) (single (j:=97) ⟨mirrorDigits 97, by decide +kernel⟩)) (join (single (j:=98) ⟨mirrorDigits 98, by decide +kernel⟩) (single (j:=99) ⟨mirrorDigits 99, by decide +kernel⟩))) (join (join (single (j:=100) ⟨mirrorDigits 100, by decide +kernel⟩) (single (j:=101) ⟨mirrorDigits 101, by decide +kernel⟩)) (join (single (j:=102) ⟨mirrorDigits 102, by decide +kernel⟩) (single (j:=103) ⟨mirrorDigits 103, by decide +kernel⟩)))) (join (join (join (single (j:=104) ⟨mirrorDigits 104, by decide +kernel⟩) (single (j:=105) ⟨mirrorDigits 105, by decide +kernel⟩)) (join (single (j:=106) ⟨mirrorDigits 106, by decide +kernel⟩) (single (j:=107) ⟨mirrorDigits 107, by decide +kernel⟩))) (join (join (single (j:=108) ⟨mirrorDigits 108, by decide +kernel⟩) (single (j:=109) ⟨mirrorDigits 109, by decide +kernel⟩)) (join (single (j:=110) ⟨mirrorDigits 110, by decide +kernel⟩) (single (j:=111) ⟨mirrorDigits 111, by decide +kernel⟩)))))

theorem rows112to128 : Segment 112 128 :=
  (join (join (join (join (single (j:=112) ⟨mirrorDigits 112, by decide +kernel⟩) (single (j:=113) ⟨mirrorDigits 113, by decide +kernel⟩)) (join (single (j:=114) ⟨mirrorDigits 114, by decide +kernel⟩) (single (j:=115) ⟨mirrorDigits 115, by decide +kernel⟩))) (join (join (single (j:=116) ⟨mirrorDigits 116, by decide +kernel⟩) (single (j:=117) ⟨mirrorDigits 117, by decide +kernel⟩)) (join (single (j:=118) ⟨mirrorDigits 118, by decide +kernel⟩) (single (j:=119) ⟨mirrorDigits 119, by decide +kernel⟩)))) (join (join (join (single (j:=120) ⟨mirrorDigits 120, by decide +kernel⟩) (single (j:=121) ⟨mirrorDigits 121, by decide +kernel⟩)) (join (single (j:=122) ⟨mirrorDigits 122, by decide +kernel⟩) (single (j:=123) ⟨mirrorDigits 123, by decide +kernel⟩))) (join (join (single (j:=124) ⟨mirrorDigits 124, by decide +kernel⟩) (single (j:=125) ⟨mirrorDigits 125, by decide +kernel⟩)) (join (single (j:=126) ⟨mirrorDigits 126, by decide +kernel⟩) (single (j:=127) ⟨mirrorDigits 127, by decide +kernel⟩)))))

theorem rows096to128 : Segment 96 128 :=
  (join rows096to112 rows112to128)

theorem rows064to128 : Segment 64 128 :=
  (join rows064to096 rows096to128)

theorem rows000to128 : Segment 0 128 :=
  (join rows000to064 rows064to128)

theorem rows128to144 : Segment 128 144 :=
  (join (join (join (join (single (j:=128) ⟨mirrorDigits 128, by decide +kernel⟩) (single (j:=129) ⟨mirrorDigits 129, by decide +kernel⟩)) (join (single (j:=130) ⟨mirrorDigits 130, by decide +kernel⟩) (single (j:=131) ⟨mirrorDigits 131, by decide +kernel⟩))) (join (join (single (j:=132) ⟨mirrorDigits 132, by decide +kernel⟩) (single (j:=133) ⟨mirrorDigits 133, by decide +kernel⟩)) (join (single (j:=134) ⟨mirrorDigits 134, by decide +kernel⟩) (single (j:=135) ⟨mirrorDigits 135, by decide +kernel⟩)))) (join (join (join (single (j:=136) ⟨mirrorDigits 136, by decide +kernel⟩) (single (j:=137) ⟨mirrorDigits 137, by decide +kernel⟩)) (join (single (j:=138) ⟨mirrorDigits 138, by decide +kernel⟩) (single (j:=139) ⟨mirrorDigits 139, by decide +kernel⟩))) (join (join (single (j:=140) ⟨mirrorDigits 140, by decide +kernel⟩) (single (j:=141) ⟨mirrorDigits 141, by decide +kernel⟩)) (join (single (j:=142) ⟨mirrorDigits 142, by decide +kernel⟩) (single (j:=143) ⟨mirrorDigits 143, by decide +kernel⟩)))))

theorem rows144to160 : Segment 144 160 :=
  (join (join (join (join (single (j:=144) ⟨mirrorDigits 144, by decide +kernel⟩) (single (j:=145) ⟨mirrorDigits 145, by decide +kernel⟩)) (join (single (j:=146) ⟨mirrorDigits 146, by decide +kernel⟩) (single (j:=147) ⟨mirrorDigits 147, by decide +kernel⟩))) (join (join (single (j:=148) ⟨mirrorDigits 148, by decide +kernel⟩) (single (j:=149) ⟨mirrorDigits 149, by decide +kernel⟩)) (join (single (j:=150) ⟨mirrorDigits 150, by decide +kernel⟩) (single (j:=151) ⟨mirrorDigits 151, by decide +kernel⟩)))) (join (join (join (single (j:=152) ⟨mirrorDigits 152, by decide +kernel⟩) (single (j:=153) ⟨mirrorDigits 153, by decide +kernel⟩)) (join (single (j:=154) ⟨mirrorDigits 154, by decide +kernel⟩) (single (j:=155) ⟨mirrorDigits 155, by decide +kernel⟩))) (join (join (single (j:=156) ⟨mirrorDigits 156, by decide +kernel⟩) (single (j:=157) ⟨mirrorDigits 157, by decide +kernel⟩)) (join (single (j:=158) ⟨mirrorDigits 158, by decide +kernel⟩) (single (j:=159) ⟨mirrorDigits 159, by decide +kernel⟩)))))

theorem rows128to160 : Segment 128 160 :=
  (join rows128to144 rows144to160)

theorem rows160to176 : Segment 160 176 :=
  (join (join (join (join (single (j:=160) ⟨mirrorDigits 160, by decide +kernel⟩) (single (j:=161) ⟨mirrorDigits 161, by decide +kernel⟩)) (join (single (j:=162) ⟨mirrorDigits 162, by decide +kernel⟩) (single (j:=163) ⟨mirrorDigits 163, by decide +kernel⟩))) (join (join (single (j:=164) ⟨mirrorDigits 164, by decide +kernel⟩) (single (j:=165) ⟨mirrorDigits 165, by decide +kernel⟩)) (join (single (j:=166) ⟨mirrorDigits 166, by decide +kernel⟩) (single (j:=167) ⟨mirrorDigits 167, by decide +kernel⟩)))) (join (join (join (single (j:=168) ⟨mirrorDigits 168, by decide +kernel⟩) (single (j:=169) ⟨mirrorDigits 169, by decide +kernel⟩)) (join (single (j:=170) ⟨mirrorDigits 170, by decide +kernel⟩) (single (j:=171) ⟨mirrorDigits 171, by decide +kernel⟩))) (join (join (single (j:=172) ⟨mirrorDigits 172, by decide +kernel⟩) (single (j:=173) ⟨mirrorDigits 173, by decide +kernel⟩)) (join (single (j:=174) ⟨mirrorDigits 174, by decide +kernel⟩) (single (j:=175) ⟨mirrorDigits 175, by decide +kernel⟩)))))

theorem rows176to192 : Segment 176 192 :=
  (join (join (join (join (single (j:=176) ⟨mirrorDigits 176, by decide +kernel⟩) (single (j:=177) ⟨mirrorDigits 177, by decide +kernel⟩)) (join (single (j:=178) ⟨mirrorDigits 178, by decide +kernel⟩) (single (j:=179) ⟨mirrorDigits 179, by decide +kernel⟩))) (join (join (single (j:=180) ⟨mirrorDigits 180, by decide +kernel⟩) (single (j:=181) ⟨mirrorDigits 181, by decide +kernel⟩)) (join (single (j:=182) ⟨mirrorDigits 182, by decide +kernel⟩) (single (j:=183) ⟨mirrorDigits 183, by decide +kernel⟩)))) (join (join (join (single (j:=184) ⟨mirrorDigits 184, by decide +kernel⟩) (single (j:=185) ⟨mirrorDigits 185, by decide +kernel⟩)) (join (single (j:=186) ⟨mirrorDigits 186, by decide +kernel⟩) (single (j:=187) ⟨mirrorDigits 187, by decide +kernel⟩))) (join (join (single (j:=188) ⟨mirrorDigits 188, by decide +kernel⟩) (single (j:=189) ⟨mirrorDigits 189, by decide +kernel⟩)) (join (single (j:=190) ⟨mirrorDigits 190, by decide +kernel⟩) (single (j:=191) ⟨mirrorDigits 191, by decide +kernel⟩)))))

theorem rows160to192 : Segment 160 192 :=
  (join rows160to176 rows176to192)

theorem rows128to192 : Segment 128 192 :=
  (join rows128to160 rows160to192)

theorem rows192to208 : Segment 192 208 :=
  (join (join (join (join (single (j:=192) ⟨mirrorDigits 192, by decide +kernel⟩) (single (j:=193) ⟨mirrorDigits 193, by decide +kernel⟩)) (join (single (j:=194) ⟨mirrorDigits 194, by decide +kernel⟩) (single (j:=195) ⟨mirrorDigits 195, by decide +kernel⟩))) (join (join (single (j:=196) ⟨mirrorDigits 196, by decide +kernel⟩) (single (j:=197) ⟨mirrorDigits 197, by decide +kernel⟩)) (join (single (j:=198) ⟨mirrorDigits 198, by decide +kernel⟩) (single (j:=199) ⟨mirrorDigits 199, by decide +kernel⟩)))) (join (join (join (single (j:=200) ⟨mirrorDigits 200, by decide +kernel⟩) (single (j:=201) ⟨mirrorDigits 201, by decide +kernel⟩)) (join (single (j:=202) ⟨mirrorDigits 202, by decide +kernel⟩) (single (j:=203) ⟨mirrorDigits 203, by decide +kernel⟩))) (join (join (single (j:=204) ⟨mirrorDigits 204, by decide +kernel⟩) (single (j:=205) ⟨mirrorDigits 205, by decide +kernel⟩)) (join (single (j:=206) ⟨mirrorDigits 206, by decide +kernel⟩) (single (j:=207) ⟨mirrorDigits 207, by decide +kernel⟩)))))

theorem rows208to224 : Segment 208 224 :=
  (join (join (join (join (single (j:=208) ⟨mirrorDigits 208, by decide +kernel⟩) (single (j:=209) ⟨mirrorDigits 209, by decide +kernel⟩)) (join (single (j:=210) ⟨mirrorDigits 210, by decide +kernel⟩) (single (j:=211) ⟨mirrorDigits 211, by decide +kernel⟩))) (join (join (single (j:=212) ⟨mirrorDigits 212, by decide +kernel⟩) (single (j:=213) ⟨mirrorDigits 213, by decide +kernel⟩)) (join (single (j:=214) ⟨mirrorDigits 214, by decide +kernel⟩) (single (j:=215) ⟨mirrorDigits 215, by decide +kernel⟩)))) (join (join (join (single (j:=216) ⟨mirrorDigits 216, by decide +kernel⟩) (single (j:=217) ⟨mirrorDigits 217, by decide +kernel⟩)) (join (single (j:=218) ⟨mirrorDigits 218, by decide +kernel⟩) (single (j:=219) ⟨mirrorDigits 219, by decide +kernel⟩))) (join (join (single (j:=220) ⟨mirrorDigits 220, by decide +kernel⟩) (single (j:=221) ⟨mirrorDigits 221, by decide +kernel⟩)) (join (single (j:=222) ⟨mirrorDigits 222, by decide +kernel⟩) (single (j:=223) ⟨mirrorDigits 223, by decide +kernel⟩)))))

theorem rows192to224 : Segment 192 224 :=
  (join rows192to208 rows208to224)

theorem rows224to240 : Segment 224 240 :=
  (join (join (join (join (single (j:=224) ⟨mirrorDigits 224, by decide +kernel⟩) (single (j:=225) ⟨mirrorDigits 225, by decide +kernel⟩)) (join (single (j:=226) ⟨mirrorDigits 226, by decide +kernel⟩) (single (j:=227) ⟨mirrorDigits 227, by decide +kernel⟩))) (join (join (single (j:=228) ⟨mirrorDigits 228, by decide +kernel⟩) (single (j:=229) ⟨mirrorDigits 229, by decide +kernel⟩)) (join (single (j:=230) ⟨mirrorDigits 230, by decide +kernel⟩) (single (j:=231) ⟨mirrorDigits 231, by decide +kernel⟩)))) (join (join (join (single (j:=232) ⟨mirrorDigits 232, by decide +kernel⟩) (single (j:=233) ⟨mirrorDigits 233, by decide +kernel⟩)) (join (single (j:=234) ⟨mirrorDigits 234, by decide +kernel⟩) (single (j:=235) ⟨mirrorDigits 235, by decide +kernel⟩))) (join (join (single (j:=236) ⟨mirrorDigits 236, by decide +kernel⟩) (single (j:=237) ⟨mirrorDigits 237, by decide +kernel⟩)) (join (single (j:=238) ⟨mirrorDigits 238, by decide +kernel⟩) (single (j:=239) ⟨mirrorDigits 239, by decide +kernel⟩)))))

theorem rows240to256 : Segment 240 256 :=
  (join (join (join (join (single (j:=240) ⟨mirrorDigits 240, by decide +kernel⟩) (single (j:=241) ⟨mirrorDigits 241, by decide +kernel⟩)) (join (single (j:=242) ⟨mirrorDigits 242, by decide +kernel⟩) (single (j:=243) ⟨mirrorDigits 243, by decide +kernel⟩))) (join (join (single (j:=244) ⟨mirrorDigits 244, by decide +kernel⟩) (single (j:=245) ⟨mirrorDigits 245, by decide +kernel⟩)) (join (single (j:=246) ⟨mirrorDigits 246, by decide +kernel⟩) (single (j:=247) ⟨mirrorDigits 247, by decide +kernel⟩)))) (join (join (join (single (j:=248) ⟨mirrorDigits 248, by decide +kernel⟩) (single (j:=249) ⟨mirrorDigits 249, by decide +kernel⟩)) (join (single (j:=250) ⟨mirrorDigits 250, by decide +kernel⟩) (single (j:=251) ⟨mirrorDigits 251, by decide +kernel⟩))) (join (join (single (j:=252) ⟨mirrorDigits 252, by decide +kernel⟩) (single (j:=253) ⟨mirrorDigits 253, by decide +kernel⟩)) (join (single (j:=254) ⟨mirrorDigits 254, by decide +kernel⟩) (single (j:=255) ⟨mirrorDigits 255, by decide +kernel⟩)))))

theorem rows224to256 : Segment 224 256 :=
  (join rows224to240 rows240to256)

theorem rows192to256 : Segment 192 256 :=
  (join rows192to224 rows224to256)

theorem rows128to256 : Segment 128 256 :=
  (join rows128to192 rows192to256)

theorem rows000to256 : Segment 0 256 :=
  (join rows000to128 rows128to256)

theorem rows256to272 : Segment 256 272 :=
  (join (join (join (join (single (j:=256) ⟨mirrorDigits 256, by decide +kernel⟩) (single (j:=257) ⟨mirrorDigits 257, by decide +kernel⟩)) (join (single (j:=258) ⟨mirrorDigits 258, by decide +kernel⟩) (single (j:=259) ⟨mirrorDigits 259, by decide +kernel⟩))) (join (join (single (j:=260) ⟨mirrorDigits 260, by decide +kernel⟩) (single (j:=261) ⟨mirrorDigits 261, by decide +kernel⟩)) (join (single (j:=262) ⟨mirrorDigits 262, by decide +kernel⟩) (single (j:=263) ⟨mirrorDigits 263, by decide +kernel⟩)))) (join (join (join (single (j:=264) ⟨mirrorDigits 264, by decide +kernel⟩) (single (j:=265) ⟨mirrorDigits 265, by decide +kernel⟩)) (join (single (j:=266) ⟨mirrorDigits 266, by decide +kernel⟩) (single (j:=267) ⟨mirrorDigits 267, by decide +kernel⟩))) (join (join (single (j:=268) ⟨mirrorDigits 268, by decide +kernel⟩) (single (j:=269) ⟨mirrorDigits 269, by decide +kernel⟩)) (join (single (j:=270) ⟨mirrorDigits 270, by decide +kernel⟩) (single (j:=271) ⟨mirrorDigits 271, by decide +kernel⟩)))))

theorem rows272to288 : Segment 272 288 :=
  (join (join (join (join (single (j:=272) ⟨mirrorDigits 272, by decide +kernel⟩) (single (j:=273) ⟨mirrorDigits 273, by decide +kernel⟩)) (join (single (j:=274) ⟨mirrorDigits 274, by decide +kernel⟩) (single (j:=275) ⟨mirrorDigits 275, by decide +kernel⟩))) (join (join (single (j:=276) ⟨mirrorDigits 276, by decide +kernel⟩) (single (j:=277) ⟨mirrorDigits 277, by decide +kernel⟩)) (join (single (j:=278) ⟨mirrorDigits 278, by decide +kernel⟩) (single (j:=279) ⟨mirrorDigits 279, by decide +kernel⟩)))) (join (join (join (single (j:=280) ⟨mirrorDigits 280, by decide +kernel⟩) (single (j:=281) ⟨mirrorDigits 281, by decide +kernel⟩)) (join (single (j:=282) ⟨mirrorDigits 282, by decide +kernel⟩) (single (j:=283) ⟨mirrorDigits 283, by decide +kernel⟩))) (join (join (single (j:=284) ⟨mirrorDigits 284, by decide +kernel⟩) (single (j:=285) ⟨mirrorDigits 285, by decide +kernel⟩)) (join (single (j:=286) ⟨mirrorDigits 286, by decide +kernel⟩) (single (j:=287) ⟨mirrorDigits 287, by decide +kernel⟩)))))

theorem rows256to288 : Segment 256 288 :=
  (join rows256to272 rows272to288)

theorem rows288to304 : Segment 288 304 :=
  (join (join (join (join (single (j:=288) ⟨mirrorDigits 288, by decide +kernel⟩) (single (j:=289) ⟨mirrorDigits 289, by decide +kernel⟩)) (join (single (j:=290) ⟨mirrorDigits 290, by decide +kernel⟩) (single (j:=291) ⟨mirrorDigits 291, by decide +kernel⟩))) (join (join (single (j:=292) ⟨mirrorDigits 292, by decide +kernel⟩) (single (j:=293) ⟨mirrorDigits 293, by decide +kernel⟩)) (join (single (j:=294) ⟨mirrorDigits 294, by decide +kernel⟩) (single (j:=295) ⟨mirrorDigits 295, by decide +kernel⟩)))) (join (join (join (single (j:=296) ⟨mirrorDigits 296, by decide +kernel⟩) (single (j:=297) ⟨mirrorDigits 297, by decide +kernel⟩)) (join (single (j:=298) ⟨mirrorDigits 298, by decide +kernel⟩) (single (j:=299) ⟨mirrorDigits 299, by decide +kernel⟩))) (join (join (single (j:=300) ⟨mirrorDigits 300, by decide +kernel⟩) (single (j:=301) ⟨mirrorDigits 301, by decide +kernel⟩)) (join (single (j:=302) ⟨mirrorDigits 302, by decide +kernel⟩) (single (j:=303) ⟨mirrorDigits 303, by decide +kernel⟩)))))

theorem rows304to320 : Segment 304 320 :=
  (join (join (join (join (single (j:=304) ⟨mirrorDigits 304, by decide +kernel⟩) (single (j:=305) ⟨mirrorDigits 305, by decide +kernel⟩)) (join (single (j:=306) ⟨mirrorDigits 306, by decide +kernel⟩) (single (j:=307) ⟨mirrorDigits 307, by decide +kernel⟩))) (join (join (single (j:=308) ⟨mirrorDigits 308, by decide +kernel⟩) (single (j:=309) ⟨mirrorDigits 309, by decide +kernel⟩)) (join (single (j:=310) ⟨mirrorDigits 310, by decide +kernel⟩) (single (j:=311) ⟨mirrorDigits 311, by decide +kernel⟩)))) (join (join (join (single (j:=312) ⟨mirrorDigits 312, by decide +kernel⟩) (single (j:=313) ⟨mirrorDigits 313, by decide +kernel⟩)) (join (single (j:=314) ⟨mirrorDigits 314, by decide +kernel⟩) (single (j:=315) ⟨mirrorDigits 315, by decide +kernel⟩))) (join (join (single (j:=316) ⟨mirrorDigits 316, by decide +kernel⟩) (single (j:=317) ⟨mirrorDigits 317, by decide +kernel⟩)) (join (single (j:=318) ⟨mirrorDigits 318, by decide +kernel⟩) (single (j:=319) ⟨mirrorDigits 319, by decide +kernel⟩)))))

theorem rows288to320 : Segment 288 320 :=
  (join rows288to304 rows304to320)

theorem rows256to320 : Segment 256 320 :=
  (join rows256to288 rows288to320)

theorem rows320to336 : Segment 320 336 :=
  (join (join (join (join (single (j:=320) ⟨mirrorDigits 320, by decide +kernel⟩) (single (j:=321) ⟨mirrorDigits 321, by decide +kernel⟩)) (join (single (j:=322) ⟨mirrorDigits 322, by decide +kernel⟩) (single (j:=323) ⟨mirrorDigits 323, by decide +kernel⟩))) (join (join (single (j:=324) ⟨mirrorDigits 324, by decide +kernel⟩) (single (j:=325) ⟨mirrorDigits 325, by decide +kernel⟩)) (join (single (j:=326) ⟨mirrorDigits 326, by decide +kernel⟩) (single (j:=327) ⟨mirrorDigits 327, by decide +kernel⟩)))) (join (join (join (single (j:=328) ⟨mirrorDigits 328, by decide +kernel⟩) (single (j:=329) ⟨mirrorDigits 329, by decide +kernel⟩)) (join (single (j:=330) ⟨mirrorDigits 330, by decide +kernel⟩) (single (j:=331) ⟨mirrorDigits 331, by decide +kernel⟩))) (join (join (single (j:=332) ⟨mirrorDigits 332, by decide +kernel⟩) (single (j:=333) ⟨mirrorDigits 333, by decide +kernel⟩)) (join (single (j:=334) ⟨mirrorDigits 334, by decide +kernel⟩) (single (j:=335) ⟨mirrorDigits 335, by decide +kernel⟩)))))

theorem rows336to352 : Segment 336 352 :=
  (join (join (join (join (single (j:=336) ⟨mirrorDigits 336, by decide +kernel⟩) (single (j:=337) ⟨mirrorDigits 337, by decide +kernel⟩)) (join (single (j:=338) ⟨mirrorDigits 338, by decide +kernel⟩) (single (j:=339) ⟨mirrorDigits 339, by decide +kernel⟩))) (join (join (single (j:=340) ⟨mirrorDigits 340, by decide +kernel⟩) (single (j:=341) ⟨mirrorDigits 341, by decide +kernel⟩)) (join (single (j:=342) ⟨mirrorDigits 342, by decide +kernel⟩) (single (j:=343) ⟨mirrorDigits 343, by decide +kernel⟩)))) (join (join (join (single (j:=344) ⟨mirrorDigits 344, by decide +kernel⟩) (single (j:=345) ⟨mirrorDigits 345, by decide +kernel⟩)) (join (single (j:=346) ⟨mirrorDigits 346, by decide +kernel⟩) (single (j:=347) ⟨mirrorDigits 347, by decide +kernel⟩))) (join (join (single (j:=348) ⟨mirrorDigits 348, by decide +kernel⟩) (single (j:=349) ⟨mirrorDigits 349, by decide +kernel⟩)) (join (single (j:=350) ⟨mirrorDigits 350, by decide +kernel⟩) (single (j:=351) ⟨mirrorDigits 351, by decide +kernel⟩)))))

theorem rows320to352 : Segment 320 352 :=
  (join rows320to336 rows336to352)

theorem rows352to368 : Segment 352 368 :=
  (join (join (join (join (single (j:=352) ⟨mirrorDigits 352, by decide +kernel⟩) (single (j:=353) ⟨mirrorDigits 353, by decide +kernel⟩)) (join (single (j:=354) ⟨mirrorDigits 354, by decide +kernel⟩) (single (j:=355) ⟨mirrorDigits 355, by decide +kernel⟩))) (join (join (single (j:=356) ⟨mirrorDigits 356, by decide +kernel⟩) (single (j:=357) ⟨mirrorDigits 357, by decide +kernel⟩)) (join (single (j:=358) ⟨mirrorDigits 358, by decide +kernel⟩) (single (j:=359) ⟨mirrorDigits 359, by decide +kernel⟩)))) (join (join (join (single (j:=360) ⟨mirrorDigits 360, by decide +kernel⟩) (single (j:=361) ⟨mirrorDigits 361, by decide +kernel⟩)) (join (single (j:=362) ⟨mirrorDigits 362, by decide +kernel⟩) (single (j:=363) ⟨mirrorDigits 363, by decide +kernel⟩))) (join (join (single (j:=364) ⟨mirrorDigits 364, by decide +kernel⟩) (single (j:=365) ⟨mirrorDigits 365, by decide +kernel⟩)) (join (single (j:=366) ⟨mirrorDigits 366, by decide +kernel⟩) (single (j:=367) ⟨mirrorDigits 367, by decide +kernel⟩)))))

theorem rows368to384 : Segment 368 384 :=
  (join (join (join (join (single (j:=368) ⟨mirrorDigits 368, by decide +kernel⟩) (single (j:=369) ⟨mirrorDigits 369, by decide +kernel⟩)) (join (single (j:=370) ⟨mirrorDigits 370, by decide +kernel⟩) (single (j:=371) ⟨mirrorDigits 371, by decide +kernel⟩))) (join (join (single (j:=372) ⟨mirrorDigits 372, by decide +kernel⟩) (single (j:=373) ⟨mirrorDigits 373, by decide +kernel⟩)) (join (single (j:=374) ⟨mirrorDigits 374, by decide +kernel⟩) (single (j:=375) ⟨mirrorDigits 375, by decide +kernel⟩)))) (join (join (join (single (j:=376) ⟨mirrorDigits 376, by decide +kernel⟩) (single (j:=377) ⟨mirrorDigits 377, by decide +kernel⟩)) (join (single (j:=378) ⟨mirrorDigits 378, by decide +kernel⟩) (single (j:=379) ⟨mirrorDigits 379, by decide +kernel⟩))) (join (join (single (j:=380) ⟨mirrorDigits 380, by decide +kernel⟩) (single (j:=381) ⟨mirrorDigits 381, by decide +kernel⟩)) (join (single (j:=382) ⟨mirrorDigits 382, by decide +kernel⟩) (single (j:=383) ⟨mirrorDigits 383, by decide +kernel⟩)))))

theorem rows352to384 : Segment 352 384 :=
  (join rows352to368 rows368to384)

theorem rows320to384 : Segment 320 384 :=
  (join rows320to352 rows352to384)

theorem rows256to384 : Segment 256 384 :=
  (join rows256to320 rows320to384)

theorem rows384to400 : Segment 384 400 :=
  (join (join (join (join (single (j:=384) ⟨mirrorDigits 384, by decide +kernel⟩) (single (j:=385) ⟨mirrorDigits 385, by decide +kernel⟩)) (join (single (j:=386) ⟨mirrorDigits 386, by decide +kernel⟩) (single (j:=387) ⟨mirrorDigits 387, by decide +kernel⟩))) (join (join (single (j:=388) ⟨mirrorDigits 388, by decide +kernel⟩) (single (j:=389) ⟨mirrorDigits 389, by decide +kernel⟩)) (join (single (j:=390) ⟨mirrorDigits 390, by decide +kernel⟩) (single (j:=391) ⟨mirrorDigits 391, by decide +kernel⟩)))) (join (join (join (single (j:=392) ⟨mirrorDigits 392, by decide +kernel⟩) (single (j:=393) ⟨mirrorDigits 393, by decide +kernel⟩)) (join (single (j:=394) ⟨mirrorDigits 394, by decide +kernel⟩) (single (j:=395) ⟨mirrorDigits 395, by decide +kernel⟩))) (join (join (single (j:=396) ⟨mirrorDigits 396, by decide +kernel⟩) (single (j:=397) ⟨mirrorDigits 397, by decide +kernel⟩)) (join (single (j:=398) ⟨mirrorDigits 398, by decide +kernel⟩) (single (j:=399) ⟨mirrorDigits 399, by decide +kernel⟩)))))

theorem rows400to416 : Segment 400 416 :=
  (join (join (join (join (single (j:=400) ⟨mirrorDigits 400, by decide +kernel⟩) (single (j:=401) ⟨mirrorDigits 401, by decide +kernel⟩)) (join (single (j:=402) ⟨mirrorDigits 402, by decide +kernel⟩) (single (j:=403) ⟨mirrorDigits 403, by decide +kernel⟩))) (join (join (single (j:=404) ⟨mirrorDigits 404, by decide +kernel⟩) (single (j:=405) ⟨mirrorDigits 405, by decide +kernel⟩)) (join (single (j:=406) ⟨mirrorDigits 406, by decide +kernel⟩) (single (j:=407) ⟨mirrorDigits 407, by decide +kernel⟩)))) (join (join (join (single (j:=408) ⟨mirrorDigits 408, by decide +kernel⟩) (single (j:=409) ⟨mirrorDigits 409, by decide +kernel⟩)) (join (single (j:=410) ⟨mirrorDigits 410, by decide +kernel⟩) (single (j:=411) ⟨mirrorDigits 411, by decide +kernel⟩))) (join (join (single (j:=412) ⟨mirrorDigits 412, by decide +kernel⟩) (single (j:=413) ⟨mirrorDigits 413, by decide +kernel⟩)) (join (single (j:=414) ⟨mirrorDigits 414, by decide +kernel⟩) (single (j:=415) ⟨mirrorDigits 415, by decide +kernel⟩)))))

theorem rows384to416 : Segment 384 416 :=
  (join rows384to400 rows400to416)

theorem rows416to432 : Segment 416 432 :=
  (join (join (join (join (single (j:=416) ⟨mirrorDigits 416, by decide +kernel⟩) (single (j:=417) ⟨mirrorDigits 417, by decide +kernel⟩)) (join (single (j:=418) ⟨mirrorDigits 418, by decide +kernel⟩) (single (j:=419) ⟨mirrorDigits 419, by decide +kernel⟩))) (join (join (single (j:=420) ⟨mirrorDigits 420, by decide +kernel⟩) (single (j:=421) ⟨mirrorDigits 421, by decide +kernel⟩)) (join (single (j:=422) ⟨mirrorDigits 422, by decide +kernel⟩) (single (j:=423) ⟨mirrorDigits 423, by decide +kernel⟩)))) (join (join (join (single (j:=424) ⟨mirrorDigits 424, by decide +kernel⟩) (single (j:=425) ⟨mirrorDigits 425, by decide +kernel⟩)) (join (single (j:=426) ⟨mirrorDigits 426, by decide +kernel⟩) (single (j:=427) ⟨mirrorDigits 427, by decide +kernel⟩))) (join (join (single (j:=428) ⟨mirrorDigits 428, by decide +kernel⟩) (single (j:=429) ⟨mirrorDigits 429, by decide +kernel⟩)) (join (single (j:=430) ⟨mirrorDigits 430, by decide +kernel⟩) (single (j:=431) ⟨mirrorDigits 431, by decide +kernel⟩)))))

theorem rows432to448 : Segment 432 448 :=
  (join (join (join (join (single (j:=432) ⟨mirrorDigits 432, by decide +kernel⟩) (single (j:=433) ⟨mirrorDigits 433, by decide +kernel⟩)) (join (single (j:=434) ⟨mirrorDigits 434, by decide +kernel⟩) (single (j:=435) ⟨mirrorDigits 435, by decide +kernel⟩))) (join (join (single (j:=436) ⟨mirrorDigits 436, by decide +kernel⟩) (single (j:=437) ⟨mirrorDigits 437, by decide +kernel⟩)) (join (single (j:=438) ⟨mirrorDigits 438, by decide +kernel⟩) (single (j:=439) ⟨mirrorDigits 439, by decide +kernel⟩)))) (join (join (join (single (j:=440) ⟨mirrorDigits 440, by decide +kernel⟩) (single (j:=441) ⟨mirrorDigits 441, by decide +kernel⟩)) (join (single (j:=442) ⟨mirrorDigits 442, by decide +kernel⟩) (single (j:=443) ⟨mirrorDigits 443, by decide +kernel⟩))) (join (join (single (j:=444) ⟨mirrorDigits 444, by decide +kernel⟩) (single (j:=445) ⟨mirrorDigits 445, by decide +kernel⟩)) (join (single (j:=446) ⟨mirrorDigits 446, by decide +kernel⟩) (single (j:=447) ⟨mirrorDigits 447, by decide +kernel⟩)))))

theorem rows416to448 : Segment 416 448 :=
  (join rows416to432 rows432to448)

theorem rows384to448 : Segment 384 448 :=
  (join rows384to416 rows416to448)

theorem rows448to464 : Segment 448 464 :=
  (join (join (join (join (single (j:=448) ⟨mirrorDigits 448, by decide +kernel⟩) (single (j:=449) ⟨mirrorDigits 449, by decide +kernel⟩)) (join (single (j:=450) ⟨mirrorDigits 450, by decide +kernel⟩) (single (j:=451) ⟨mirrorDigits 451, by decide +kernel⟩))) (join (join (single (j:=452) ⟨mirrorDigits 452, by decide +kernel⟩) (single (j:=453) ⟨mirrorDigits 453, by decide +kernel⟩)) (join (single (j:=454) ⟨mirrorDigits 454, by decide +kernel⟩) (single (j:=455) ⟨mirrorDigits 455, by decide +kernel⟩)))) (join (join (join (single (j:=456) ⟨mirrorDigits 456, by decide +kernel⟩) (single (j:=457) ⟨mirrorDigits 457, by decide +kernel⟩)) (join (single (j:=458) ⟨mirrorDigits 458, by decide +kernel⟩) (single (j:=459) ⟨mirrorDigits 459, by decide +kernel⟩))) (join (join (single (j:=460) ⟨mirrorDigits 460, by decide +kernel⟩) (single (j:=461) ⟨mirrorDigits 461, by decide +kernel⟩)) (join (single (j:=462) ⟨mirrorDigits 462, by decide +kernel⟩) (single (j:=463) ⟨mirrorDigits 463, by decide +kernel⟩)))))

theorem rows464to480 : Segment 464 480 :=
  (join (join (join (join (single (j:=464) ⟨mirrorDigits 464, by decide +kernel⟩) (single (j:=465) ⟨mirrorDigits 465, by decide +kernel⟩)) (join (single (j:=466) ⟨mirrorDigits 466, by decide +kernel⟩) (single (j:=467) ⟨mirrorDigits 467, by decide +kernel⟩))) (join (join (single (j:=468) ⟨mirrorDigits 468, by decide +kernel⟩) (single (j:=469) ⟨mirrorDigits 469, by decide +kernel⟩)) (join (single (j:=470) ⟨mirrorDigits 470, by decide +kernel⟩) (single (j:=471) ⟨mirrorDigits 471, by decide +kernel⟩)))) (join (join (join (single (j:=472) ⟨mirrorDigits 472, by decide +kernel⟩) (single (j:=473) ⟨mirrorDigits 473, by decide +kernel⟩)) (join (single (j:=474) ⟨mirrorDigits 474, by decide +kernel⟩) (single (j:=475) ⟨mirrorDigits 475, by decide +kernel⟩))) (join (join (single (j:=476) ⟨mirrorDigits 476, by decide +kernel⟩) (single (j:=477) ⟨mirrorDigits 477, by decide +kernel⟩)) (join (single (j:=478) ⟨mirrorDigits 478, by decide +kernel⟩) (single (j:=479) ⟨mirrorDigits 479, by decide +kernel⟩)))))

theorem rows448to480 : Segment 448 480 :=
  (join rows448to464 rows464to480)

theorem rows480to496 : Segment 480 496 :=
  (join (join (join (join (single (j:=480) ⟨mirrorDigits 480, by decide +kernel⟩) (single (j:=481) ⟨mirrorDigits 481, by decide +kernel⟩)) (join (single (j:=482) ⟨mirrorDigits 482, by decide +kernel⟩) (single (j:=483) ⟨mirrorDigits 483, by decide +kernel⟩))) (join (join (single (j:=484) ⟨mirrorDigits 484, by decide +kernel⟩) (single (j:=485) ⟨mirrorDigits 485, by decide +kernel⟩)) (join (single (j:=486) ⟨mirrorDigits 486, by decide +kernel⟩) (single (j:=487) ⟨mirrorDigits 487, by decide +kernel⟩)))) (join (join (join (single (j:=488) ⟨mirrorDigits 488, by decide +kernel⟩) (single (j:=489) ⟨mirrorDigits 489, by decide +kernel⟩)) (join (single (j:=490) ⟨mirrorDigits 490, by decide +kernel⟩) (single (j:=491) ⟨mirrorDigits 491, by decide +kernel⟩))) (join (join (single (j:=492) ⟨mirrorDigits 492, by decide +kernel⟩) (single (j:=493) ⟨mirrorDigits 493, by decide +kernel⟩)) (join (single (j:=494) ⟨mirrorDigits 494, by decide +kernel⟩) (single (j:=495) ⟨mirrorDigits 495, by decide +kernel⟩)))))

theorem rows496to512 : Segment 496 512 :=
  (join (join (join (join (single (j:=496) ⟨mirrorDigits 496, by decide +kernel⟩) (single (j:=497) ⟨mirrorDigits 497, by decide +kernel⟩)) (join (single (j:=498) ⟨mirrorDigits 498, by decide +kernel⟩) (single (j:=499) ⟨mirrorDigits 499, by decide +kernel⟩))) (join (join (single (j:=500) ⟨mirrorDigits 500, by decide +kernel⟩) (single (j:=501) ⟨mirrorDigits 501, by decide +kernel⟩)) (join (single (j:=502) ⟨mirrorDigits 502, by decide +kernel⟩) (single (j:=503) ⟨mirrorDigits 503, by decide +kernel⟩)))) (join (join (join (single (j:=504) ⟨mirrorDigits 504, by decide +kernel⟩) (single (j:=505) ⟨mirrorDigits 505, by decide +kernel⟩)) (join (single (j:=506) ⟨mirrorDigits 506, by decide +kernel⟩) (single (j:=507) ⟨mirrorDigits 507, by decide +kernel⟩))) (join (join (single (j:=508) ⟨mirrorDigits 508, by decide +kernel⟩) (single (j:=509) ⟨mirrorDigits 509, by decide +kernel⟩)) (join (single (j:=510) ⟨mirrorDigits 510, by decide +kernel⟩) (single (j:=511) ⟨mirrorDigits 511, by decide +kernel⟩)))))

theorem rows480to512 : Segment 480 512 :=
  (join rows480to496 rows496to512)

theorem rows448to512 : Segment 448 512 :=
  (join rows448to480 rows480to512)

theorem rows384to512 : Segment 384 512 :=
  (join rows384to448 rows448to512)

theorem rows256to512 : Segment 256 512 :=
  (join rows256to384 rows384to512)

theorem rows000to512 : Segment 0 512 :=
  (join rows000to256 rows256to512)

theorem checked_rows (j : Nat) (hj : j < 512) : Valid j :=
  rows000to512 j (Nat.zero_le _) hj

end EffectiveMackeyGleason.MirrorGrid

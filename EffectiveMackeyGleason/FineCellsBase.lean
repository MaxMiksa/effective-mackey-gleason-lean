import EffectiveMackeyGleason.MirrorCells

/-!
Integer certificates for the mirror envelope. Each row uses one numeral
containing two 41-bit fields per mesh point. The numeral generator supplies
witnesses only. The kernel checks both cube inequalities and the entire
cleared cost inequality by reduction, independently for each row.
-/

namespace EffectiveMackeyGleason.FineGrid

def m : Nat := 1024
def scale : Nat := 1099511627776
def L : Nat := 102400
def t (j : Nat) := max (143360 - 280*j) (max 86016 (58368 + 54*j))
def P (j : Nat) := Nat.mul 2199023255552 (t j)

open EffectiveMackeyGleason.MirrorGrid (sq err block)

def a (j i : Nat) := sq (Nat.mul (Nat.mul (Nat.add 1024 i) (Nat.sub 1048576 (Nat.mul j i))) 1073741824)
def b (j i : Nat) := sq (Nat.mul (Nat.mul (Nat.sub 1024 i) (Nat.add 1048576 (Nat.mul (Nat.add j 1) i))) 1073741824)

def left (d i : Nat) := Nat.mod (Nat.shiftRight d (Nat.mul 82 i)) 2199023255552
def right (d i : Nat) := Nat.mod (Nat.shiftRight d (Nat.add (Nat.mul 82 i) 41)) 2199023255552
def y (d i : Nat) := Nat.add (left d i) (right d i)
def v (d i : Nat) := Nat.mul 104857600 (y d i)
-- Difference of two squared positive parts handles all three sign cases.
def term (j d i : Nat) :=
  Nat.sub (sq (Nat.sub (Nat.add (P j) (v d (Nat.add i 1))) (v d i)))
    (sq (Nat.sub (v d (Nat.add i 1)) (v d i)))

def error (j d : Nat) := block (fun i => Nat.add (err (a j i) (left d i)) (err (b j i) (right d i))) 10 0
def total (j d : Nat) := Nat.sub (block (term j d) 10 0) (term j d 1023)

def U (j : Nat) := 2 * P j * scale
def Q (j : Nat) := 2 * m * U j
def R (j : Nat) := 256 * (m + j + 1)

-- Separate the peak from all other rows at the preceding millionth.
def gap (j : Nat) := if j = 512 then 129985 else 129986

def excess (j d : Nat) :=
  (gap j * (Q j * L) + 1000000 * (t j * U j + total j d)) * R j + 1 -
  1000000 * (t j * 127 * m) * Q j

def checkRow (j d : Nat) := Nat.add (error j d) (excess j d)
def Valid (j : Nat) : Prop := ∃ d, checkRow j d = 0

private def estimate (x : Nat) : Nat :=
  let r := (List.range 32).foldl (fun r _ => (2*r + x/(r*r))/3) 2199023255552
  if r^3 < x then r+1 else r

private def digits (j : Nat) : Nat :=
  (List.range 1024).foldr (fun i d =>
    (((d <<< 41) + estimate (b j i)) <<< 41) + estimate (a j i)) 0

elab "fineDigits " j:num : term => return Lean.mkRawNatLit (digits j.getNat)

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

end EffectiveMackeyGleason.FineGrid

import Lean

/-! Integer upper envelopes for symmetric piecewise affine potentials.
The grids have denominator 512 and the ordinates have denominator 2^28.
A segment contains two half-grid endpoints with a single dual price.
-/

namespace EffectiveMackeyGleason.Joint

def value (g j : Nat) := Nat.mod (Nat.shiftRight g (Nat.mul 29 j)) 536870912
def price (d i : Nat) := Nat.mod (Nat.shiftRight d (Nat.mul 9 i)) 512

def square (x : Nat) := Nat.mul x x

/-- Ceiling of the integral of the positive part of 2au + q - b.
Subtracting the second square includes the case q > b. -/
def increment (a b q : Nat) :=
  Nat.div (Nat.add (Nat.sub (square (Nat.sub (Nat.add (Nat.mul 2 a) q) b))
    (square (Nat.sub q b))) (Nat.sub (Nat.mul 4 a) 1)) (Nat.mul 4 a)

def intercept (g i j : Nat) := Nat.add (value g j) (value g (Nat.sub i j))

def gain (g i a j : Nat) :=
  increment a (intercept g i (Nat.add j 1)) (intercept g i j)

def accumulate (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (accumulate f k) (f k)

def gross (g i a : Nat) := Nat.add (Nat.add (intercept g i (Nat.div i 2))
  (Nat.mul (Nat.mod i 2) (Nat.div a 2))) (accumulate (gain g i a) (Nat.div i 2))

def penalty (i a : Nat) :=
  Nat.div (Nat.mul (Nat.mul (Nat.mul a 20) i) (Nat.sub 1024 i)) 41984

def bound (g i t : Nat) :=
  Nat.div (Nat.add (Nat.sub (gross g i (Nat.mul 8192 t)) (penalty i (Nat.mul 8192 t))) 1) 2

def larger (x y : Nat) := Nat.add x (Nat.sub y x)
def distance (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)

def endpoint (g d i : Nat) :=
  larger (bound g i (price d (Nat.sub i 1))) (bound g i (price d (Nat.min i 511)))

def correction (v j : Nat) :=
  let i := Nat.mul 2 j
  Nat.sub (value v (Nat.add i 1)) (Nat.div (Nat.add (value v i) (value v (Nat.add i 2))) 2)

def compress (v j : Nat) :=
  Nat.add (value v (Nat.mul 2 j))
    (larger (if j = 0 then 0 else correction v (j-1))
      (if j = 256 then 0 else correction v j))

def initialError (i : Nat) (g : Nat) :=
  distance (value g i) (Nat.mul (Nat.mul 4096 i) (Nat.sub 512 i))

def rowError (g d v h p i : Nat) :=
  Nat.add (distance (value v i) (endpoint g d i))
    (Nat.add (Nat.sub 1 (price d (Nat.min i 511)))
      (Nat.add (distance (value h i) (compress v (Nat.min i (Nat.sub 512 i))))
        (Nat.sub (value h i) p)))

def Checked (g d v h p l r : Nat) : Prop :=
  ∀ i, l ≤ i → i < r → rowError g d v h p i = 0

theorem splitChecked {g d v h p l m r : Nat}
    (hl : Checked g d v h p l m) (hr : Checked g d v h p m r) :
    Checked g d v h p l r := by
  intro i hi hj
  by_cases e : i < m
  · exact hl i hi e
  · exact hr i (by omega) hj

theorem pointChecked {g d v h p i : Nat} (e : rowError g d v h p i = 0) :
    Checked g d v h p i (i+1) := by
  intro j hj hk
  rwa [show j = i by omega]

def Certified (g d v h p : Nat) : Prop :=
  Checked g d v h p 0 513 ∧ value h 256 = p

end EffectiveMackeyGleason.Joint

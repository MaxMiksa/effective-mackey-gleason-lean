import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Star.Basic

namespace EMG.Tail
section
variable {R : Type*} [Ring R]

/-- Ordered identities in the support corner. -/
theorem gram_polynomial (A : R) :
    (2-A)*(2-A)+A*(3-A) = 4-A := by
    simp only [show (4:R) = 1+1+1+1 by norm_num, show (3:R) = 1+1+1 by norm_num,
      show (2:R) = 1+1 by norm_num]
    noncomm_ring

theorem ordered_gram (A V : R) :
    (1-V*(2-A))*(1-(2-A)*V)-V*(4-A)*V =
      1-V*(2-A)-(2-A)*V-V*A*(3-A)*V := by
    simp only [show (4:R) = 1+1+1+1 by norm_num, show (3:R) = 1+1+1 by norm_num,
      show (2:R) = 1+1 by norm_num]
    noncomm_ring

theorem column_gram (A W : R) :
    (1-W)*A*(1-W)+1+((3-A)-W*(2-A)-(2-A)*W-W*A*W) =
      4*(1-W) := by
    simp only [show (4:R) = 1+1+1+1 by norm_num, show (3:R) = 1+1+1 by norm_num,
      show (2:R) = 1+1 by norm_num]
    noncomm_ring

theorem transfer_gram (A V S : R) (square : S*S = 3-A) (comm : S*A = A*S) :
    S*(1-V*(2-A)-(2-A)*V-V*A*(3-A)*V)*S =
    (3-A)-(S*V*S)*(2-A)-(2-A)*(S*V*S)-(S*V*S)*A*(S*V*S) := by
  have eq : (S*V*S)*A*(S*V*S) = S*V*A*(3-A)*V*S := by
    calc
      _ = S*V*(S*A)*S*V*S := by simp only [mul_assoc]
      _ = S*V*A*(S*S)*V*S := by rw [comm]; simp only [mul_assoc]
      _ = _ := by rw [square]
  have b : (2-A)*S = S*(2-A) := by rw [sub_mul,mul_sub,comm,two_mul,mul_two]
  rw [eq,show S*V*S*(2-A) = S*V*(2-A)*S by rw [mul_assoc (S*V),← b,← mul_assoc (S*V)],
    show (2-A)*(S*V*S) = S*(2-A)*V*S by rw [← mul_assoc,← mul_assoc,b]]
  simp only [mul_sub,sub_mul,mul_one,square,mul_assoc]

theorem orthogonal_column (a W L H : R) (h : L*H+L*H = a*W) :
    a*(1-W)-a+(L*H+L*H) = 0 := by rw [h]; noncomm_ring

theorem rectangle_entry (a W D u : R) (inv : (4*(1-W))*D = 1) :
    4*(a*(1-W)*D*(-u)) = -(a*u) := by
  calc
    _ = -(a*((4*(1-W))*D)*u) := by
        rw [show (4:R) = 1+1+1+1 by norm_num]
        noncomm_ring
    _ = _ := by rw [inv,mul_one]

variable [StarRing R]

theorem compressed_gram (J T V A : R) (hT : T = 1-(2-A)*V)
    (sa : star A = A) (sv : star V = V)
    (iso : star J*J+V*(4-A)*V = star T*T) :
    star J*J = 1-V*(2-A)-(2-A)*V-V*A*(3-A)*V := by
  rw [← ordered_gram]
  rw [hT,star_sub,star_one,star_mul,star_sub,star_ofNat,sa,sv] at iso
  exact eq_sub_of_add_eq iso

theorem range_projection (Y D : R) (sa : star D = D)
    (inv : (star Y*Y)*D = 1) :
    star (Y*D*star Y) = Y*D*star Y ∧
      (Y*D*star Y)*(Y*D*star Y) = Y*D*star Y := by
  constructor
  · simp only [star_mul,star_star,sa,mul_assoc]
  · calc
      _ = Y*D*((star Y*Y)*D)*star Y := by simp only [mul_assoc]
      _ = _ := by rw [inv,mul_one]

end
end EMG.Tail

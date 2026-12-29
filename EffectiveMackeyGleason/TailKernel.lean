import EffectiveMackeyGleason.TailGram

namespace EMG.Tail
variable {R : Type*} [Ring R] [StarRing R]

theorem kernel_symmetry {V B T : R} (v : star V = V) (b : star B = B)
    (inv : (1+B*V)*T = 1) : star (V*T) = V*T := by
  have rev := congrArg star inv
  rw [star_mul,star_add,star_one,star_mul,b,v] at rev
  rw [star_mul,v]
  calc
    _ = star T*(V*((1+B*V)*T)) := by rw [inv,mul_one]
    _ = star T*(1+V*B)*(V*T) := by noncomm_ring
    _ = _ := by rw [rev,one_mul]

theorem kernel_compression {Q V T A : R}
    (v : star V = V) (a : star A = A) (inv : (1+(2-A)*V)*T = 1)
    (iso : star Q*Q+V*(4-A)*V = 1) :
    star (Q*T)*(Q*T) = 1-(V*T)*(2-A)-(2-A)*(V*T)-(V*T)*A*(3-A)*(V*T) := by
  have sym := kernel_symmetry v (show star (2-A) = 2-A by rw [star_sub,star_ofNat,a]) inv
  have t : T = 1-(2-A)*(V*T) := by
    rw [add_mul,one_mul,mul_assoc] at inv
    exact eq_sub_of_add_eq inv
  apply compressed_gram _ _ _ _ t a sym
  have eq : star T*V = V*T := by rwa [star_mul,v] at sym
  calc
    _ = star T*(star Q*Q+V*(4-A)*V)*T := by
      rw [star_mul,← eq]
      simp only [mul_add,add_mul,mul_assoc]
      rw [eq]
    _ = _ := by rw [iso,mul_one]

/-- Starting with an isometric kernel column, the ordered Gram calculation
gives the norm and both orthogonality equations for a common cancellation. -/
theorem common_column {a Q V T S L₁ L₂ : R}
    (sa : star a = a) (sv : star V = V) (ss : star S = S)
    (square : S*S = 3-a*a) (comm : S*a = a*S)
    (inv : (1+(2-a*a)*V)*T = 1) (iso : star Q*Q+V*(4-a*a)*V = 1)
    (kernel : L₁*Q+L₁*Q = a*S*V) (same : L₁ = L₂) :
    let W := S*(V*T)*S
    let H := Q*T*S
    star W = W ∧
    a*(1-W)-a+(L₁*H+L₁*H) = 0 ∧ a*(1-W)-a+(L₂*H+L₂*H) = 0 ∧
    star (a*(1-W))*(a*(1-W))+1+star H*H = 4*(1-W) := by
  intro W H
  have aa : star (a*a) = a*a := by rw [star_mul,sa]
  have ct : S*(a*a) = (a*a)*S := by rw [← mul_assoc,comm,mul_assoc,comm,mul_assoc]
  have sym := kernel_symmetry sv (show star (2-a*a) = 2-a*a by rw [star_sub,star_ofNat,aa]) inv
  have sw : star W = W := by
    unfold W
    rw [star_mul,star_mul,ss,sym,← mul_assoc S]
  have ort : a*(1-W)-a+(L₁*H+L₁*H) = 0 := by
    apply orthogonal_column
    calc
      _ = (L₁*Q+L₁*Q)*T*S := by simp only [H,add_mul,mul_assoc]
      _ = _ := by rw [kernel]; simp only [W,mul_assoc]
  refine ⟨sw,ort,by rw [← same]; exact ort,?_⟩
  have hh : star H*H = (3-a*a)-W*(2-a*a)-(2-a*a)*W-W*(a*a)*W := by
    calc
      _ = S*(star (Q*T)*(Q*T))*S := by
        unfold H
        rw [star_mul,ss]
        simp only [mul_assoc]
      _ = _ := by
        rw [kernel_compression sv aa inv iso]
        exact transfer_gram _ _ _ square ct
  rw [star_mul,star_sub,star_one,sw,sa,hh]
  exact (show (1-W)*a*(a*(1-W))+1+((3-a*a)-W*(2-a*a)-(2-a*a)*W-W*(a*a)*W) =
    4*(1-W) by simpa only [mul_assoc] using column_gram (a*a) W)

end EMG.Tail

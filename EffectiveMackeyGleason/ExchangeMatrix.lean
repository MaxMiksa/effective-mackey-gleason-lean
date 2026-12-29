import EffectiveMackeyGleason.ExchangeSupport

noncomputable section
namespace EMG.Realize
open scoped Matrix.L2OpNorm
variable {n : ℕ}
set_option maxHeartbeats 1800000

theorem difference (p q : Point n) (h : Commute p.val q.val) :
    ∃ a : Point n, a.val = p.val - p.val*q.val := by
  have h₁ : (p.val-p.val*q.val)*p.val = p.val-p.val*q.val := by
    rw [sub_mul,mul_assoc,h.eq.symm,← mul_assoc,p.property.2]
  have h₂ : (p.val-p.val*q.val)*q.val = 0 := by
    rw [sub_mul,mul_assoc,q.property.2,sub_self]
  exact ⟨⟨_,(p.property.1.sub (show (p.val*q.val).IsHermitian from by
    change star (p.val*q.val) = _
    rw [star_mul,show star p.val = p.val from p.property.1,
      show star q.val = q.val from q.property.1,h.eq])),
    by rw [mul_sub,← mul_assoc,h₁,h₂,sub_zero]⟩,rfl⟩

theorem supports {p v : Space n} (hp : p*p = p) (e : v * star v = p) :
    p*v = v := by
  have k : (p*v-v)*star (p*v-v) = 0 := by
    have h : (p*v-v)*star v = 0 := by rw [sub_mul,mul_assoc,e,hp,sub_self]
    rw [star_sub,star_mul,mul_sub,← mul_assoc,h,zero_mul,sub_zero]
  have x : ‖star (star (p*v-v)) * star (p*v-v)‖ = ‖star (p*v-v)‖ * ‖star (p*v-v)‖ :=
    CStarRing.norm_star_mul_self
  rw [star_star,k,norm_zero,norm_star] at x
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_self_eq_zero.mp x.symm)))

theorem symmetry_cut (s : Space n) (hs : star s = s) (h : s*s = 1) :
    ∃ e : Point n, 1-(e.val+e.val) = s := by
  let e := (1/2:ℝ) • (1-s)
  have he : e+e = 1-s := by unfold e; rw [← add_smul]; norm_num
  have he' : e.IsHermitian := by
    change star e = e
    simp only [e,star_smul,star_trivial,star_sub,star_one,hs]
  have he'' : e*e = e := by
    have z : (1-s)*(1-s) = (2:ℝ) • (1-s) := by
      rw [two_smul,sub_mul,one_mul,mul_sub,mul_one,h]
      abel
    unfold e
    rw [smul_mul_assoc,mul_smul_comm,z,smul_smul,smul_smul]
    norm_num
  exact ⟨⟨e,he',he''⟩,by change 1-(e+e) = _; rw [he,sub_sub_cancel]⟩

theorem matrix_swaps (n : ℕ) : Swaps n := by
  intro p q hr hc
  obtain ⟨a,ha⟩ := difference p q hc
  obtain ⟨b,hb⟩ := difference q p hc.symm
  rw [← hc.eq] at hb
  have rank : a.val.rank = b.val.rank := by
    suffices h : (a.val.rank : ℝ) = b.val.rank by exact_mod_cast h
    rw [← rank_trace,← rank_trace,ha,hb,Matrix.trace_sub,Matrix.trace_sub,
      Complex.sub_re,Complex.sub_re,rank_trace,rank_trace,hr]
  obtain ⟨v,va,vb⟩ := equivalent a b rank
  have av := supports a.property.2 va
  have bv : b.val*star v = star v := supports b.property.2 (by rw [star_star,vb])
  have va' : star v*a.val = star v := by
    simpa only [star_mul, show star a.val = a.val from a.property.1] using congrArg star av
  have vb' : v*b.val = v := by
    simpa only [star_mul, star_star,show star b.val = b.val from b.property.1] using congrArg star bv
  have pa : p.val*a.val = a.val := by rw [ha,mul_sub,← mul_assoc,p.property.2]
  have aq : a.val*q.val = 0 := by rw [ha,sub_mul,mul_assoc,q.property.2,sub_self]
  have pb : p.val*b.val = 0 := by rw [hb,mul_sub,← mul_assoc,p.property.2,sub_self]
  have bq : b.val*q.val = b.val := by rw [hb,sub_mul,mul_assoc,q.property.2]
  have ab : a.val*b.val = 0 := by rw [hb,mul_sub,aq,hc.eq,← mul_assoc,aq,zero_mul,sub_self]
  have ba := orth_rev (p:=a) (q:=b) ab
  have bv₀ : b.val*v = 0 := by rw [← av,← mul_assoc,ba,zero_mul]
  have av₀ : a.val*star v = 0 := by rw [← bv,← mul_assoc,ab,zero_mul]
  have v₂ : v*v = 0 := by calc
    _ = v*b.val*v := by rw [vb']
    _ = _ := by rw [mul_assoc,bv₀,mul_zero]
  have w₂ : star v*star v = 0 := by simpa only [star_mul,star_zero] using congrArg star v₂
  let u := v+star v
  let w := a.val+b.val
  have uu : u*u = w := by
    simp only [u,w,add_mul,mul_add,v₂,w₂,va,vb,zero_add,add_zero]
    exact add_comm _ _
  have wu : w*u = u := by
    simp only [u,w,add_mul,mul_add,av,bv,av₀,bv₀,zero_add,add_zero]
  have uw : u*w = u := by rw [← uu,← mul_assoc,uu,wu]
  have ww : w*w = w := by rw [← uu,← mul_assoc,uu,wu,uu]
  let s := 1-w+u
  have ss : s*s = 1 := by
    simp only [s,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,uu,uw,wu,ww]
    abel
  have star_s : star s = s := by
    simp only [s,u,w,star_add,star_sub,star_one,star_star,show star a.val = a.val from a.property.1,
      show star b.val = b.val from b.property.1]
    abel
  have pv : p.val*v = v := by rw [← av,← mul_assoc,pa]
  have pv₀ : p.val*star v = 0 := by rw [← bv,← mul_assoc,pb,zero_mul]
  have vq : v*q.val = v := by rw [← vb',mul_assoc,bq]
  have vq₀ : star v*q.val = 0 := by rw [← va',mul_assoc,aq,mul_zero]
  have sq : s*q.val = p.val*s := by
    simp only [s,w,u,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,aq,bq,pa,pb,pv,pv₀,vq,vq₀]
    rw [ha,hb]
    abel
  obtain ⟨e,he⟩ := symmetry_cut s star_s ss
  refine ⟨e,?_⟩
  change (1-(e.val+e.val))*q.val*(1-(e.val+e.val)) = _
  rw [he,sq,mul_assoc,ss,mul_one]

end EMG.Realize

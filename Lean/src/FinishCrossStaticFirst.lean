import FinishCrossStaticOrdinary

/-! main.tex 809–830, class C.
The first two *ordinary* left-symbol coefficients. A pair (a,d)
represents a - iεd. In particular the adjoint of a real symbol has
d = tr ∂x∂ξ a. Keeping both coefficients until the product has been
formed fixes the two different signs in Side.combine. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean

variable {q a b d : Pair → ℝ} {h R : ℝ} {Q : Quantizer}

theorem directional (h : ℝ) (ha : ContDiff ℝ ∞ a) (v z : Pair) :
    dir v (a ∘ scalePhase h) z = dir (scalePhase h v) a (scalePhase h z) := by
  have he := (((ha.differentiable (by simp)) (scalePhase h z)).hasFDerivAt.comp
    z (scalePhase h).hasFDerivAt).fderiv
  exact DFunLike.congr_fun he v

theorem dir_p (h : ℝ) (ha : ContDiff ℝ ∞ a) (v : Plane) :
    dir (0,v) (a ∘ scalePhase h) = dir (0,v) a ∘ scalePhase h := by
  funext z
  rw [directional h ha,scalePhase_apply,smul_zero] <;> rfl

theorem dir_x (h : ℝ) (ha : ContDiff ℝ ∞ a) (v : Plane) (z : Pair) :
    dir (v,0) (a ∘ scalePhase h) z = unit h * dir (v,0) a (scalePhase h z) := by
  have hv : scalePhase h (v,0) = unit h • (v,(0:Plane)) := by
    change (unit h • v,(0:Plane)) = (unit h • v,unit h • (0:Plane))
    rw [smul_zero]
  rw [directional h ha,hv,dir,map_smul,smul_eq_mul] <;> rfl

theorem grad_x (h : ℝ) (ha : ContDiff ℝ ∞ a) (z : Pair) :
    dx (a ∘ scalePhase h) z = unit h • dx a (scalePhase h z) := by
  ext i
  change dx (a ∘ scalePhase h) z i = unit h * dx a (scalePhase h z) i
  rw [(components (ha.comp (scalePhase h).contDiff) z i).1,
    (components ha _ i).1,dir_x h ha]

theorem grad_p (h : ℝ) (ha : ContDiff ℝ ∞ a) (z : Pair) :
    dp (a ∘ scalePhase h) z = dp a (scalePhase h z) := by
  ext i
  rw [(components (ha.comp (scalePhase h).contDiff) z i).2,
    (components ha _ i).2,dir_p h ha] <;> rfl

theorem trace_scale (h : ℝ) (ha : ContDiff ℝ ∞ a) :
    mixedTrace (a ∘ scalePhase h) = unit h • (mixedTrace a ∘ scalePhase h) := by
  funext z
  have trace (u : Pair → ℝ) (w : Pair) : mixedTrace u w =
      ∑ i : Fin 2, dir (axis i,0) (dir (0,axis i) u) w := rfl
  rw [Pi.smul_apply,smul_eq_mul,Function.comp_apply,trace,trace,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [dir_p h ha (axis i),dir_x h (dir_smooth ha (0,axis i))]

theorem adj_scale (h : ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    adjointTerm (a ∘ scalePhase h) (b ∘ scalePhase h) =
      unit h • (adjointTerm a b ∘ scalePhase h) := by
  funext z
  simp only [adjointTerm,trace_scale h ha,grad_p h ha,grad_x h hb,real_inner_smul_right,
    Pi.smul_apply,Function.comp_apply,smul_eq_mul]
  ring

theorem correction_scale (h : ℝ) (hq : ContDiff ℝ ∞ q) (a d : Pair → ℝ) :
    correction (q ∘ scalePhase h) (a ∘ scalePhase h) (unit h • (d ∘ scalePhase h)) =
      unit h • (correction q a d ∘ scalePhase h) := by
  funext z
  simp only [correction,trace_scale h hq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.mul_apply,Function.comp_apply]
  ring

theorem cross_scale (s : Side) (h : ℝ) (hq : ContDiff ℝ ∞ q) (ha : ContDiff ℝ ∞ a) :
    cross s (q ∘ scalePhase h) (a ∘ scalePhase h) = unit h • (cross s q a ∘ scalePhase h) := by
  funext z
  cases s
  · change dir (dp (q ∘ scalePhase h) z,0) (a ∘ scalePhase h) z =
      unit h * dir (dp q (scalePhase h z),0) a (scalePhase h z)
    rw [grad_p h hq,dir_x h ha]
  change dir (0,-dx (q ∘ scalePhase h) z) (a ∘ scalePhase h) z =
    unit h * dir (0,-dx q (scalePhase h z)) a (scalePhase h z)
  rw [grad_x h hq,dir_p h ha,Function.comp_apply]
  have hv (v : Plane) : ((0:Plane),-(unit h • v)) = unit h • ((0:Plane),-v) := by
    change ((0:Plane),-(unit h • v)) = (unit h • (0:Plane),unit h • -v)
    rw [smul_zero,smul_neg]
  rw [hv,dir,map_smul,smul_eq_mul] <;> rfl

theorem transport_weight (p : Left Q) (hh : 0 < h) (ha : Limited R a) (r : ℝ) :
    transport hh ((h*r) • action h a) =
      (gap h*r) • action (gap h) (unit h • (a ∘ scalePhase h)) := by
  obtain ⟨S,hS⟩ := limit_of_compact (ha.smooth.comp (scalePhase h).contDiff)
    (compact_scale hh ha.pure.compact)
  rw [transport_smul,transport_action p hh ha,action_smul (step_pos hh) hS,smul_smul,
    mul_right_comm (gap h) r (unit h),step_length hh]

theorem transport_leading (p : Left Q) (hh : 0 < h) (s : Side) (hq : ContDiff ℝ ∞ q)
    (ha : Limited R a) (hd : Limited R d) :
    transport hh (leading s h q a d) =
      leading s (gap h) (q ∘ scalePhase h) (a ∘ scalePhase h) (unit h • (d ∘ scalePhase h)) := by
  have h₁ := transport_weight p hh (limited_correction hq ha hd) (1/2)
  have h₂ := transport_weight p hh (limited_cross s hq ha) 1
  rw [mul_one,mul_one] at h₂
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_one] at h₁
  have he (Y Z : Op) : transport hh (s.combine Y Z) =
      s.combine (transport hh Y) (transport hh Z) := by
    cases s <;> simp only [Side.combine,map_add,map_sub]
  unfold leading
  rw [he,map_sub,transport_action p hh (pin ha hq),map_smul,h₁,map_smul,h₂,
    correction_scale h hq,cross_scale s h hq ha.smooth] <;> rfl

/-- Coordinates in the two-dimensional phase planes, including the
placement of the zero component of a directional derivative. -/
theorem basis_plane (v : Plane) : v = v 0 • axis 0 + v 1 • axis 1 := by
  ext i
  fin_cases i <;> simp [axis,EuclideanSpace.single_apply]

theorem dot_x (ha : ContDiff ℝ ∞ a) (z : Pair) (v : Plane) :
    inner ℝ v (dx a z) = fderiv ℝ a z (v,0) := by
  have hv : (v,(0:Plane)) = v 0 • (axis 0,(0:Plane)) + v 1 • (axis 1,(0:Plane)) := by
    apply Prod.ext
    · exact basis_plane v
    change (0:Plane) = v 0 • (0:Plane) + v 1 • (0:Plane)
    simp
  rw [hv,map_add,map_smul,map_smul,PiLp.inner_apply,Fin.sum_univ_two,
    (components ha z 0).1,(components ha z 1).1]
  simp only [dir,Real.inner_apply,smul_eq_mul] <;> ring

theorem dot_p (ha : ContDiff ℝ ∞ a) (z : Pair) (v : Plane) :
    inner ℝ (dp a z) v = fderiv ℝ a z (0,v) := by
  have hv : ((0:Plane),v) = v 0 • ((0:Plane),axis 0) + v 1 • ((0:Plane),axis 1) := by
    apply Prod.ext
    · change (0:Plane) = v 0 • (0:Plane) + v 1 • (0:Plane)
      simp
    exact basis_plane v
  rw [hv,map_add,map_smul,map_smul,PiLp.inner_apply,Fin.sum_univ_two,
    (components ha z 0).2,(components ha z 1).2]
  simp only [dir,Real.inner_apply,smul_eq_mul] <;> ring

structure First where
  principal : Pair → ℝ
  secondary : Pair → ℝ

def First.product (u v : First) : First :=
  ⟨u.principal*v.principal,fun z => u.secondary z * v.principal z +
    u.principal z * v.secondary z + inner ℝ (dp u.principal z) (dx v.principal z)⟩

def First.operator (h : ℝ) (u : First) :=
  action h u.principal - Complex.I • (h • action h u.secondary)

def First.profile (q : Pair → ℝ) : First := ⟨q,(1/2:ℝ) • mixedTrace q⟩

def First.attach (s : Side) (q : Pair → ℝ) (u : First) :=
  match s with
  | .before => (First.profile q).product u
  | .after => u.product (First.profile q)

theorem first_pair (a b : Pair → ℝ) :
    First.product ⟨a,mixedTrace a⟩ ⟨b,0⟩ = ⟨a*b,adjointTerm a b⟩ := by
  unfold adjointTerm
  simp [First.product]

theorem first_before (q d : Pair → ℝ) (ha : ContDiff ℝ ∞ a) :
    First.attach .before q ⟨a,d⟩ =
      ⟨q*a,(1/2:ℝ) • correction q a d + cross .before q a⟩ := by
  have he : (fun z => ((1/2:ℝ) • mixedTrace q) z * a z + q z * d z +
      inner ℝ (dp q z) (dx a z)) = (1/2:ℝ) • correction q a d + cross .before q a := by
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,correction,smul_eq_mul,
      cross,Side.velocity,dot_x ha]
    ring
  exact congrArg (First.mk (q*a)) he

theorem first_after (q d : Pair → ℝ) (ha : ContDiff ℝ ∞ a) :
    First.attach .after q ⟨a,d⟩ =
      ⟨q*a,(1/2:ℝ) • correction q a d - cross .after q a⟩ := by
  have he : (fun z => d z * q z + a z * ((1/2:ℝ) • mixedTrace q) z +
      inner ℝ (dp a z) (dx q z)) = (1/2:ℝ) • correction q a d - cross .after q a := by
    funext z
    have hv : ((0:Plane),-dx q z) = -((0:Plane),dx q z) := by
      change ((0:Plane),-dx q z) = (-(0:Plane),-dx q z)
      rw [neg_zero]
    simp only [correction,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,
      smul_eq_mul,cross,Side.velocity,dot_p ha,hv,map_neg]
    ring
  exact congrArg₂ First.mk (mul_comm a q) he

theorem first_leading (hh : 0 < h) (s : Side) (hq : ContDiff ℝ ∞ q)
    (ha : Limited R a) (hd : Limited R d) :
    First.operator h (First.attach s q ⟨a,d⟩) = leading s h q a d := by
  have hc := limited_correction hq ha hd
  have hf : h * (1/2:ℝ) = h/2 := by ring
  cases s
  · rw [first_before q d ha.smooth]
    simp only [First.operator,leading,Side.combine,
      action_add hh (hc.smul (1/2)) (limited_cross .before hq ha),
      action_smul hh hc,smul_add,smul_smul h (1/2:ℝ),hf]
    abel
  rw [first_after q d ha.smooth]
  simp only [First.operator,leading,Side.combine,
    action_sub hh (hc.smul (1/2)) (limited_cross .after hq ha),
    action_smul hh hc,smul_sub,smul_smul h (1/2:ℝ),hf]
  abel

#print axioms directional
#print axioms dir_p
#print axioms dir_x
#print axioms grad_x
#print axioms grad_p
#print axioms trace_scale
#print axioms adj_scale
#print axioms correction_scale
#print axioms cross_scale
#print axioms transport_weight
#print axioms transport_leading
#print axioms basis_plane
#print axioms dot_x
#print axioms dot_p
#print axioms first_pair
#print axioms first_before
#print axioms first_after
#print axioms first_leading
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
end

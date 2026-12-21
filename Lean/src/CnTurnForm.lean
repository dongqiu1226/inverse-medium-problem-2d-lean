import CnMoser

/-!
Appendix A, lines 2752–2755. Derive the signed turning integral from the initial circle by differentiating the angular one-form. No global branch of the angle and no separate turning theorem are needed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def turnU (x y : Scalar) : Scalar := fun t u ↦ x t u*U y t u - y t u*U x t u
def turnT (x y : Scalar) : Scalar := fun t u ↦ x t u*T y t u - y t u*T x t u

variable {x y : Scalar} {t u L : ℝ}

theorem near_partial (h : smoothNear x (t,u)) :
    smoothNear (T x) (t,u) ∧ smoothNear (U x) (t,u) := by
  have hg (a : Axes) : ∀ᶠ z in 𝓝 (t,u),
      ContDiffAt ℝ ∞ (fun v ↦ fderiv ℝ (unpair x) v a) z := by
    filter_upwards [h.near] with z hz
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (unpair x)) z := hz.here.fderiv_right (by simp)
    exact hd.clm_apply contDiffAt_const
  constructor
  · unfold smoothNear
    filter_upwards [hg (1,0),eventually_eventually_nhds.mpr h.T_formula] with z hz he
    exact hz.congr_of_eventuallyEq he
  · unfold smoothNear
    filter_upwards [hg (0,1),eventually_eventually_nhds.mpr h.U_formula] with z hz he
    exact hz.congr_of_eventuallyEq he

theorem turn_smooth (hx : smoothNear x (t,u)) (hy : smoothNear y (t,u)) :
    smoothNear (turnT x y) (t,u) := by
  have h₁ := (near_partial hx).1
  have h₂ := (near_partial hy).1
  unfold smoothNear at *
  filter_upwards [hx,hy,h₁,h₂] with z ha hb hc hd
  exact (ha.mul hd).sub (hb.mul hc)

theorem angular_det {f g ft gt fu gu : ℝ}
    (h : f^2+g^2=1) (ht : 2*f*ft+2*g*gt=0) (hu : 2*f*fu+2*g*gu=0) :
    ft*gu-gt*fu=0 := by
  have h₁ : f*(ft*gu-gt*fu)=0 := by
    linear_combination (gu/2)*ht - (gt/2)*hu
  have h₂ : g*(ft*gu-gt*fu)=0 := by
    linear_combination (ft/2)*hu - (fu/2)*ht
  linear_combination f*h₁+g*h₂-(ft*gu-gt*fu)*h

theorem orthogonal_partials {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (he : ∀ᶠ s in 𝓝 t, (f s)^2+(g s)^2=1) :
    2*f t*a+2*g t*b=0 := by
  have h₀ : (fun s ↦ f s^2+g s^2) =ᶠ[𝓝 t] fun _ ↦ 1 := he
  have h₁ := ((hf.pow 2).add (hg.pow 2)).congr_of_eventuallyEq h₀.symm
  simpa using h₁.unique (hasDerivAt_const t (1:ℝ))

theorem closed_turn (hx : smoothNear x (t,u)) (hy : smoothNear y (t,u))
    (he : ∀ᶠ s in 𝓝 t, ∀ v, (x s v)^2+(y s v)^2=1) :
    HasDerivAt (fun s ↦ turnU x y s u) (U (turnT x y) t u) t := by
  have ht := orthogonal_partials hx.once.first hy.once.first (he.mono fun _ h ↦ h u)
  have hu := orthogonal_partials hx.once.second hy.once.second
    (Eventually.of_forall (he.self_of_nhds))
  have hd := angular_det (he.self_of_nhds u) ht hu
  have h₁ := (hx.once.first.mul hy.twice.second.first).sub
    (hy.once.first.mul hx.twice.second.first)
  have h₂ := (hx.once.second.mul hy.twice.first.second).sub
    (hy.once.second.mul hx.twice.first.second)
  have h₃ : U (turnT x y) t u = U x t u*T y t u+x t u*U (T y) t u -
      (U y t u*T x t u+y t u*U (T x) t u) := h₂.deriv
  rw [h₃,hx.twice.commute,hy.twice.commute]
  convert h₁ using 1 <;> try rfl
  all_goals linarith only [hd]

theorem upper_continuity
    (h : ∀ s ∈ Icc 0 L, ∀ v, ContDiffAt ℝ ∞ (unpair x) (s,v)) :
    ContinuousOn (unpair (U x)) (box L) := by
  let G := fun z ↦ fderiv ℝ (unpair x) z (0,1)
  have hg : ContinuousOn G (box L) := by
    intro z hz
    have hc : ContDiffAt ℝ 0 (fderiv ℝ (unpair x)) z :=
      (h z.1 hz.1 z.2).fderiv_right (by norm_num)
    exact (hc.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  exact hg.congr fun z hz ↦ coordinate_U (f := x) (t := z.1) (u := z.2)
    ((h _ hz.1 _).differentiableAt (by norm_num))

#print axioms near_partial
#print axioms turn_smooth
#print axioms angular_det
#print axioms orthogonal_partials
#print axioms closed_turn
#print axioms upper_continuity

end Helmholtz.Concentration.Shortening.Rounding.Moser
end

import Helmholtz.P1S5Minimize
import Helmholtz.P1S5Multiplier
import Helmholtz.P1RayPositive

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Every H⁻¹ limit used in the compactness proof admits supported L²
approximants converging strongly even in H⁻¹ᐟ². Their H⁻¹ norms
are not renormalized after taking midpoints.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.P1Positive
open MeasureTheory Filter FourierTransform
open scoped Topology
set_option maxHeartbeats 1100000

theorem freq_scale (a : ℝ) (v : Contrast) : freq (a • v) = a • freq v := by
  have he : realLift (a • v) = a • realLift v :=
    map_smul (Complex.ofRealCLM.compLpL 2 volume) a v
  change 𝓕 (realLift (a • v)) = a • 𝓕 (realLift v)
  rw [he]
  exact (Lp.fourierTransformₗᵢ Plane ℂ).toLinearEquiv.toLinearMap.map_smul_of_tower a (realLift v)

theorem freq_addition (v w : Contrast) : freq (v+w) = freq v + freq w := by
  have he : realLift (v+w) = realLift v + realLift w :=
    map_add (Complex.ofRealCLM.compLpL 2 volume) v w
  change 𝓕 (realLift (v+w)) = 𝓕 (realLift v) + 𝓕 (realLift w)
  rw [he]
  exact map_add (Lp.fourierTransformₗᵢ Plane ℂ) _ _

theorem mult_scale (f : Contrast → State) (m : Plane → ℝ)
    (hf : ∀ v, ⇑(f v) =ᵐ[volume] divide v m) (a : ℝ) (v : Contrast) :
    f (a • v) = a • f v := by
  apply Lp.ext
  filter_upwards [hf (a • v),hf v,Lp.coeFn_smul a (freq v),Lp.coeFn_smul a (f v)]
    with ξ he hv hs ht
  rw [he,ht,Pi.smul_apply,hv,divide,divide,freq_scale,hs,Pi.smul_apply,smul_comm]

theorem mult_addition (f : Contrast → State) (m : Plane → ℝ)
    (hf : ∀ v, ⇑(f v) =ᵐ[volume] divide v m) (v w : Contrast) :
    f (v+w) = f v + f w := by
  apply Lp.ext
  filter_upwards [hf (v+w),hf v,hf w,Lp.coeFn_add (freq v) (freq w),Lp.coeFn_add (f v) (f w)]
    with ξ he hv hw hs ht
  rw [he,ht,Pi.add_apply,hv,hw,divide,divide,divide,freq_addition,hs,Pi.add_apply,smul_add]

theorem down_scale (a : ℝ) (v : Contrast) : down (a • v) = a • down v :=
  mult_scale down weight down_ae a v

theorem half_scale (a : ℝ) (v : Contrast) : half (a • v) = a • half v :=
  mult_scale half _ half_ae a v

theorem down_addition (v w : Contrast) : down (v+w) = down v + down w :=
  mult_addition down weight down_ae v w

theorem half_addition (v w : Contrast) : half (v+w) = half v + half w :=
  mult_addition half _ half_ae v w

def Lift (x y : State) : Prop := ∃ v, Supported v ∧ down v = x ∧ half v = y

theorem mid_lift : Mid Lift := by
  rintro _ _ _ _ ⟨v,hv,rfl,rfl⟩ ⟨w,hw,rfl,rfl⟩
  have hs : Supported (v+w) := by
    filter_upwards [hv,hw,Lp.coeFn_add v w] with x hx hy he
    intro h
    rw [he,Pi.add_apply,hx h,hy h,add_zero]
  exact ⟨_,supported_smul hs (1/2),by rw [down_scale,down_addition],
    by rw [half_scale,half_addition]⟩

theorem near_lift {z : State} (hz : z ∈ Limits) : Near Lift z 1 := by
  intro ε hε
  obtain ⟨x,⟨v,hv,hp,hx⟩,he⟩ := Metric.mem_closure_iff.mp hz ε hε
  let a := (negativeHalf v)⁻¹
  have hd : down (a • v) = x := (down_scale _ _).trans hx
  refine ⟨x,half (a • v),⟨_,supported_smul hv a,hd,rfl⟩,by rwa [dist_comm],?_⟩
  rw [half_scale,norm_smul,half_norm,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  simp [hp.ne']

theorem half_lift {z : State} (hz : z ∈ Limits) :
    ∃ (v : ℕ → Contrast) (u : State), (∀ i, Supported (v i)) ∧
      Tendsto (fun i => down (v i)) atTop (𝓝 z) ∧
      Tendsto (fun i => half (v i)) atTop (𝓝 u) := by
  obtain ⟨x,y,u,hg,hx,hy⟩ := strong_lift mid_lift (near_lift hz)
  choose v hv hd hh using hg
  exact ⟨v,u,hv,by simpa only [hd] using hx,by simpa only [hh] using hy⟩

#print axioms freq_scale
#print axioms freq_addition
#print axioms mult_scale
#print axioms mult_addition
#print axioms down_scale
#print axioms half_scale
#print axioms down_addition
#print axioms half_addition
#print axioms mid_lift
#print axioms near_lift
#print axioms half_lift
end Helmholtz.P1S5Gain
end

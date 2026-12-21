import NextB2Packets

/-! A uniform half-derivative for angular backprojection with C³
spatial coefficients. Fourier expansion is continuous on the plane.
Integrating the envelope explicitly avoids a torus extension. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Riesz (phase phase_norm)
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter FourierTransform Set
set_option maxHeartbeats 2400000

variable {s : Survey} {S : Set Medium} {a : Medium} {g : Coeffs} {k : Coefficient}
  {R c B C D L A : ℝ} {F : SpectrumE}

def componentHat (s : Survey) (a : Medium) (k : Coefficient) (v : InData s.b)
    (z : Plane) : SpectrumE := 𝓕 (packet s a k v z)

theorem component_meas (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hk : Amplitude k L) (v : InData s.b) :
    Measurable (Function.uncurry (componentHat s a k v)) := by
  have hc : Continuous (fun p : (Plane × Plane) × Plane => phase p.2 p.1.2) := by
    unfold phase;fun_prop
  have hm := hc.measurable.mul ((packet_meas h hk v).comp
    (measurable_fst.fst.prodMk measurable_snd))
  have he : Function.uncurry (componentHat s a k v) = fun p : Plane × Plane =>
      ∫ x, phase x p.2 * packet s a k v p.1 x := by
    funext p
    rw [Function.uncurry,componentHat,Real.fourier_eq']
    rfl
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem component_integral (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hk : Amplitude k L) (v : InData s.b) :
    𝓕 (synthC s a k v) = integrated (componentHat s a k v) := by
  funext ξ
  let H := fun z x => phase x ξ * packet s a k v z x
  have hh : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hc : Continuous (fun p : Plane × Plane => phase p.2 ξ) := by unfold phase;fun_prop
    refine (packet_int h hk v).norm.mono'
      (hc.measurable.mul (packet_meas h hk v)).aestronglyMeasurable ?_
    filter_upwards with p
    simp only [Function.uncurry,H,norm_mul,phase_norm,one_mul,le_refl]
  have he : integrated (componentHat s a k v) ξ = ∫ z, ∫ x, H z x := by
    apply integral_congr_ae
    filter_upwards with z
    rw [componentHat,Real.fourier_eq']
    rfl
  rw [he,integral_integral_swap hh,← Real.fourier_congr_ae (packet_sum h hk v),
    Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  unfold H
  rw [integral_const_mul]
  rfl

theorem component_shift (s : Survey) (a : Medium) (k : Coefficient) (v : InData s.b)
    (z ξ : Plane) :
    componentHat s a k v z ξ = 𝓕 (complexBack s a (modes k z) v) (ξ-z) := by
  rw [componentHat,Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  have he : phase x ξ*osc z x = phase x (ξ-z) := by
    unfold osc phase
    rw [← Complex.exp_add,inner_sub_right,inner_neg_right]
    congr 1
    push_cast
    ring
  change phase x ξ*(osc z x*complexBack s a (modes k z) v x) =
    phase x (ξ-z)*complexBack s a (modes k z) v x
  rw [← mul_assoc,he]

theorem translated (h : MassE F positiveE A) (z : Plane) :
    MassE (fun ξ => F (ξ-z)) positiveE (κ*Real.sqrt (reach z)*A) := by
  have hg := (positive_iff h.meas).mpr h
  have hr := reach_pos z
  have hk := κ_pos
  have ht : Square (fun ξ => rootMass positiveE F (ξ-z)) A :=
    ⟨fun ξ => hg.nonneg _,hg.meas.comp (measurable_id.sub measurable_const),
      hg.int.comp_sub_right z,hg.pos,
      (integral_sub_right_eq_self (fun ξ => rootMass positiveE F ξ^2) z).trans_le hg.bound⟩
  have hm : Measurable (fun ξ => F (ξ-z)) := h.meas.comp (measurable_id.sub measurable_const)
  apply (positive_iff hm).mp
  refine (ht.scale (show 0 ≤ κ*Real.sqrt (reach z) by positivity)).transfer
    (fun _ => by unfold rootMass;positivity)
    (weight_continuous.measurable.sqrt.mul hm.norm) ?_
  filter_upwards with ξ
  change root ξ * ‖F (ξ-z)‖ ≤ κ * Real.sqrt (reach z) * (root (ξ-z)*‖F (ξ-z)‖)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa only [sub_sub_cancel] using root_shift ξ (ξ-z))
    (norm_nonneg _)

def angularCost (s : Survey) (C D L : ℝ) :=
  integrateCost * (κ*(2*rayCost s C D)*(256*L))

theorem angular_nonneg (s : Survey) (C D : ℝ) (hl : 0 ≤ L) : 0 ≤ angularCost s C D L := by
  have ht := integrate_pos
  have hk := κ_pos
  unfold angularCost rayCost
  positivity

private theorem angular_scale (r L N : ℝ) (z : Plane) :
    κ * Real.sqrt (reach z) * (2*r*envelope3 L z*N) =
      κ*(2*r)*(256*L)*N*tail z := by
  linear_combination (κ * 2 * r * N) * envelope3_loss L z

private theorem component_mass (hs : s.Valid S) (ha : a ∈ S)
    (h : LocalGeometry s a g R c B C D) (hk : Amplitude k L) (v : InData s.b) (z : Plane) :
    MassE (componentHat s a k v z) positiveE (κ*(2*rayCost s C D)*(256*L)*‖v‖*tail z) := by
  have hb : Measurable (modes k z) := hk.mode_meas.of_uncurry_left (x:=z)
  have hu := (complex_mass (b:=modes k z) (A:=envelope3 L z) hs ha h hb (envelope3_nonneg hk.budget z) (hk.mode_bound z) v).2
  have he : componentHat s a k v z =
      (fun ξ => 𝓕 (complexBack s a (modes k z) v) (ξ-z)) :=
    funext (component_shift s a k v z)
  rw [he,← angular_scale (rayCost s C D) L ‖v‖ z]
  exact translated (F:=𝓕 (complexBack s a (modes k z) v)) hu z

theorem synth_mass (hs : s.Valid S) (ha : a ∈ S) (h : LocalGeometry s a g R c B C D)
    (hk : Amplitude k L) (v : InData s.b) :
    MassE (𝓕 (synthC s a k v)) positiveE (angularCost s C D L * ‖v‖) := by
  rw [component_integral h.polar hk v,angularCost,mul_assoc integrateCost]
  have hp := hk.budget
  have hκ := κ_pos
  have hr : 0 ≤ rayCost s C D := Real.sqrt_nonneg _
  have hc : 0 ≤ κ*(2*rayCost s C D)*(256*L)*‖v‖ := by positivity
  exact average_positive (F:=componentHat s a k v) (component_meas h.polar hk v) hc (component_mass hs ha h hk v)

end Helmholtz.Simple.Upper.HalfOrder
end

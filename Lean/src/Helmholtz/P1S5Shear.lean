import Helmholtz.FourierCone

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
A real-variable route to the sign of the exterior trace. Take a
one-dimensional Fourier transform in the intercept of the line.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines MeasureTheory Real Filter
open scoped FourierTransform
set_option maxHeartbeats 1300000

def line (v y x : ℝ) : Plane := !₂[x,-v*x+y]
def slant (v : ℝ) (p : ℝ × ℝ) := line v p.1 p.2
def osc (ν x : ℝ) := Complex.exp (Complex.I*(ν:ℂ)*(x:ℂ))
def profile (G : Plane → ℂ) (v ν y : ℝ) := ∫ x : ℝ, osc ν x*G (line v y x)

theorem preserve_slant (v : ℝ) : MeasurePreserving (slant v) pairMeasure volume := by
  have H : MeasurePreserving (fun p : ℝ × ℝ => (p.1,-v*p.1+p.2)) pairMeasure pairMeasure :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=fun x y : ℝ => -v*x+y) (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun x => map_add_left_eq_self volume (-v*x))
  have S : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) pairMeasure pairMeasure :=
    Measure.measurePreserving_swap
  have A := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [Measure.volume_eq_prod] at A
  exact A.comp (H.comp S)

theorem norm_osc (ν x : ℝ) : ‖osc ν x‖ = 1 := by
  simp [osc,Complex.norm_exp]

theorem profile_integrable {G : Plane → ℂ} (hi : Integrable G volume) (v ν : ℝ) :
    Integrable (profile G v ν) volume := by
  have ht := (preserve_slant v).integrable_comp_of_integrable hi
  have h : Integrable (fun p : ℝ × ℝ => osc ν p.2 * G (slant v p)) pairMeasure := by
    have hc : Continuous (fun p : ℝ × ℝ => osc ν p.2) := by unfold osc; fun_prop
    exact ht.norm.mono' (hc.aestronglyMeasurable.mul ht.aestronglyMeasurable)
      (Eventually.of_forall fun p => by simp [norm_mul,norm_osc])
  exact h.integral_prod_left

theorem slant_phase (v ν η y x : ℝ) :
    wave (inner ℝ (line v y x) (!₂[v*η-ν,η]:Plane)) =
      wave (y*η)*osc ν x := by
  have he : inner ℝ (line v y x) (!₂[v*η-ν,η]:Plane) = y*η-ν*x := by
    rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
    change x*(v*η-ν)+(-v*x+y)*η = _
    ring
  rw [he]
  unfold wave osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem slant_formula {G : Plane → ℂ} (hi : Integrable G volume) (v ν η : ℝ) :
    hat G (!₂[v*η-ν,η]:Plane) = ((2*π:ℝ):ℂ)⁻¹ *
      ∫ y : ℝ, wave (y*η)*profile G v ν y := by
  let ξ : Plane := !₂[v*η-ν,η]
  have hf := modulated_integrable hi ξ
  have h := preserve_slant v
  have he : (∫ z : Plane, modulated G ξ z) =
      ∫ p : ℝ × ℝ, modulated G ξ (slant v p) ∂pairMeasure := by
    calc
      _ = ∫ z : Plane, modulated G ξ z ∂Measure.map (slant v) pairMeasure := by rw [h.map_eq]
      _ = _ := integral_map h.measurable.aemeasurable
        (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  change ((2*π:ℝ):ℂ)⁻¹ * (∫ z : Plane, modulated G ξ z) = _
  rw [he]
  have ht : Integrable (fun p : ℝ × ℝ => modulated G ξ (slant v p)) pairMeasure :=
    h.integrable_comp_of_integrable hf
  rw [integral_prod _ ht]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  unfold profile
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [modulated,slant,ξ,slant_phase,mul_assoc]

#print axioms preserve_slant
#print axioms norm_osc
#print axioms profile_integrable
#print axioms slant_phase
#print axioms slant_formula
end Helmholtz.P1S5Slice
end

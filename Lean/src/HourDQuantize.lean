import HourDTerminal
import Helmholtz.P1S4Quantize
import ScContraction
import ScFilterFormula

/-!
Turn the left quantization of the exterior cutoff into an L¹
superposition of the outgoing frequencies. The change of variables
η = 2πhξ gives an inverse square Jacobian and one power is recovered
from Plancherel on the actual L² Fourier transform.
-/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (coneSymbol carrier conePacket)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Mode (mode mode_eq)
open Helmholtz.P1S4Quantize (Quantized)

def coneLift (ψ : Symbol) (z : Plane × Plane) : ℂ := ψ z.1 z.2

def packetCut (u : Plane × Plane → ℂ) (h C : ℝ) (B : Op) : Prop :=
  ∀ f : Signal, ∃ α : Plane → ℂ, Integrable α ∧ Measurable α ∧
    (∫ η, ‖α η‖) ≤ C*h⁻¹*‖f‖ ∧ ∀ᵐ y : Plane, B f y = superpose u h α y

def packetData (β : Plane → ℝ) (d : ℝ) (f : Signal) (η : Plane) :=
  (((d^2)⁻¹:ℝ):ℂ) * ((β η:ℂ) * 𝓕 f (d⁻¹ • η))

variable {d h r R C : ℝ} {β : Plane → ℝ} {B : Op} {ψ : Symbol}

set_option maxHeartbeats 800000 in
theorem momentum_size (hd : 0 < d) (f : Signal) :
    boundedRow (fun η => 𝓕 f (d⁻¹ • η)) ∧
      (∫ η : Plane, ‖𝓕 f (d⁻¹ • η)‖^2) = (d*‖f‖)^2 := by
  have hi := (Lp.memLp (𝓕 f)).norm.integrable_sq
  refine ⟨⟨((Lp.stronglyMeasurable (𝓕 f)).measurable.comp
    ((measurable_const (a := d⁻¹)).smul (measurable_id (α := Plane)))).aestronglyMeasurable,
    hi.comp_smul (inv_ne_zero hd.ne')⟩,?_⟩
  have hg := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    (fun η => ‖𝓕 f η‖^2) hd.le
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
    smul_eq_mul,← signal_energy,Lp.norm_fourier_eq,← mul_pow] at hg
  exact hg

theorem packet_size (hd : 0 < d) (hβ : plateau β R (R+1)) (f : Signal) :
    Integrable (packetData β d f) ∧ Measurable (packetData β d f) ∧
      (∫ η, ‖packetData β d f η‖) ≤ Real.sqrt (∫ x, ‖β x‖^2)*d⁻¹*‖f‖ := by
  have hc := hβ.1.continuous
  have hr : boundedRow β := ⟨hc.aestronglyMeasurable,
    (hc.memLp_of_hasCompactSupport (p := 2) (μ := volume)
      (plateau_compact hβ)).norm.integrable_sq⟩
  obtain ⟨hs,he⟩ := momentum_size hd f
  obtain ⟨hi,hb⟩ := row_cauchy hr hs (Real.sqrt_nonneg _) (show 0 ≤ d*‖f‖ by positivity)
    (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).ge he.le
  have hm : Measurable (packetData β d f) := measurable_const.mul
    ((Complex.continuous_ofReal.comp hc).measurable.mul
      ((Lp.stronglyMeasurable (𝓕 f)).measurable.comp ((measurable_const (a := d⁻¹)).smul (measurable_id (α := Plane)))))
  have hn (η : Plane) : ‖packetData β d f η‖ =
      (d^2)⁻¹ * (‖β η‖ * ‖𝓕 f (d⁻¹ • η)‖) := by
    rw [packetData,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (d^2)⁻¹)]
  refine ⟨(hi.const_mul ((d^2)⁻¹)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun η => (hn η).le),hm,?_⟩
  simp_rw [hn]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d^2)⁻¹)).trans_eq
    (by field_simp <;> ring)

theorem packet_identity (hu : coneSymbol r R 1 (coneLift ψ))
    (hβ : plateau β R (R+1)) (hh : 0 < h) (x : Plane) (f : Signal) :
    (∫ ξ, mode x ξ * Helmholtz.P1S4Quantize.scaled ψ h x ξ * 𝓕 f ξ) =
      superpose (coneLift ψ) h (packetData β (2*π*h) f) x := by
  let d := 2*π*h
  have hd : 0 < d := by unfold d; positivity
  let G (ξ : Plane) := mode x ξ * Helmholtz.P1S4Quantize.scaled ψ h x ξ * 𝓕 f ξ
  have hv : (∫ η, G (d⁻¹ • η)) = ((d^2:ℝ):ℂ) * ∫ ξ, G ξ := by
    have hj := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) G hd.le
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,Complex.real_smul] at hj
    exact hj
  have hm (η : Plane) : mode x (d⁻¹ • η) = carrier h η x := by
    rw [mode_eq,carrier,real_inner_smul_right]
    congr 1
    unfold d
    push_cast
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hs := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp
  have he (η : Plane) : conePacket (coneLift ψ) h η x * packetData β d f η =
      (((d^2)⁻¹:ℝ):ℂ) * G (d⁻¹ • η) := by
    unfold G Helmholtz.P1S4Quantize.scaled
    rw [hm,show 2*π*h = d from rfl,smul_inv_smul₀ hd.ne']
    by_cases hz : coneLift ψ (x,η) = 0
    · change (ψ x η : ℂ) = 0 at hz
      simp [conePacket,coneLift,hz]
    have hη := hβ.2.2.2.1 η (hu.2 (x,η) (subset_closure hz)).1
    simp only [conePacket,coneLift,packetData,hη,Complex.ofReal_one]
    ring
  change (∫ ξ, G ξ) = ∫ η, conePacket (coneLift ψ) h η x * packetData β d f η
  simp_rw [he]
  rw [integral_const_mul,hv,Complex.ofReal_inv,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hd.ne'))]

theorem quantized_packets (hu : coneSymbol r R 1 (coneLift ψ)) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ B : Op,
      Quantized ψ h (fun _ => 1) B → packetCut (coneLift ψ) h C B := by
  obtain ⟨β,hβ⟩ := plateau_exists hR (show R < R+1 by linarith)
  refine ⟨Real.sqrt (∫ x, ‖β x‖^2)*(2*π)⁻¹,by positivity,?_⟩
  intro h hh B hB f
  obtain ⟨g,hg,hf⟩ := hB f
  have he : g = f := Lp.ext (by filter_upwards [hg] with y hy; simpa only [one_mul] using hy)
  subst g
  obtain ⟨hi,hm,hn⟩ := packet_size (show 0 < 2*π*h by positivity) hβ f
  refine ⟨_,hi,hm,hn.trans_eq (by rw [mul_inv];ring),?_⟩
  filter_upwards [hf] with x hx
  exact hx.trans (packet_identity hu hβ hh x f)

#print axioms momentum_size
#print axioms packet_size
#print axioms packet_identity
#print axioms quantized_packets
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

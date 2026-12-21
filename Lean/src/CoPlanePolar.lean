import CoRadialBudget

/-! Paper 1893–1904. Apply the Haar polar identity in dimension two.
All integrability obligations are proved before any use of ordinary integral
monotonicity. Nothing is assumed about measurability on the disk diagonal. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Schur
open Helmholtz.Concentration

def polarFactor : ℝ := 2 * (volume : Measure Plane).real (ball (0:Plane) 1)

theorem polar_nonneg : 0 ≤ polarFactor :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem plane_polar_bound {g b : ℝ → ℝ}
    (hm : Measurable g) (hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r)
    (hb : Integrable b) (hn : ∀ r, 0 ≤ b r)
    (he : ∀ r : ℝ, 0 < r → r * g r ≤ b r) :
    Integrable (fun z : Plane ↦ g ‖z‖) ∧
    (∫ z : Plane, g ‖z‖) ≤ polarFactor * ∫ r, b r := by
  have hf : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hle : (fun r : ℝ ↦ r * g r) ≤ᵐ[volume.restrict (Ioi 0)] b := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact he r hr
  have hi : IntegrableOn (fun r : ℝ ↦ r * g r) (Ioi 0) := by
    apply (hb.restrict (s:=Ioi 0)).mono' (measurable_id.mul hm).aestronglyMeasurable
    filter_upwards [hle,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r h hr
    have h0 : 0 < r := hr
    rwa [Pi.mul_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0.le (hp r h0.le))]
  have hmono := (integral_mono_ae hi hb.restrict hle).trans
    (setIntegral_le_integral hb (Eventually.of_forall hn))
  constructor
  · rw [integrable_fun_norm_addHaar (volume : Measure Plane) (f:=g)]
    simpa only [hf,show (2:ℕ)-1=1 by decide,pow_one,smul_eq_mul] using hi
  rw [integral_fun_norm_addHaar (volume : Measure Plane) g,hf]
  simp only [show (2:ℕ)-1=1 by decide,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  simpa only [polarFactor,mul_assoc] using mul_le_mul_of_nonneg_left hmono polar_nonneg

theorem disk_translate {R : ℝ} {g : ℝ → ℝ} {x : Plane}
    (hx : x ∈ ball (0:Plane) R)
    (hi : Integrable (fun z : Plane ↦ g ‖z‖)) (hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r) :
    IntegrableOn (fun z ↦ g ‖x-z‖) (ball (0:Plane) R) ∧
    (∫ z in ball (0:Plane) R, g ‖x-z‖) ≤ ∫ z : Plane, g ‖z‖ := by
  have h := hi.comp_sub_right x
  have hn : 0 ≤ᵐ[(volume : Measure Plane)] (fun z ↦ g ‖z-x‖) :=
    Eventually.of_forall fun z ↦ hp _ (norm_nonneg _)
  have he : (fun z ↦ g ‖x-z‖) = fun z ↦ g ‖z-x‖ :=
    funext fun z ↦ congrArg g (norm_sub_rev _ _)
  rw [he]
  refine ⟨h.restrict,(setIntegral_le_integral h hn).trans_eq ?_⟩
  exact integral_sub_right_eq_self (μ:=volume) (fun z : Plane ↦ g ‖z‖) x

theorem radial_to_disk {R : ℝ} {f b : ℝ → ℝ} {x : Plane}
    (hx : x ∈ ball (0:Plane) R) (hm : Measurable f)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 ≤ f r)
    (hb : Integrable b) (hn : ∀ r, 0 ≤ b r)
    (he : ∀ r ∈ Ioo 0 (2*R), r * f r ≤ b r) :
    IntegrableOn (fun z ↦ f ‖x-z‖) (ball (0:Plane) R) ∧
    (∫ z in ball (0:Plane) R, f ‖x-z‖) ≤ polarFactor * ∫ r, b r := by
  let g := (Iio (2*R)).indicator f
  have hg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ g r := by
    by_cases h : r < 2*R
    · simpa [g,h] using hp r hr
    simp [g,h]
  have hg' (r : ℝ) (hr : 0 < r) : r * g r ≤ b r := by
    by_cases h : r < 2*R
    · simpa [g,h] using he r ⟨hr,h⟩
    simpa [g,h] using hn r
  obtain ⟨hi,hb'⟩ := plane_polar_bound (hm.indicator measurableSet_Iio) hg hb hn hg'
  obtain ⟨i,j⟩ := disk_translate hx hi hg
  have heq : EqOn (fun z ↦ f ‖x-z‖) (fun z ↦ g ‖x-z‖) (ball (0:Plane) R) := by
    intro z hz
    have h₁ : ‖x‖ < R := by simpa using hx
    have h₂ : ‖z‖ < R := by simpa using hz
    have h₃ : ‖x-z‖ < 2*R := (norm_sub_le x z).trans_lt (by linarith)
    exact (indicator_of_mem (mem_Iio.mpr h₃) f).symm
  rw [setIntegral_congr_fun measurableSet_ball heq]
  exact ⟨(integrableOn_congr_fun heq measurableSet_ball).mpr i,j.trans hb'⟩

#print axioms polar_nonneg
#print axioms plane_polar_bound
#print axioms disk_translate
#print axioms radial_to_disk
end Helmholtz.Paper.Schur
end

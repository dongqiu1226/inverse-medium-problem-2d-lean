import FinishAGarding
import Helmholtz.P1S4DTruncate

/-! main.tex 809–830, class C.
§4.2. Transfer the ordinary left quantization at ε to the physical
one at h.  The spatial Jacobian and the Fourier Jacobian are both
two dimensional.  This proof does not assume covariance of a
quantizer extended to arbitrary symbols. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Test
open Helmholtz.P1S4Mode
open scoped ContDiff Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean

variable {h : ℝ} {Q : Quantizer} {a : Symbol} {X : Op}

theorem step_pos (hh : 0 < h) : 0 < gap h := Real.rpow_pos_of_pos hh _

theorem step_range (r : InRange h) : InRange (gap h) :=
  ⟨step_pos r.1,Real.rpow_le_one r.1.le r.2 (by norm_num)⟩

theorem step_length (hh : 0 < h) : gap h * unit h = h := by
  rw [gap,unit,rho,← Real.rpow_add hh,sub_add_cancel,Real.rpow_one]

def back (h : ℝ) := ((unit h)⁻¹ • ContinuousLinearMap.fst ℝ Plane Plane).prod
  (ContinuousLinearMap.snd ℝ Plane Plane)

theorem back_scale (hh : 0 < h) (z : Pair) : back h (scalePhase h z) = z := by
  change ((unit h)⁻¹ • (unit h • z.1),z.2) = z
  rw [inv_smul_smul₀ (unit_pos hh).ne']

theorem scale_back (hh : 0 < h) (z : Pair) : scalePhase h (back h z) = z := by
  change (unit h • ((unit h)⁻¹ • z.1),z.2) = z
  rw [smul_inv_smul₀ (unit_pos hh).ne']

theorem compact_scale {E : Type*} [Zero E] {g : Pair → E}
    (hh : 0 < h) (hg : HasCompactSupport g) : HasCompactSupport (g ∘ scalePhase h) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hg.isCompact.image (back h).continuous)
  intro z hz
  exact ⟨_,subset_tsupport g (show g (scalePhase h z) ≠ 0 from hz),back_scale hh z⟩

theorem compact_back {E : Type*} [Zero E] {g : Pair → E}
    (hh : 0 < h) (hg : HasCompactSupport g) : HasCompactSupport (g ∘ back h) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hg.isCompact.image (scalePhase h).continuous)
  intro z hz
  exact ⟨_,subset_tsupport g (show g (back h z) ≠ 0 from hz),scale_back hh z⟩

def transport (hh : 0 < h) : Op ≃⋆ₐ[ℂ] Op :=
  (P1S4Local.unit 0 (unit_pos hh)).conjStarAlgEquiv

theorem transport_smul (hh : 0 < h) (c : ℝ) (Y : Op) :
    transport hh (c • Y) = c • transport hh Y := by
  rw [← algebraMap_smul ℂ c Y,← algebraMap_smul ℂ c (transport hh Y),map_smul]

theorem transport_adjoint (hh : 0 < h) (Y : Op) :
    transport hh (Y†) = (transport hh Y)† := by
  rw [← star_eq_adjoint,← star_eq_adjoint,map_star]

theorem transport_form (hh : 0 < h) (Y : Op) (f : State) :
    form (transport hh Y) (P1S4Local.unit 0 (unit_pos hh) f) = form Y f := by
  unfold form transport
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map]

/-- Only positive h are ever used. Outside that domain the extension
is immaterial, including its values on symbols of polynomial growth. -/
def pull (Q : Quantizer) : Quantizer := fun h a =>
  if hh : 0 < h then (transport hh).symm (Q (gap h) (a ∘ scalePhase h)) else 0

theorem transport_pull (Q : Quantizer) (hh : 0 < h) (a : Symbol) :
    transport hh (pull Q h a) = Q (gap h) (a ∘ scalePhase h) := by
  rw [pull,dif_pos hh]
  exact (transport hh).apply_symm_apply _

theorem spatial (hh : 0 < h) (p : SpatialActs a X) :
    SpatialActs (a ∘ scalePhase h) (transport hh X) := by
  refine ⟨fun z => p.1 (scalePhase h z),?_⟩
  intro g
  obtain ⟨f,rfl⟩ := (P1S4Local.unit 0 (unit_pos hh)).surjective g
  unfold transport
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [P1S4Local.unit_ae 0 (unit_pos hh) (X f),
    P1S4Local.unit_ae 0 (unit_pos hh) f,P1S4Local.affine_ae 0 (unit_pos hh) (p.2 f)]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,zero_add,Function.comp_apply,scalePhase_apply,mul_left_comm]

theorem mode_scale (hh : 0 < h) (x ξ : Plane) :
    mode (unit h • x) ((unit h)⁻¹ • ξ) = mode x ξ := by
  rw [mode_eq,mode_eq,real_inner_smul_left,real_inner_smul_right,
    mul_inv_cancel_left₀ (unit_pos hh).ne']

theorem momentum_scale (hh : 0 < h) (ξ : Plane) :
    (2*π*h) • ((unit h)⁻¹ • ξ) = (2*π*gap h) • ξ := by
  rw [smul_smul, mul_assoc,show h * (unit h)⁻¹ = gap h by
    rw [← div_eq_mul_inv,div_eq_iff (unit_pos hh).ne',step_length hh]]

theorem integral_scale (hh : 0 < h) (F : Plane → ℂ) :
    (∫ ξ, (((unit h)⁻¹ : ℝ) : ℂ) * F ((unit h)⁻¹ • ξ)) =
      (unit h : ℂ) * ∫ ξ, F ξ := by
  have he := P1S4Local.affine_integral 0 (inv_pos.mpr (unit_pos hh)) F
  simp only [zero_add] at he
  rw [integral_const_mul,he,← Complex.coe_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_mul]
  have hu := unit_pos hh
  rw [show (unit h)⁻¹ * (((unit h)⁻¹)^2)⁻¹ = unit h by field_simp]

set_option maxHeartbeats 900000 in
theorem fourier (hh : 0 < h) (p : FourierActs a h X) :
    FourierActs (a ∘ scalePhase h) (gap h) (transport hh X) := by
  intro g
  obtain ⟨f,rfl⟩ := (P1S4Local.unit 0 (unit_pos hh)).surjective g
  unfold transport
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [P1S4Local.unit_ae 0 (unit_pos hh) (X f),
    P1S4Local.affine_ae 0 (unit_pos hh) (p f)] with x hx hv
  rw [zero_add] at hx hv
  let F := fun ξ : Plane => mode (unit h • x) ξ * a (unit h • x,(2*π*h) • ξ) *
    (𝓕 f : State) ξ
  let G := fun ξ : Plane => mode x ξ * (a ∘ scalePhase h) (x,(2*π*gap h) • ξ) *
    (𝓕 (P1S4Local.unit 0 (unit_pos hh) f) : State) ξ
  change Integrable F ∧ X f (unit h • x) = ∫ ξ, F ξ at hv
  change Integrable G ∧ P1S4Local.unit 0 (unit_pos hh) (X f) x = ∫ ξ, G ξ
  have he : G =ᵐ[volume] fun ξ => (((unit h)⁻¹ : ℝ) : ℂ) * F ((unit h)⁻¹ • ξ) := by
    filter_upwards [P1S4Local.unit_fourier 0 (unit_pos hh) f] with ξ hξ
    simp only [G,F,Function.comp_apply,scalePhase_apply,hξ,mode_scale hh,momentum_scale hh,
      show mode 0 ((unit h)⁻¹ • ξ) = 1 by simp [mode_eq]]
    ring
  refine ⟨((hv.1.comp_smul (inv_pos.mpr (unit_pos hh)).ne').const_mul _).congr he.symm,?_⟩
  rw [hx,hv.2,integral_congr_ae he,integral_scale hh]

theorem left (p : Left Q) : Left (pull Q) where
  subtract h hh a b := by
    have inj : ∀ {X Y : Op}, transport hh X = transport hh Y → X = Y := fun {_ _} h => (transport hh).injective h
    apply inj
    rw [map_sub,transport_pull,transport_pull,transport_pull]
    exact p.subtract _ (step_pos hh) _ _
  fourier h hh a X ha hk hx := by
    have inj : ∀ {X Y : Op}, transport hh X = transport hh Y → X = Y := fun {_ _} h => (transport hh).injective h
    apply inj
    rw [transport_pull]
    exact p.fourier _ (step_pos hh) _ _ (ha.comp (scalePhase h).contDiff)
      (compact_scale hh hk) (fourier hh hx)
  spatial h hh a X ha hx := by
    have inj : ∀ {X Y : Op}, transport hh X = transport hh Y → X = Y := fun {_ _} h => (transport hh).injective h
    apply inj
    rw [transport_pull]
    exact p.spatial _ (step_pos hh) _ _ (ha.comp (scalePhase h).contDiff) (spatial hh hx)

theorem transport_action (p : Left Q) (hh : 0 < h)
    {R : ℝ} {g : Pair → ℝ} (hg : Limited R g) :
    transport hh (action h g) = action (gap h) (g ∘ scalePhase h) := by
  obtain ⟨S,hS⟩ := limit_of_compact (hg.smooth.comp (scalePhase h).contDiff)
    (compact_scale hh hg.pure.compact)
  rw [← (left p).test hh hg,transport_pull]
  exact p.test (step_pos hh) hS

theorem transport_complex (p : Left Q) (hh : 0 < h) {g : Symbol}
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    transport hh (leftComplex h g) = leftComplex (gap h) (g ∘ scalePhase h) := by
  obtain ⟨R,hR⟩ := compact_part Complex.reCLM hg hk
  obtain ⟨S,hS⟩ := compact_part Complex.imCLM hg hk
  unfold leftComplex
  rw [map_add,map_smul]
  exact congrArg₂ (· + ·) (transport_action p hh hR)
    (congrArg (Complex.I • ·) (transport_action p hh hS))

#print axioms step_pos
#print axioms step_range
#print axioms step_length
#print axioms back_scale
#print axioms scale_back
#print axioms compact_scale
#print axioms compact_back
#print axioms transport_smul
#print axioms transport_adjoint
#print axioms transport_form
#print axioms transport_pull
#print axioms spatial
#print axioms mode_scale
#print axioms momentum_scale
#print axioms integral_scale
#print axioms fourier
#print axioms left
#print axioms transport_action
#print axioms transport_complex
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean
end

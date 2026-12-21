import Helmholtz.P1S4Spatial
import Helmholtz.P1ShortJoin

/-! Lemma 4.4, C. The physical change of coordinates is
unitary on complex L² in dimension two, including translations. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Local

variable {L : ℝ}

theorem affine_ae (y : Plane) (hL : 0 < L) {P : Plane → Prop}
    (h : ∀ᵐ z ∂volume, P z) : ∀ᵐ z ∂volume, P (y+L • z) :=
  ((measurePreserving_add_left volume y).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume hL.ne')).ae h

theorem affine_int {E : Type*} [NormedAddCommGroup E] (y : Plane) (hL : 0 < L)
    {f : Plane → E} (hf : Integrable f) : Integrable (fun z => f (y+L • z)) :=
  ((measurePreserving_add_left volume y).integrable_comp_of_integrable hf).comp_smul hL.ne'

theorem affine_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Plane) (hL : 0 < L) (f : Plane → E) :
    (∫ z, f (y+L • z)) = (L^2)⁻¹ • ∫ z, f z := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => f (y+z)) L (hR:=hL.le),
    integral_add_left_eq_self]
  simp [Plane]

def pulled (y : Plane) (L : ℝ) (f : State) (z : Plane) : ℂ := (L:ℂ)*f (y+L • z)

theorem pulled_mem (y : Plane) (hL : 0 < L) (f : State) : MemLp (pulled y L f) 2 volume := by
  apply MemLp.const_mul
  have ha : AEStronglyMeasurable (fun z => f (y+L • z)) volume :=
    (Lp.stronglyMeasurable f).comp_measurable (by fun_prop) |>.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm ha).mpr (affine_int y hL (Lp.memLp f).norm.integrable_sq)

def dilation (y : Plane) (hL : 0 < L) : State →ₗ[ℂ] State :=
  let G : State → State := fun f => (pulled_mem y hL f).toLp (pulled y L f)
  have he (f : State) : ⇑(G f) =ᵐ[volume] pulled y L f := (pulled_mem y hL f).coeFn_toLp
  { toFun := G
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [he (f+g),he f,he g,Lp.coeFn_add (G f) (G g),
        affine_ae y hL (Lp.coeFn_add f g)] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁,h₄,Pi.add_apply,h₂,h₃,pulled,h₅,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [he (c • f),he f,Lp.coeFn_smul c (G f),affine_ae y hL (Lp.coeFn_smul c f)]
        with x h₁ h₂ h₃ h₄
      change G (c • f) x = (c • G f) x
      simp only [h₁,h₃,Pi.smul_apply,h₂,pulled,h₄,smul_eq_mul,mul_left_comm] }

theorem dilation_ae (y : Plane) (hL : 0 < L) (f : State) :
    ⇑(dilation y hL f) =ᵐ[volume] pulled y L f := (pulled_mem y hL f).coeFn_toLp

#print axioms affine_ae
#print axioms affine_int
#print axioms affine_integral
#print axioms pulled_mem
#print axioms dilation_ae
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. Norm identity and explicit inverse. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Local

variable {L : ℝ}

theorem dilation_norm (y : Plane) (hL : 0 < L) (f : State) :
    ‖dilation y hL f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Helmholtz.Nontrapping.signal_energy,Helmholtz.Nontrapping.signal_energy]
  calc
    _ = ∫ z, L^2 * ‖f (y+L • z)‖^2 := by
      apply integral_congr_ae
      filter_upwards [dilation_ae y hL f] with x hx
      rw [hx,pulled,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL.le,mul_pow]
    _ = _ := by
      rw [integral_const_mul,affine_integral y hL (fun z => ‖f z‖^2),smul_eq_mul]
      field_simp

theorem dilation_cancel (y : Plane) (hL : 0 < L) (f : State) :
    dilation y hL (dilation (-(L⁻¹ • y)) (inv_pos.mpr hL) f) = f := by
  apply Lp.ext
  filter_upwards [dilation_ae y hL (dilation (-(L⁻¹ • y)) (inv_pos.mpr hL) f),
    affine_ae y hL (dilation_ae (-(L⁻¹ • y)) (inv_pos.mpr hL) f)] with x hx hy
  rw [hx,pulled,hy,pulled,smul_add,inv_smul_smul₀ hL.ne',neg_add_cancel_left,
    Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'),one_mul]

def unit (y : Plane) (hL : 0 < L) : State ≃ₗᵢ[ℂ] State :=
  LinearIsometryEquiv.ofSurjective (⟨dilation y hL,dilation_norm y hL⟩ : State →ₗᵢ[ℂ] State)
    (fun f => ⟨_,dilation_cancel y hL f⟩)

theorem unit_ae (y : Plane) (hL : 0 < L) (f : State) :
    ∀ᵐ z ∂volume, unit y hL f z = (L:ℂ)*f (y+L • z) := dilation_ae y hL f

#print axioms dilation_norm
#print axioms dilation_cancel
#print axioms unit_ae
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. Exact Fourier-side dilation on integrable
functions with arbitrary physical origin. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
namespace Helmholtz.P1S4Local

variable {L : ℝ}

theorem affine_mode (x y ξ : Plane) (hL : 0 < L) :
    mode y (L⁻¹ • ξ) * mode (-(y+L • x)) (L⁻¹ • ξ) = mode (-x) ξ := by
  have ha : y + -(y+L • x) = -(L • x) := by abel
  rw [mode,mode,mode,← Circle.coe_mul,← AddChar.map_add_eq_mul,← inner_add_left,
    ha,inner_neg_left,inner_neg_left,real_inner_smul_right,
    real_inner_smul_left,inv_mul_cancel_left₀ hL.ne']

theorem integral_mode (f : Plane → ℂ) (ξ : Plane) :
    𝓕 f ξ = ∫ z, mode (-z) ξ * f z := by
  simp only [Real.fourier_eq,Circle.smul_def,smul_eq_mul,mode,inner_neg_left]

theorem dilation_fourier (y : Plane) (hL : 0 < L) (f : Plane → ℂ) (ξ : Plane) :
    𝓕 (fun z => (L:ℂ)*f (y+L • z)) ξ =
      mode y (L⁻¹ • ξ)*((L⁻¹:ℝ):ℂ)*𝓕 f (L⁻¹ • ξ) := by
  have he := affine_integral y hL (fun z => mode (-z) (L⁻¹ • ξ) * f z)
  rw [Complex.real_smul] at he
  rw [integral_mode,integral_mode]
  rw [show mode y (L⁻¹ • ξ)*((L⁻¹:ℝ):ℂ) =
    (mode y (L⁻¹ • ξ) * (L:ℂ)) * (((L^2)⁻¹:ℝ):ℂ) by
      push_cast; field_simp, mul_assoc,← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← affine_mode x y ξ hL]
  ring

theorem unit_fourier_int (y : Plane) (hL : 0 < L) (f : State) (hf : Integrable (⇑f)) :
    ∀ᵐ ξ ∂volume, (𝓕 (unit y hL f) : State) ξ =
      mode y (L⁻¹ • ξ) * unit 0 (inv_pos.mpr hL) (𝓕 f) ξ := by
  have h₁ : Integrable (⇑(unit y hL f)) :=
    ((affine_int y hL hf).const_mul (L:ℂ)).congr (by filter_upwards [unit_ae y hL f] with x hx using hx.symm)
  have h₂ (ξ : Plane) : 𝓕 (⇑(unit y hL f)) ξ = 𝓕 (pulled y L f) ξ := by
    rw [Real.fourier_eq,Real.fourier_eq]
    exact integral_congr_ae ((unit_ae y hL f).mono fun x hx => by simp only [hx,pulled])
  filter_upwards [P1RayFourier.integral_rep _ h₁,
    unit_ae 0 (inv_pos.mpr hL) (𝓕 f),
    (Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hL).ne').ae
      (P1RayFourier.integral_rep _ hf)] with ξ h₃ h₄ h₅
  have he : 𝓕 (pulled y L f) ξ = _ := dilation_fourier y hL (⇑f) ξ
  rw [h₃,h₂,he,h₄,zero_add,h₅,mul_assoc]

#print axioms affine_mode
#print axioms integral_mode
#print axioms dilation_fourier
#print axioms unit_fourier_int
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. Extend the dilation formula to all of
the project's L² space by density and unit norm modulation. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode Helmholtz.P1ShortJoin
namespace Helmholtz.P1S4Local

variable {L : ℝ}

def phase (y : Plane) (L : ℝ) (f : State) (ξ : Plane) := mode y (L⁻¹ • ξ) * f ξ

theorem phase_mem (y : Plane) (L : ℝ) (f : State) : MemLp (phase y L f) 2 volume := by
  refine (Lp.memLp f).mono ?_ (Eventually.of_forall fun ξ => ?_)
  · have h : Continuous (fun ξ => mode y (L⁻¹ • ξ)) :=
      by simp only [mode_eq]; fun_prop
    exact h.aestronglyMeasurable.mul (Lp.memLp f).1
  simp [phase,mode_norm]

def modulation (y : Plane) (L : ℝ) (f : State) : State :=
  (phase_mem y L f).toLp (phase y L f)

theorem modulation_ae (y : Plane) (L : ℝ) (f : State) :
    ⇑(modulation y L f) =ᵐ[volume] phase y L f := (phase_mem y L f).coeFn_toLp

theorem continuous_modulation (y : Plane) (L : ℝ) : Continuous (modulation y L) := by
  refine (show Isometry (modulation y L) from ?_).continuous
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Helmholtz.Nontrapping.signal_energy,Helmholtz.Nontrapping.signal_energy]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (modulation y L f) (modulation y L g),Lp.coeFn_sub f g,
    modulation_ae y L f,modulation_ae y L g] with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,phase,phase,← mul_sub,norm_mul,mode_norm,one_mul]

theorem unit_fourier (y : Plane) (hL : 0 < L) (f : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (unit y hL f) : State) ξ =
      mode y (L⁻¹ • ξ)*((L⁻¹:ℝ):ℂ)*(𝓕 f : State) (L⁻¹ • ξ) := by
  let F := Lp.fourierTransformₗᵢ Plane ℂ
  let G := unit 0 (inv_pos.mpr hL)
  have heq : F ∘ unit y hL = modulation y L ∘ G ∘ F := by
    funext u
    refine closure_minimal ?_ (isClosed_eq (F.continuous.comp (unit y hL).continuous)
      ((continuous_modulation y L).comp (G.continuous.comp F.continuous))) (compact_dense u)
    rintro g ⟨R,hR⟩
    have hg : Integrable (⇑g) := by
      apply (integrableOn_Lp_of_measure_ne_top g (by norm_num : (1:ENNReal) ≤ 2)
        ((isCompact_closedBall (0:Plane) R).measure_lt_top.ne)).integrable_of_ae_notMem_eq_zero
      filter_upwards [hR] with x hx hx'
      rw [mem_closedBall,dist_zero_right] at hx'
      exact hx (le_of_not_ge hx')
    apply Lp.ext
    filter_upwards [unit_fourier_int y hL g hg,modulation_ae y L (G (F g))] with ξ h₁ h₂
    exact h₁.trans h₂.symm
  have he := congrFun heq f
  change (𝓕 (unit y hL f) : State) = modulation y L (G (𝓕 f)) at he
  rw [he]
  filter_upwards [modulation_ae y L (G (𝓕 f)),unit_ae 0 (inv_pos.mpr hL) (𝓕 f)] with ξ h₁ h₂
  rw [h₁,phase]
  unfold G
  rw [h₂,zero_add,mul_assoc]

#print axioms phase_mem
#print axioms modulation_ae
#print axioms continuous_modulation
#print axioms unit_fourier
end Helmholtz.P1S4Local
end

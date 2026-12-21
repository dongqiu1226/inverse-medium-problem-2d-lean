import Helmholtz.P1S4DAll
import Helmholtz.P1S4WaveCFC
import Helmholtz.P1S4ScaledCoeff
import Helmholtz.P1S4CorePoint

/-! Lemma 4.4, C. The unbounded operator graph transforms before
any spectral calculus. Thus the normalized resolvent is fixed by
the original L² graph, independently of the choice of elliptic bounds. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
namespace Helmholtz.P1S4Local

variable {L e : ℝ} {a : Plane → ℝ} {f g : State}

theorem unit_product (y : Plane) (hL : 0 < L)
    (hw : ∀ᵐ z ∂volume, f z = (a z:ℂ) * g z) :
    ∀ᵐ z ∂volume, unit y hL f z = (a (y+L • z):ℂ) * unit y hL g z := by
  filter_upwards [unit_ae y hL f,unit_ae y hL g,affine_ae y hL hw] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_left_comm]

theorem unit_freq (y : Plane) (hL : 0 < L)
    (hw : ∀ᵐ z ∂volume, (𝓕 f : State) z = (a z:ℂ) * (𝓕 g : State) z) :
    ∀ᵐ z ∂volume, (𝓕 (unit y hL f) : State) z =
      (a (L⁻¹ • z):ℂ) * (𝓕 (unit y hL g) : State) z := by
  filter_upwards [unit_fourier y hL f,unit_fourier y hL g,
    (Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hL).ne').ae hw] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_left_comm]

theorem energy_scale (hL : 0 < L) (e : ℝ) (ξ : Plane) :
    energy (e*L) (L⁻¹ • ξ) = energy e ξ := by
  rw [energy,energy,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le]
  field_simp

theorem unit_laplace (y : Plane) (hL : 0 < L)
    (he : Laplacian (e*L) f g) : Laplacian e (unit y hL f) (unit y hL g) := by
  filter_upwards [unit_freq (a:=energy (e*L)) (f:=g) (g:=f) y hL
    (he.mono fun _ h => h.symm)] with z hz
  rw [hz,energy_scale hL]

theorem unit_graph (y : Plane) (hL : 0 < L)
    (he : Graph a (e*L) f g) : Graph (zoom a y L) e (unit y hL f) (unit y hL g) := by
  obtain ⟨w,z,hw,hz,hl⟩ := he
  exact ⟨_,_,unit_product (a:=fun z => Real.sqrt (a z)) y hL hw,
    unit_product (a:=fun z => Real.sqrt (a z)) y hL hz,unit_laplace y hL hl⟩

theorem unit_resolvent (y : Plane) (hL : 0 < L)
    (h₁ : IsResolvent a (e*L) (P1S4Resolvent.resolvent a (e*L)))
    (h₂ : IsResolvent (zoom a y L) e (P1S4Resolvent.resolvent (zoom a y L) e)) :
    (unit y hL).conjStarAlgEquiv (P1S4Resolvent.resolvent a (e*L)) = P1S4Resolvent.resolvent (zoom a y L) e := by
  ext u : 1
  have he := unit_graph y hL ((h₁ ((unit y hL).symm u) _).mpr rfl)
  rw [map_sub,LinearIsometryEquiv.apply_symm_apply] at he
  exact ((h₂ u _).mp he).symm

#print axioms unit_product
#print axioms unit_freq
#print axioms energy_scale
#print axioms unit_laplace
#print axioms unit_graph
#print axioms unit_resolvent
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. The functional calculus transforms by
the same unitary. This also fixes the sign in the time reversal. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus Helmholtz.P1S4Profile Helmholtz.P1S4Actual
open scoped InnerProduct Real ComplexConjugate
namespace Helmholtz.P1S4Local

variable {L e : ℝ} {a : Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol}

theorem scale_time (χ : ℝ → ℝ) (hL : 0 < L) (he : 0 < e) (t : ℝ) :
    time χ (e*L) (L*t) = time χ e t := by
  funext z
  rw [time,time,show -(L*t)*P1S4Calculus.energy z/(e*L) =
      -t*P1S4Calculus.energy z/e by field_simp]

theorem wave_adjoint (J : Op) (χ : ℝ → ℝ) (h t : ℝ) :
    (propagator J χ h (-t))† = propagator J χ h t := by
  rw [← star_eq_adjoint,propagator,propagator,← cfc_star]
  refine cfc_congr fun z _ => ?_
  change conj (time χ h (-t) z) = _
  rw [time,time,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,mul_neg _ Complex.I,← neg_mul _ Complex.I,
    ← Complex.ofReal_neg]
  simp [neg_div]

set_option maxHeartbeats 800000 in
theorem unit_wave (y : Plane) (hL : 0 < L) (he : 0 < e) (H : Profile χ)
    (h₁ : IsResolvent a (e*L) (P1S4Resolvent.resolvent a (e*L)))
    (h₂ : IsResolvent (zoom a y L) e (P1S4Resolvent.resolvent (zoom a y L) e))
    (h₃ : IsSelfAdjoint (P1S4Resolvent.resolvent a (e*L)))
    (h₄ : IsSelfAdjoint (P1S4Resolvent.resolvent (zoom a y L) e)) (t : ℝ) :
    (unit y hL).conjStarAlgEquiv (propagator (P1S4Resolvent.resolvent a (e*L)) χ (e*L) (L*t)) =
      propagator (P1S4Resolvent.resolvent (zoom a y L) e) χ e t := by
  rw [propagator,propagator,scale_time χ hL he]
  have hj := unit_resolvent y hL h₁ h₂
  have hc := continuous_time H.smooth.continuous H.compact H.positive e t
  let F := (unit y hL).conjStarAlgEquiv
  have hc' : Continuous F := (StarAlgEquiv.isometry F).continuous
  have hs : IsStarNormal (F (P1S4Resolvent.resolvent a (e*L))) := by
    unfold F
    rw [hj]
    exact h₄.isStarNormal
  rw [StarAlgHomClass.map_cfc (S:=ℂ) F (time χ e t)
    (P1S4Resolvent.resolvent a (e*L)) hc.continuousOn hc' h₃.isStarNormal hs]
  unfold F
  rw [hj]

theorem unit_project (y x : Plane) (hL : 0 < L) (he : 0 < e) (hb : Pure b) :
    (unit y hL).conjStarAlgEquiv (projection b (e*L) x) = projection b e x := by
  ext f : 1
  obtain ⟨u,rfl⟩ := (unit y hL).surjective f
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  apply (Lp.fourierTransformₗᵢ Plane ℂ).injective
  apply Lp.ext
  have h₁ := unit_freq (a:=screen b (e*L) x) (f:=projection b (e*L) x u) (g:=u) y hL (projection_action hb (mul_pos he hL) x u)
  have h₂ := projection_action hb he x (unit y hL u)
  change ∀ᵐ ξ ∂volume, (𝓕 (unit y hL (projection b (e*L) x u)) : State) ξ =
    (𝓕 (projection b e x (unit y hL u)) : State) ξ
  filter_upwards [h₁,h₂] with ξ h₃ h₄
  rw [h₃,h₄,screen,screen,smul_smul,
    show 2*π*(e*L)*L⁻¹ = 2*π*e by field_simp]

#print axioms scale_time
#print axioms wave_adjoint
#print axioms unit_wave
#print axioms unit_project
end Helmholtz.P1S4Local
end

/-! Lemma 4.4, C. Exact covariance of the smooth cutoffs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
namespace Helmholtz.P1S4Local

variable {L κ : ℝ}

theorem cutoff_scale (y u z : Plane) (hL : 0 < L) (hk : 0 < κ) :
    cutoff (y+L • u) (κ*L) (y+L • z) = cutoff u κ z := by
  rw [cutoff,cutoff,dif_pos (mul_pos hk hL),dif_pos hk]
  simp only [ContDiffBump.toFun,Function.comp_apply,bump,add_sub_add_left_eq_sub,
    ← smul_sub]
  rw [show 2*(κ*L)/(κ*L) = 2*κ/κ by field_simp,
    smul_smul,show (κ*L)⁻¹ * L = κ⁻¹ by field_simp]

theorem unit_cutoff (y u : Plane) (hL : 0 < L) (hk : 0 < κ) :
    (unit y hL).conjStarAlgEquiv (truncate (y+L • u) (κ*L)) = truncate u κ := by
  ext f : 1
  obtain ⟨g,rfl⟩ := (unit y hL).surjective f
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  have h₁ := unit_product y hL (cutoff_mult (mul_pos hk hL) (y+L • u) g)
  filter_upwards [h₁,cutoff_mult hk u (unit y hL g)] with z h₂ h₃
  rw [h₂,h₃,cutoff_scale y u z hL hk]

#print axioms cutoff_scale
#print axioms unit_cutoff
end Helmholtz.P1S4Local
end

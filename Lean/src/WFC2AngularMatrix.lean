import Helmholtz.P1S6PlaneTotal
import Helmholtz.P1AngularJets
import Helmholtz.P1S6Stationary

/-! TeX 2281–2295, 2489–2509, C. The two-angle kernel of the stationary
matrix uses exactly the plane waves used in ordered reduction. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff TestSpace
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} (basis : HilbertBasis ι ℂ (Waves arc))
    (k : ℝ) (T L G : Waves area →L[ℂ] Waves area)

theorem beam_adjoint : (incident area coordinates k)† = herglotz arc (beam k) := by
  exact rect_adjoint area arc ((planeRows k).comp coordinates)

def angularMatrix (c : ℂ) : Kernel Angle :=
  ContinuousMap.curry (⟨fun p => c * inner ℂ (beam k p.1) (T (beam k p.2)),
    continuous_const.mul (((beam k).continuous.comp continuous_fst).inner
      (T.continuous.comp ((beam k).continuous.comp continuous_snd)))⟩ : C(Angle × Angle,ℂ))

theorem sandwich_ae (c : ℂ) (g : Waves arc) :
    (c • (((incident area coordinates k)†) (T (incident area coordinates k g))) : Waves arc)
      =ᵐ[arc] fun x => ∫ y, angularMatrix k T c x y * g y ∂arc := by
  let H := incident area coordinates k
  have he (v : Waves area) : ((H†) v : Angle → ℂ) =ᵐ[arc]
      fun x => inner ℂ (beam k x) v := by
    rw [show H† = herglotz arc (beam k) from beam_adjoint k]
    exact herglotz_ae arc (beam k) v
  filter_upwards [Lp.coeFn_smul c ((H†) (T (H g))), he (T (H g))] with x hx hy
  change (c • ((H†) (T (H g))) : Waves arc) x = _
  rw [hx, Pi.smul_apply, hy, smul_eq_mul, ← adjoint_inner_left, ← adjoint_inner_left,
    L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he ((T†) (beam k x))] with y h
  rw [h, RCLike.inner_apply, inner_conj_symm, adjoint_inner_left]
  change c * (g y * inner ℂ (beam k x) (T (beam k y))) =
    c * inner ℂ (beam k x) (T (beam k y)) * g y
  ring

def sourceOp := L ∘L (1 + G ∘L L)

variable [Countable ι]
theorem stationary_kernel (c : ℂ) :
    includeHS basis (kernelMap arc basis
      (angularMatrix k (sourceOp L G) (c * ((k:ℂ)^2 * gamma)))) =
      c • (stationary area coordinates k L G - 1) := by
  apply identify
  intro g
  rw [stationary,add_sub_cancel_left,smul_smul,smul_apply]
  exact sandwich_ae k (sourceOp L G) (c * ((k:ℂ)^2 * gamma)) g

theorem physical_kernel (hk : 0 < k) :
    includeHS basis (kernelMap arc basis (angularMatrix k (sourceOp L G) (amplitude k))) =
      alpha k • (stationary area coordinates k L G - 1) := by
  rw [← alpha_amplitude hk,stationary_kernel]

#print axioms beam_adjoint
#print axioms angularMatrix
#print axioms sandwich_ae
#print axioms sourceOp
#print axioms stationary_kernel
#print axioms physical_kernel
end Cone
end Helmholtz.Instability.P1HS
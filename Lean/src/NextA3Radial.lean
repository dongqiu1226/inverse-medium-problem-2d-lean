import HourAGradient
import HourAEquation
import WaRamp
import ScLocalJoint

/-! A compact radial primitive in the plane. Differentiating the
normalized mean in radius yields the Laplacian of a smooth test. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic.Poisson
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.LocalResolvent (lap)
open Helmholtz.Direct.Comparison (dx dx_smooth lap_dx)
open Helmholtz.WaveWindow.Control (ramp ramp_deriv ramp_smooth traverse traverse_deriv traverse_zero along)

def density (s : ℝ) := 1 - Real.smoothTransition s
def primitive (s : ℝ) := (s-ramp s)-(1-ramp 1)

structure Profile (b : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  off : ∀ s, 1 ≤ s → b s = 0

theorem hd : Profile density :=
  ⟨contDiff_const.sub Real.smoothTransition.contDiff,fun _ hs => by
    rw [density,Real.smoothTransition.one_of_one_le hs,sub_self]⟩

theorem primitive_deriv (s : ℝ) : HasDerivAt primitive (density s) s :=
  ((hasDerivAt_id' s).sub (ramp_deriv s)).sub_const _

theorem hp : Profile primitive := by
  refine ⟨(contDiff_id.sub ramp_smooth).sub contDiff_const,?_⟩
  intro s hs
  have h := (convex_Icc (1:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (f := primitive) (C := 0) (fun t _ => (primitive_deriv t).differentiableAt)
    (fun t ht => by rw [(primitive_deriv t).deriv,hd.off t ht.1,norm_zero])
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  simpa [primitive] using h

def q (x : Plane) (t : ℝ) (z : Plane) := ‖z-x‖^2/t^2
def W (b : ℝ → ℝ) (x : Plane) (t : ℝ) (z : Plane) : ℂ := b (q x t z)
def K (x : Plane) (t : ℝ) (z : Plane) : ℂ := (density (q x t z)/t^2 : ℝ)
def rate (x : Plane) (t : ℝ) (z : Plane) : ℂ :=
  (-2*(density (q x t z)+q x t z*deriv density (q x t z))/t^3 : ℝ)

variable {b : ℝ → ℝ} {t : ℝ} {x z : Plane}

theorem q_large (ht : 0 < t) (hz : z ∉ closedBall x t) : 1 < q x t z := by
  rw [mem_closedBall,dist_eq_norm,not_le] at hz
  rw [q,lt_div_iff₀ (by positivity : 0 < t^2)]
  nlinarith

theorem Profile.vanish (hb : Profile b) (ht : 0 < t) (hz : z ∉ closedBall x t) :
    W b x t z = 0 := by rw [W,hb.off _ (q_large ht hz).le,Complex.ofReal_zero]

theorem Profile.support (hb : Profile b) (ht : 0 < t) (x : Plane) :
    tsupport (W b x t) ⊆ closedBall x t :=
  closure_minimal (fun _ h => Classical.byContradiction fun hn => h (hb.vanish ht hn)) isClosed_closedBall

theorem Profile.reg (hb : Profile b) (x : Plane) (t : ℝ) : ContDiff ℝ ∞ (W b x t) := by
  have hq : ContDiff ℝ ∞ (q x t) := by
    exact (((contDiff_id (𝕜:=ℝ)).sub (contDiff_const (c:=x))).norm_sq ℝ).div_const (t^2)
  exact Complex.ofRealCLM.contDiff.comp (hb.smooth.comp hq)

theorem Profile.test (hb : Profile b) (ht : 0 < t) (x : Plane) : Test (W b x t) :=
  ⟨hb.reg _ _,(isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport _)
    (hb.support ht _)⟩

theorem q_deriv (x z v : Plane) (t : ℝ) :
    HasDerivAt (fun s => q x t (traverse z v s)) (2*inner ℝ (z-x) v/t^2) 0 := by
  have h := (traverse_deriv z v).sub_const x
  have e := (h.inner ℝ h).div_const (t^2)
  simp only [traverse_zero,real_inner_self_eq_norm_sq,real_inner_comm (z-x) v,← two_mul] at e
  exact e

theorem first (i : Fin 2) (x z : Plane) (t : ℝ) :
    dx i (W primitive x t) z =
    ((density (q x t z)*(2*inner ℝ (z-x) (basisVec i)/t^2) : ℝ) : ℂ) := by
  have h := (primitive_deriv _).comp 0 (q_deriv x z (basisVec i) t)
  simp only [traverse_zero] at h
  exact (along ((hp.reg x t).differentiable (by simp)) z (basisVec i)).unique
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h)

theorem second (i : Fin 2) (x z : Plane) (t : ℝ) :
    dx i (dx i (W primitive x t)) z =
    ((deriv density (q x t z)*(2*(z-x) i/t^2)^2 + density (q x t z)*(2/t^2) : ℝ) : ℂ) := by
  let v := basisVec i
  have hn : ‖v‖^2 = 1 := by
    rw [square_sum]; fin_cases i <;> norm_num [v,basisVec]
  have h := ((hd.smooth.differentiable (by simp) _).hasDerivAt.comp 0 (q_deriv x z v t)).mul
    ((((traverse_deriv z v).sub_const x).inner ℝ (hasDerivAt_const (0:ℝ) v)).const_mul 2 |>.div_const (t^2))
  have e := along ((dx_smooth i (hp.reg x t)).differentiable (by simp)) z v
  simp only [first] at e
  have w := e.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h)
  simp only [Function.comp_apply,traverse_zero,inner_zero_right,zero_add,add_zero,
    real_inner_self_eq_norm_sq,hn,mul_one,Complex.ofRealCLM_apply] at w
  change fderiv ℝ (dx i (W primitive x t)) z v = _
  rw [w]
  simp only [v,basis_component]
  push_cast
  ring

theorem lap_formula (x z : Plane) (ht : 0 < t) :
    rate x t z = (2*(t:ℂ))⁻¹ * (-lap (W primitive x t) z) := by
  rw [lap_dx (hp.reg x t),second,second,rate]
  generalize density (q x t z) = a
  generalize deriv density (q x t z) = d
  rw [q,square_sum]
  push_cast
  have h : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp <;> ring

theorem K_deriv (x z : Plane) (ht : 0 < t) :
    HasDerivAt (fun s => K x s z) (rate x t z) t := by
  have h := (hasDerivAt_id' t).pow 2
  have hs := (hasDerivAt_const t (‖z-x‖^2)).div h (show t^2 ≠ 0 from pow_ne_zero 2 ht.ne')
  have he := ((hd.smooth.differentiable (by simp) _).hasDerivAt.comp t hs).div h (show t^2 ≠ 0 from pow_ne_zero 2 ht.ne')
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t he using 1 <;> try rfl
  simp only [rate,q,Complex.ofRealCLM_apply,Function.comp_apply,Complex.ofReal_inj,Pi.pow_apply,Pi.div_apply]
  field_simp <;> ring

theorem rate_off (ht : 0 < t) (hz : z ∉ closedBall x t) : rate x t z = 0 := by
  have he : density =ᶠ[𝓝 (q x t z)] fun _ => 0 :=
    (lt_mem_nhds (q_large ht hz)).mono fun s hs => hd.off s (le_of_lt hs)
  simp [rate,he.deriv_eq,hd.off _ (q_large ht hz).le]

end Helmholtz.Nontrapping.ShellGain.Elliptic.Poisson
end

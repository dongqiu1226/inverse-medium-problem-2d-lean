import NextB2Path

/-! Factor the derivative of the backprojection weight into one
copy of the support cutoff and a compactly supported C³ factor.
The remaining two factors use the local arclength derivatives. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.P1S5Kernel (direction)
open Helmholtz.P1S5Symbol (fourth)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
set_option maxHeartbeats 2600000

variable {s : Survey} {a : Medium} {A B : ℝ}

abbrev Slopes := Fin 2 → Coefficient
def labels (s : Survey) (a : Medium) (x : Plane) (θ : ℝ) :=
  endpoint s.b (turn s.b a) (s.entry a x θ)

def Lifted (s : Survey) (a : Medium) (p q : Slopes) :=
  ∀ j x θ, ‖x‖ ≤ radiusMid s →
    ∃ u v : ℝ → ℝ,
      localLift (period s.b) (fun t => (labels s a (line j x t) θ).1) u ∧
      localLift (period s.b) (fun t => (labels s a (line j x t) θ).2) v ∧
      HasDerivAt u (p j (s.entry a x θ) x) 0 ∧
      HasDerivAt v (q j (s.entry a x θ) x) 0

def base (a : Medium) (x : Plane) := (fourth a x)^2/(4*π)

def factors (s : Survey) (a : Medium) (p q : Slopes) : Coefficients :=
  fun j i r x => match i with
  | .value => fderiv ℝ (cut s) x (direction j) * base a x +
      fderiv ℝ (outer s a) x (direction j)
  | .left => outer s a x*p j r x
  | .right => outer s a x*q j r x

theorem outer_eq (s : Survey) (a : Medium) (x : Plane) :
    outer s a x = cut s x*base a x := by rw [outer,base,mul_div_assoc]

theorem factor_derivative (s : Survey) (h : ContDiff ℝ 4 a.n) (p q : Slopes)
    (j : Fin 2) (r : EndsE) (x : Plane) :
    HasDerivAt (fun t => weightOut s a (line j x t))
      (cut s x*factors s a p q j .value r x) 0 := by
  have hb : ContDiff ℝ 4 (fourth a) :=
    (h.sqrt (fun y => (a.pos y).ne')).sqrt
      (fun y => (Real.sqrt_pos.mpr (a.pos y)).ne')
  have ho : ContDiff ℝ 4 (outer s a) := ((cut_smooth s).mul (hb.pow 2)).div_const _
  have hl : HasDerivAt (line j x) (direction j) 0 := by
    simpa only [line,one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const (direction j)).const_add x)
  have hz : line j x 0 = x := by simp [line]
  have h₁ := ((cut_smooth s).differentiable (by norm_num) (line j x 0)).hasFDerivAt
    |>.comp_hasDerivAt 0 hl
  have h₂ := (ho.differentiable (by norm_num) (line j x 0)).hasFDerivAt
    |>.comp_hasDerivAt 0 hl
  have hd := h₁.mul h₂
  simp only [Function.comp_def,hz] at hd
  unfold weightOut
  convert hd using 1 <;> try rfl
  simp only [factors,outer_eq]
  ring

theorem motion_of_lifts (h : ContDiff ℝ 4 a.n) {p q : Slopes} (hl : Lifted s a p q)
    (e : EndpointE s A) (he : e.pt = endpoint s.b (turn s.b a)) :
    Motion s a e (factors s a p q) := by
  intro j x θ hx
  obtain ⟨u,v,hu,hv,hd,hf⟩ := hl j x θ hx
  refine ⟨u,v,_,_,?_,?_,hd,hf,factor_derivative s h p q j _ x,?_,?_⟩
  · unfold endAt
    rw [he]
    exact hu
  · unfold endAt
    rw [he]
    exact hv
  · simp only [weightOut,factors,mul_assoc]
  simp only [weightOut,factors,mul_assoc]

structure CompactJets (s : Survey) (k : Coefficient) (B : ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  smooth : ∀ r, ContDiff ℝ 3 (cpx k r)
  support : ∀ r, tsupport (cpx k r) ⊆ closedBall (0:Plane) (radiusMid s)
  size : ∀ r, ∀ j : ℕ, j ≤ 3 → ∀ x ∈ closedBall (0:Plane) (radiusMid s),
    ‖iteratedFDeriv ℝ j (cpx k r) x‖ ≤ B

def volumePrice (s : Survey) (B : ℝ) := volume.real (closedBall (0:Plane) (radiusMid s))*B

theorem CompactJets.amplitude {k : Coefficient} (h : CompactJets s k B) (hb : 0 ≤ B) :
    Amplitude k (volumePrice s B) := by
  refine ⟨by unfold volumePrice; positivity,h.meas,?_⟩
  intro r
  let K := closedBall (0:Plane) (radiusMid s)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hp : HasCompactSupport (cpx k r) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (h.support r)
  refine ⟨h.smooth r,hp,?_⟩
  intro j hj
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ j (cpx k r) x‖) volume :=
    (((h.smooth r).continuous_iteratedFDeriv
    (by exact_mod_cast hj)).integrable_of_hasCompactSupport (hp.iteratedFDeriv j)).norm
  have hc : Integrable (K.indicator (fun _ => B)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  refine (integral_mono hi hc ?_).trans ?_
  · intro x
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx] using h.size r j hj x hx
    have hz : iteratedFDeriv ℝ j (cpx k r) x = 0 := by
      by_contra hn
      exact hx (h.support r (support_iteratedFDeriv_subset j hn))
    simp [indicator_of_notMem hx,hz]
  rw [integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul]
  exact le_rfl

end Helmholtz.Simple.Upper.HalfOrder.Variation
end

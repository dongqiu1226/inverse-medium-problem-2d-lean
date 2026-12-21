import NextB2Change

/-! Chain rule using only the separate endpoint derivatives in
firstRegular. The representatives may jump by any integer number
of periods, including at a seam of the incoming coordinates. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.P1S5Kernel (direction)
open MeasureTheory Filter Set Metric
open scoped Real Topology
set_option maxHeartbeats 2300000

variable {w : Phase}

theorem real_increment {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (x y : ℝ) :
    ∃ r ∈ Icc (0:ℝ) 1, f y-f x = f' (x+r*(y-x))*(y-x) := by
  let g := fun t => f (x+t*(y-x))
  let d := fun t => f' (x+t*(y-x))*(y-x)
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    have h := ((hasDerivAt_id' t).mul_const (y-x)).const_add x
    simpa [g,d,Function.comp_def] using! (hf (x+t*(y-x))).comp t h
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  exact ⟨r,Ioo_subset_Icc_self hr,by simpa [g,d] using he.symm⟩

theorem intermediate_limit {f r : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hr : ∀ t, r t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun t => f 0+r t*(f t-f 0)) (𝓝[≠] 0) (𝓝 (f 0)) := by
  have hh : Tendsto (fun t => f t) (𝓝[≠] 0) (𝓝 (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp hh)
  intro t
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (hr t).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hr t).2

theorem phase_chain (hw : firstRegular w) {u v : ℝ → ℝ} {p q : ℝ}
    (hu : HasDerivAt u p 0) (hv : HasDerivAt v q 0) :
    HasDerivAt (fun t => w (u t) (v t))
      (tangent w (u 0) (v 0)*p + second w (u 0) (v 0)*q) 0 := by
  have h₁ (t : ℝ) := real_increment (f:=fun y => w y (v t))
    (f':=fun y => tangent w y (v t)) (fun x => (hw.2.2.2.1 x (v t)).hasDerivAt) (u 0) (u t)
  have h₂ (t : ℝ) := real_increment (f:=w (u 0)) (f':=second w (u 0))
    (fun y => (hw.2.2.2.2 (u 0) y).hasDerivAt) (v 0) (v t)
  choose r hr he using h₁
  choose s hs hf using h₂
  have h₃ := intermediate_limit hu.continuousAt hr
  have h₄ := intermediate_limit hv.continuousAt hs
  have h₅ : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) :=
    hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₆ : Tendsto (fun t => tangent w (u 0+r t*(u t-u 0)) (v t)) (𝓝[≠] 0)
      (𝓝 (tangent w (u 0) (v 0))) := hw.2.1.continuousAt.tendsto.comp (h₃.prodMk_nhds h₅)
  have h₇ : Tendsto (fun t => second w (u 0) (v 0+s t*(v t-v 0))) (𝓝[≠] 0)
      (𝓝 (second w (u 0) (v 0))) := hw.2.2.1.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds h₄)
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((h₆.mul (hasDerivAt_iff_tendsto_slope.mp hu)).add
    (h₇.mul (hasDerivAt_iff_tendsto_slope.mp hv))).congr ?_
  intro t
  simp only [slope_def_module,smul_eq_mul]
  linear_combination -((t-0)⁻¹)*(he t) - ((t-0)⁻¹)*(hf t)

def endAt (s : Survey) (a : Medium) {A : ℝ} (e : EndpointE s A) (x : Plane) (θ : ℝ) :=
  e.pt (s.entry a x θ)

def line (j : Fin 2) (x : Plane) (t : ℝ) := x+t • direction j

def localLift (L : ℝ) (f u : ℝ → ℝ) :=
  u 0 = f 0 ∧ ∀ᶠ t in 𝓝 0, ∃ m : ℤ, f t = u t + m • L

variable {s : Survey} {a : Medium} {A : ℝ} {e : EndpointE s A} {k : Coefficients}

/-- Geometric input for one coordinate direction, before any
test function or incoming L² datum is chosen. -/
def Motion (s : Survey) (a : Medium) (e : EndpointE s A) (k : Coefficients) :=
  ∀ j x θ, ‖x‖ ≤ radiusMid s →
    ∃ u v : ℝ → ℝ, ∃ p q : ℝ,
      localLift (period s.b) (fun t => (endAt s a e (line j x t) θ).1) u ∧
      localLift (period s.b) (fun t => (endAt s a e (line j x t) θ).2) v ∧
      HasDerivAt u p 0 ∧ HasDerivAt v q 0 ∧
      HasDerivAt (fun t => weightOut s a (line j x t))
        (cut s x*k j .value (s.entry a x θ) x) 0 ∧
      weightOut s a x*p = cut s x*k j .left (s.entry a x θ) x ∧
      weightOut s a x*q = cut s x*k j .right (s.entry a x θ) x

def trace (s : Survey) (a : Medium) (e : EndpointE s A) (w : Phase) (x : Plane) (θ : ℝ) :=
  weightOut s a x * Function.uncurry w (endAt s a e x θ)

theorem trace_deriv (h : Motion s a e k) (hw : firstRegular w)
    (ht : periodic2 w (period s.b)) (j : Fin 2) (x : Plane) (θ : ℝ) :
    HasDerivAt (fun t => trace s a e w (line j x t) θ) (row s a e k w j x θ) 0 := by
  have hz : line j x 0 = x := by simp [line]
  by_cases hx : ‖x‖ ≤ radiusMid s
  · obtain ⟨u,v,p,q,hu,hv,du,dv,dW,hp,hq⟩ := h j x θ hx
    have he := dW.mul (phase_chain hw du dv)
    have hm : (fun t => trace s a e w (line j x t) θ) =ᶠ[𝓝 0]
        fun t => weightOut s a (line j x t)*w (u t) (v t) := by
      filter_upwards [hu.2,hv.2] with t h₁ h₂
      obtain ⟨m,hm⟩ := h₁
      obtain ⟨n,hn⟩ := h₂
      unfold trace Function.uncurry
      have hper : w (u t + m • period s.b) (v t) = w (u t) (v t) :=
        (ht.1 (v t)).zsmul m (u t)
      rw [hm,hn,(ht.2 _).zsmul n,hper]
    have h₁ : u 0 = (endAt s a e x θ).1 := by simpa only [hz] using hu.1
    have h₂ : v 0 = (endAt s a e x θ).2 := by simpa only [hz] using hv.1
    have h₃ := he.congr_of_eventuallyEq hm
    rw [h₁,h₂,hz] at h₃
    convert h₃ using 1 <;> try rfl
    unfold row density jetPairE endAt
    linear_combination -(tangent w (e.pt (s.entry a x θ)).1 (e.pt (s.entry a x θ)).2)*hp -
      (second w (e.pt (s.entry a x θ)).1 (e.pt (s.entry a x θ)).2)*hq
  have hc : Continuous (line j x) := by unfold line;fun_prop
  have ht' : ∀ᶠ t in 𝓝 (0:ℝ), radiusMid s < ‖line j x t‖ :=
    hc.norm.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hz]; exact lt_of_not_ge hx))
  rw [row,density,cut_zero (lt_of_not_ge hx).le,zero_mul]
  refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [ht'] with t h₁
  simp [trace,weightOut,cut_zero h₁.le]

end Helmholtz.Simple.Upper.HalfOrder
end

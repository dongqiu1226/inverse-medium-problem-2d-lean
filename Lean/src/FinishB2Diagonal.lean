import NextB2Geometry
import NextB1Ready

/-! The fourth derivative seminorm suffices for a bound on the
mixed density. Calibration at the common free chord is essential:
without it the seminorm does not control quadratic polynomials. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity (circulation circulation_pos)
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {s : Survey} {a b : Medium} {z : Pair} {M L : ℝ} {p : Phase}

theorem gap_vanish (s : Survey) (a b : Medium) :
    Function.uncurry (timeGap s a b) =ᶠ[𝓝 (0:Pair)] fun _ => (0:ℝ) := by
  have hb := s.hd.trans s.hb
  have hc : Continuous (fun q : Pair =>
      dist (boundaryPoint s.b q.1) (boundaryPoint s.b q.2)) :=
    ((boundary_continuous _).comp continuous_fst).dist ((boundary_continuous _).comp continuous_snd)
  have hv : dist (boundaryPoint s.b (0:Pair).1) (boundaryPoint s.b (0:Pair).2) <
      2*(s.b-1) := by simp; linarith
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds hv)] with q hq
  change Rigidity.time s.b a.n q.1 q.2 - Rigidity.time s.b b.n q.1 q.2 = 0
  rw [common_strip hb a le_rfl _ _ hq,common_strip hb b le_rfl _ _ hq,sub_self]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pair → E}

theorem zero_deriv_germ (h : f =ᶠ[𝓝 (0:Pair)] fun _ => 0) :
    fderiv ℝ f =ᶠ[𝓝 (0:Pair)] fun _ => 0 := by
  simpa only [fderiv_fun_const] using! h.fderiv (𝕜:=ℝ)

theorem zero_deriv_control {C : ℝ} (hf : Differentiable ℝ f) (hz : f 0 = 0)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hb : ∀ z : Pair, ‖z‖ ≤ L → ‖fderiv ℝ f z‖ ≤ C) :
    ∀ z : Pair, ‖z‖ ≤ L → ‖f z‖ ≤ C*L := by
  intro z h
  have he := (convex_closedBall (0:Pair) L).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) (fun x hx => hb x (mem_closedBall_zero_iff.mp hx))
    (mem_closedBall_self hL) (mem_closedBall_zero_iff.mpr h)
  rw [hz,sub_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left h hC)
end

private abbrev Jet₁ := Pair →L[ℝ] ℝ
private abbrev Jet₂ := Pair →L[ℝ] Jet₁
private abbrev Jet₃ := Pair →L[ℝ] Jet₂

local instance : NormedAddCommGroup Jet₁ := inferInstance
local instance : NormedSpace ℝ Jet₁ := inferInstance
local instance : NormedAddCommGroup Jet₂ := inferInstance
local instance : NormedSpace ℝ Jet₂ := inferInstance
local instance : NormedAddCommGroup Jet₃ := inferInstance
local instance : NormedSpace ℝ Jet₃ := inferInstance

theorem second_control (hp : PhaseLift.Regular p M)
    (he : Function.uncurry p =ᶠ[𝓝 (0:Pair)] fun _ => 0)
    (hl : 0 ≤ L) (hz : ‖z‖ ≤ L) :
    ‖D₂ p z‖ ≤ |M| * L*L*L := by
  have h₁ : D₁ p =ᶠ[𝓝 0] fun _ => 0 := zero_deriv_germ he
  have h₂ : D₂ p =ᶠ[𝓝 0] fun _ => 0 := zero_deriv_germ h₁
  have h₃ : D₃ p =ᶠ[𝓝 0] fun _ => 0 := zero_deriv_germ (f:=D₂ p) h₂
  have h₄ : D₄ p =ᶠ[𝓝 0] fun _ => 0 := zero_deriv_germ (f:=D₃ p) h₃
  have hf (u : Pair) (hu : ‖u‖ ≤ L) : ‖D₄ p u‖ ≤ |M| * L := by
    have h := hp.2.2.2.2 u 0
    rw [h₄.eq_of_nhds,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul (le_abs_self _) hu (norm_nonneg _) (abs_nonneg _))
  have hg := zero_deriv_control hp.2.2.2.1 h₃.eq_of_nhds (by positivity : 0 ≤ |M| * L) hl hf
  exact zero_deriv_control hp.2.2.1 h₂.eq_of_nhds (by positivity : 0 ≤ |M| * L*L) hl hg z hz

theorem timegap_second (ha : PhaseLift.Regular (regularTime s a) M)
    (hb : PhaseLift.Regular (regularTime s b) M) (hz : z ∈ boxK s.b) :
    ‖D₂ (timeGap s a b) z‖ ≤ |2*M| * circulation s.b*circulation s.b*circulation s.b := by
  have hg : PhaseLift.Regular (timeGap s a b) (2*M) := by
    rw [relative]
    exact regular_sub ha hb
  apply second_control hg (gap_vanish s a b)
    (circulation_pos (zero_lt_one.trans (s.hd.trans s.hb))).le
  rw [Prod.norm_def,Real.norm_of_nonneg hz.1.1,Real.norm_of_nonneg hz.2.1]
  exact max_le hz.1.2 hz.2.2

end Helmholtz.Simple.Upper.HalfOrder.Variation
end

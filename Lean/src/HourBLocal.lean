import HourBCutoffs
import HourEFree

/-! The two cutoffs are different. η selects the exact outward Hankel
solution near y. χ is the outer receiver cutoff. The optical equations
are required only at points used by the actual parametrix. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1900000

def HankelAway (H : Profile) :=
  ∀ k : ℝ, 0 < k → ∀ x y : Plane, x ≠ y →
    LocalC (freesource H y k) x ∧ negativeHelmholtz 1 k (freesource H y k) x = 0

def Collar (d : Transport) (H : Profile) (N k : ℝ) :=
  ∀ x y : Plane, d.r ≤ ‖x-y‖ → ∀ φ a b : ScalarField, flatMatch φ a b x y →
    CollarData φ a b (freesource H y k) N k x

structure Gluing (d : Transport) (p : Beam) (n : Medium) (χ η : ScalarField)
    (k : ℝ) (y : Plane) : Prop where
  smooth : ContDiff ℝ 2 η
  inner : ∀ x, ‖x-y‖ < d.r → η x = 0
  outer : ∀ x, 2*d.r ≤ ‖x-y‖ → η x = 1
  transition : ∀ x, d.r ≤ ‖x-y‖ → ‖x-y‖ ≤ 2*d.r →
    flatMatch p.φ p.a p.b x y ∧ |η x| ≤ 1 ∧ |laplace η x| ≤ d.D ∧
      ∀ i, |dirOne η x i| ≤ d.D
  extension : ∀ x, d.r ≤ ‖x-y‖ → LocalC p.φ x ∧ LocalC p.a x
  equations : ∀ x, χ x ≠ 0 → d.r ≤ ‖x-y‖ → Prepared d p n k x

def stitched (d : Transport) (p : Beam) (η : ScalarField) (H : Profile) (y : Plane) (k : ℝ) :=
  patch η (p.field d k) (freesource H y k)

variable {k N L : ℝ} {n : Medium} {d : Transport} {p : Beam} {x y : Plane}
    {η χ : ScalarField} {H : Profile}

theorem collar_uniform (d : Transport) (hh : TwoOrders H) :
    ∃ N K : ℝ, 0 < N ∧ 1 ≤ K ∧ ∀ k : ℝ, K ≤ k → Collar d H N k :=
  free_collar hh d.hr

theorem Gluing.near (h : Gluing d p n χ η k y) (hx : ‖x-y‖ < d.r) (H : Profile) :
    stitched d p η H y k =ᶠ[𝓝 x] freesource H y k := by
  filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
    continuous_const).mem_nhds hx] with z hz
  exact patch_zero _ _ (h.inner z hz)

theorem Gluing.far (h : Gluing d p n χ η k y) (hx : 2*d.r < ‖x-y‖) (H : Profile) :
    stitched d p η H y k =ᶠ[𝓝 x] p.field d k := by
  filter_upwards [(isOpen_lt continuous_const
    (continuous_id.sub continuous_const).norm).mem_nhds hx] with z hz
  exact patch_one _ _ (h.outer z (le_of_lt hz))

theorem Gluing.regular (h : Gluing d p n χ η k y) (hk : 0 < k) (hh : HankelAway H)
    (x : Plane) (hx : x ≠ y) : LocalC (stitched d p η H y k) x := by
  have hu := (hh k hk x y hx).1
  by_cases hr : ‖x-y‖ < d.r
  · have he := h.near hr H
    filter_upwards [eventually_eventually_nhds.mpr he,hu] with z hz hz'
    exact hz'.congr_of_eventuallyEq hz
  obtain ⟨hφ,ha⟩ := h.extension x (le_of_not_gt hr)
  have hb : LocalC (p.smoothed d k) x := by
    have he := (Helmholtz.Paper.WKB.WFB1.convolution_rules d.w p.b d.smooth d.weight.compact p.smooth _ (ε_pos hk)).1
    exact Eventually.of_forall (fun _ ↦ (he.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  have hη : LocalC η x := Eventually.of_forall (fun _ ↦ h.smooth.contDiffAt)
  exact hu.add (hη.cut ((hφ.wave ha hb k).sub hu))

theorem unit_equation (hh : HankelAway H) (hk : 0 < k) (hx : x ≠ y) (hn : n.n x = 1) :
    negativeHelmholtz n.n k (freesource H y k) x = 0 := by
  have he := (hh k hk x y hx).2
  simpa only [negativeHelmholtz,hn,Pi.one_apply] using he

theorem Gluing.bound (h : Gluing d p n χ η k y) (hk : 1 ≤ k) (hh : HankelAway H)
    (hN : 0 ≤ N) (hcol : Collar d H N k) (hy : 1+2*d.r ≤ ‖y‖)
    (hx : x ≠ y) (hc : χ x ≠ 0) :
    ‖negativeHelmholtz n.n k (stitched d p η H y k) x‖ ≤ d.total N*ε k := by
  have hk' := zero_lt_one.trans_le hk
  have he := ε_pos hk'
  by_cases hr : ‖x-y‖ < d.r
  · have hn : n.n x = 1 := by
      have h₁ := norm_add_le (y-x) x
      rw [sub_add_cancel,norm_sub_rev] at h₁
      exact n.exterior x (by linarith [d.hr])
    rw [negative_congr n.n k (h.near hr H),unit_equation hh hk' hx hn,norm_zero]
    exact mul_nonneg (d.total_nonneg _) he.le
  have hr' := le_of_not_gt hr
  have hp := h.equations x hc hr'
  by_cases ht : 2*d.r < ‖x-y‖
  · rw [negative_congr n.n k (h.far ht H)]
    exact (hp.error hk').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
  have hn : n.n x = 1 := by
    have h₁ := norm_add_le (y-x) x
    rw [sub_add_cancel,norm_sub_rev] at h₁
    exact n.exterior x (by linarith)
  obtain ⟨hf,ha,hb,hd⟩ := h.transition x hr' (le_of_not_gt ht)
  have hφ : p.φ =ᶠ[𝓝 x] radialDist y := hf.mono fun _ he ↦ he.1
  have hu (i : Fin 2) : |dirOne p.φ x i| ≤ 1 := by
    rw [dirOne,hφ.fderiv_eq]
    exact dist_slope (d.hr.trans_le hr') i
  exact hp.transition hk hN (Eventually.of_forall (fun _ ↦ h.smooth.contDiffAt))
    (hh k hk' x y hx).1 (unit_equation hh hk' hx hn) ha hb hd hu (hcol x y hr' _ _ _ hf)

#print axioms Gluing.regular
#print axioms Gluing.bound
end Helmholtz.Simple.Upper.Defect
end

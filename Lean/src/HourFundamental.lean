import HourHankel
import HourFKinetic

/- Apply the outgoing inverse to the differential expression of a
compact test. Uniqueness recovers the test itself, and evaluation at
the origin gives the distributional normalization needed in §6. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.HourD Helmholtz.Concentration.LocalResolvent
open Helmholtz.Direct.Acoustic (laplace Sommerfeld)
open Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Nontrapping (chart)
open Helmholtz.WaveWindow.Control (homogeneous_difference)
open Helmholtz.Optimality.AngularParity.Disk (axis axis_unit)
open InnerProductSpace Laplacian
namespace Helmholtz.Instability.P1HS.Cone.Source
open WFC1.RigidStrip (diff diff_smooth lap_sides)
local notation "Pt" => Helmholtz.Data.Plane

theorem compact_sommerfeld {u : Pt → ℂ} (hs : HasCompactSupport u) (k : ℝ) :
    Sommerfeld k u := by
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport u) from hs).exists_bound_of_continuousOn
    (continuous_id : Continuous (id : Pt → Pt)).continuousOn
  intro ε hε
  refine ⟨|M|+1,by positivity,fun ρ hρ β => ?_⟩
  have h : M < ρ := by linarith [le_abs_self M]
  have he : (fun t : ℝ => u (t • axis β)) =ᶠ[𝓝 ρ] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with t ht
    by_contra hn
    have hh : ‖t • axis β‖ ≤ M := hM _ (subset_tsupport u hn)
    rw [norm_smul,Real.norm_eq_abs,Helmholtz.Optimality.AngularParity.Disk.axis_unit,mul_one] at hh
    exact (not_lt.mpr ((le_abs_self t).trans hh)) ht
  rw [he.deriv_eq,he.eq_of_nhds]
  simpa using hε

def rhs (u : Pt → ℂ) := -(dx 0 (dx 0 u) + dx 1 (dx 1 u)) - u

theorem recover {H : Radial.Profile} (c : ClassicalFacts H) {u : Pt → ℂ}
    (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    freeField H 1 (rhs u) = u := by
  have hc : Continuous (rhs u) :=
    ((dx_twice_cont 0 hu).add (dx_twice_cont 1 hu)).neg.sub hu.continuous
  have hK : HasCompactSupport (rhs u) :=
    ((dx_compact 0 (dx_compact 0 hs)).add (dx_compact 1 (dx_compact 1 hs))).neg.sub hs
  obtain ⟨h₁,h₂,h₃⟩ := c.green 1 zero_lt_one _ (hc.memLp_of_hasCompactSupport hK) hK
  have he : ∀ x, residual 1 1 u x = -rhs u x := by
    intro x
    simp [Helmholtz.Direct.Comparison.residual,laplace_dx hu,rhs] <;> ring
  apply sub_eq_zero.mp
  exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ zero_lt_one _
    (h₁.sub hu.continuous)
    (homogeneous_difference h₂ (classical_forced hu he) (ae_of_all _ fun _ => rfl))
    (h₃.sub (sommerfeld_radiates hu (compact_sommerfeld hs 1)))

theorem dx_chart (i : Fin 2) {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ) :
    dx i (φ ∘ chart) = diff (chart (basisVec i)) φ ∘ chart := by
  funext x
  have ht := ((h.differentiable (by simp) (chart x)).hasFDerivAt.comp x
    chart.toContinuousLinearMap.hasFDerivAt)
  unfold dx diff
  rw [ht.fderiv]
  rfl

theorem rhs_chart {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ) (x : Pt) :
    rhs (φ ∘ chart) x = kinetic 1 φ (chart x) := by
  have ha : chart (basisVec 0) = 1 := by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    ext i
    fin_cases i
    · change (1:ℝ) = (1:ℂ).re
      simp
    · change (0:ℝ) = (1:ℂ).im
      simp
  have hb : chart (basisVec 1) = Complex.I := by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    ext i
    fin_cases i
    · change (0:ℝ) = Complex.I.re
      simp
    · change (1:ℝ) = Complex.I.im
      simp
  rw [rhs,dx_chart 0 h,dx_chart 1 h,dx_chart 0 (diff_smooth _ h),
    dx_chart 1 (diff_smooth _ h),ha,hb,kinetic,lap_sides h]
  simp <;> ring

theorem fundamental {H : Radial.Profile} {B : ℂ → ℂ}
    (c : ClassicalFacts H) (hb : SameHankel B H) : Fundamental B := by
  intro φ h hs
  have hd : ContDiff ℝ 2 (φ ∘ chart) :=
    (h.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp chart.toContinuousLinearMap.contDiff
  have he := congrFun (recover c hd (hs.comp_homeomorph chart.toHomeomorph)) 0
  simp only [Function.comp_apply,map_zero,freeField] at he
  rw [← he,← MeasureTheory.integral_comp chart]
  apply integral_congr_ae
  have hn : ∀ᵐ y ∂(volume : Measure Pt), y ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn] with y hy
  simp only [Function.comp_apply,chart.norm_map,hb _ (norm_pos_iff.mpr hy),
    freeKernel,one_mul,sub_zero,rhs_chart h]

end Helmholtz.Instability.P1HS.Cone.Source
end

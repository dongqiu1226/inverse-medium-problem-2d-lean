import NextA
import InxBall

/- main.tex, volume potential convention in Section 2 and Lemma 3.2.
The Helmholtz right hand side contains k²(n-1). The angular Green
function in Graf's formula does not include this factor.
The local scalar limit is a consequence of DLMF 10.7.2 for H₀⁽¹⁾.
No product-measure integrability assumption is used. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Real Topology
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Acoustic
open Helmholtz.ScatteringPhysical Helmholtz.Continuation.GrafDensity
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk inverse_product)
namespace Helmholtz.Continuation.Original.Sobolev
local instance kernelAngle : Fact (0 < 2 * π) := ⟨by positivity⟩
local notation "Pt" => Helmholtz.Data.Plane

def OrderZeroLimit (H : ℝ → ℕ → ℂ) :=
  Tendsto (fun t : ℝ => t * ‖H t 0‖) (𝓝[>] 0) (𝓝 0)

def volumeCylinder (H : ℝ → ℕ → ℂ) (k : ℝ) (x y : Pt) :=
  (k:ℂ)^2 * freeCylinder H k x y

theorem cylinder_majorant {H : ℝ → ℕ → ℂ} (hc : CylinderFacts H)
    (h0 : OrderZeroLimit H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → ‖H t 0‖ ≤ A + t⁻¹ := by
  unfold OrderZeroLimit at h0
  have hs : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioi (0:ℝ) → t * ‖H t 0‖ < 1 :=
    eventually_nhdsWithin_iff.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨d,hd,small⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨B,hB,hlarge⟩ := hc.tail_constant 0 hd
  let A := max B ‖H 0 0‖
  have ha : 0 ≤ A := hB.trans (le_max_left _ _)
  refine ⟨A,ha,?_⟩
  intro t ht
  rcases ht.eq_or_lt with ht' | hp
  · subst t
    simpa using (show ‖H 0 0‖ ≤ A from le_max_right _ _)
  rcases le_or_gt d t with h | h
  · exact ((hlarge t h).trans (le_max_left _ _)).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr ht))
  have hh : t * ‖H t 0‖ < 1 :=
    small (show t ∈ Metric.ball (0:ℝ) d by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp] using h) (show t ∈ Ioi (0:ℝ) from hp)
  refine le_trans ?_ (le_add_of_nonneg_left ha)
  rw [← one_div, le_div_iff₀ hp, mul_comm]
  exact hh.le

theorem volumeCylinder_integrable {H : ℝ → ℕ → ℂ} (hc : CylinderFacts H)
    (h0 : OrderZeroLimit H) {k : ℝ} (hk : 0 < k) :
    Integrable (Function.uncurry (volumeCylinder H k))
      (Helmholtz.ScatteringPhysical.diskMeasure.prod Helmholtz.ScatteringPhysical.diskMeasure) := by
  obtain ⟨A,_,ha⟩ := cylinder_majorant hc h0
  have hm : Measurable (fun t : ℝ => H |t| 0) := by
    apply measurable_of_continuousOn_compl_singleton 0
    intro t ht
    have hp : |t| ∈ Ioi (0:ℝ) := abs_pos.mpr (show t ≠ 0 from ht)
    exact (((hc.regular 0).continuousAt (isOpen_Ioi.mem_nhds hp)).comp
      continuous_abs.continuousAt).continuousWithinAt
  have hm' : Measurable (fun p : Pt × Pt => H (k*‖p.1-p.2‖) 0) := by
    have h := hm.comp (show Measurable (fun p : Pt × Pt => k*‖p.1-p.2‖) by fun_prop)
    have hpos (p : Pt × Pt) : 0 ≤ k*‖p.1-p.2‖ := by positivity
    have he : (fun p : Pt × Pt => H (k*‖p.1-p.2‖) 0) =
        (fun t : ℝ => H |t| 0) ∘ (fun p : Pt × Pt => k*‖p.1-p.2‖) := by
      funext p
      simp only [Function.comp_apply, abs_of_nonneg (hpos p)]
    exact he.symm ▸ h
  have hi : Integrable (fun p : Pt × Pt => H (k*‖p.1-p.2‖) 0)
      (unitDisk.prod unitDisk) := by
    refine ((integrable_const A).add (inverse_product.mul_const k⁻¹)).mono'
      hm'.aestronglyMeasurable ?_
    filter_upwards with p
    simpa only [mul_inv_rev] using! ha (k*‖p.1-p.2‖) (by positivity)
  exact (hi.const_mul outgoingFactor).const_mul ((k:ℂ)^2)

variable {D Y X Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
attribute [local instance] Helmholtz.Continuation.GrafDensity.finiteRing
  Helmholtz.Continuation.GrafDensity.finiteDisk

theorem physical_volume_data {S : Set Medium} {F : Forward} {k₀ : ℝ}
    (hk : 0 < k₀) (fc : ∀ a ∈ S, ContinuousOn (F a) (Ioi 0))
    (H : ℝ → ℕ → ℂ)
    (cylinder : CylinderFacts H)
    (h0 : OrderZeroLimit H)
    (data : ∀ t : ℝ, 0 < t → ∃ A T B L : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ B ∧ 0 ≤ L ∧
      ∀ a ∈ S, ∀ datum : ℂ → ℂ → ℂ, datum = H₁ ∨ datum = H₂ →
        ∃ (m : WaveModel D Y X Z Coeff Q R realise datum A T) (M : ℝ → Angle → Coeff),
          ∀ k ≥ t, ResolventAt sourceMeasure fieldMeasure m (M k) H k B L ∧ MemLp (M k) 2 σ ∧
            ∃ v : ℝ → Pt → ℂ, VolumeSolution k a v (volumeCylinder H k) ∧ represents k v (F a k) ∧
              ∀ θ, SameDisk (realise (onAngles (M k) θ)) (fun x => field k v θ (chart.symm x))) :
    PhysicalBranches S F k₀ := by
  have disk : ∀ᵐ x ∂fieldMeasure, ‖x‖ ≤ 9/8 := by
    have hb : MeasurableSet (Metric.ball (0 : ℂ) (9/8)) := measurableSet_ball
    filter_upwards [ae_restrict_mem hb] with x hx
    simpa only [dist_zero_right] using (Metric.mem_ball.mp hx).le
  exact physical_from_cylinders hk fc (volumeCylinder H)
    (fun k _ x y => by unfold volumeCylinder; rw [freeCylinder_symm H k x y])
    (fun _ hk => volumeCylinder_integrable cylinder h0 hk) ring_support disk H cylinder data

end Helmholtz.Continuation.Original.Sobolev
end

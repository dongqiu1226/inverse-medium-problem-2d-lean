import WFB2UniformCollar
import P1S5MetricVariation

/-! Lemma 5.5 (1678–1684). Extend the actual distance difference
from a small perturbation strip without any regularity assumption
on the diagonal or outside that strip. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Simple
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Allowed point Joint)
variable {b s r : ℝ} {a : Medium} {γ : OpticalComparison.Rays}

theorem strip_retraction {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ (∀ t, P (φ t)) ∧ ∀ᶠ t in 𝓝 (0:ℝ), φ t = t := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hP
  let χ : ContDiffBump (0:ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨fun t => χ t * t,χ.contDiff.mul contDiff_id,?_,?_⟩
  · intro t
    apply h
    rw [mem_ball,dist_zero_right,norm_mul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖t‖ δ with ht|ht
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt ht
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact ht),zero_mul]
      exact hδ
  · filter_upwards [χ.eventuallyEq_one] with t ht
    change χ t = 1 at ht
    rw [ht,one_mul]

def physicalGap (a : Medium) (γ : OpticalComparison.Rays)
    (d : ℝ → Medium) (η : ℝ → OpticalComparison.Rays) (z : ArcPair × ℝ) :=
  gap (d z.2) a (η z.2) γ z.1.1 z.1.2

theorem extend_physical_gap (hb : 1 < b) (ha : Minimizing b a γ) (hj : Joint γ)
    {d : ℝ → Medium} {η : ℝ → OpticalComparison.Rays}
    (hz : ∀ z : ArcPair, physicalGap a γ d η (z,0) = 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Minimizing b (d t) (η t) ∧
      ∀ z : ArcPair, OpticalComparison.point b z.1 ≠ OpticalComparison.point b z.2 →
        ContDiffAt ℝ 2 (physicalGap a γ d η) (z,t)) :
    ∃ L : ArcPair × ℝ → ℝ, ContDiff ℝ 2 L ∧ (∀ z, L (z,0) = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ s r, gap (d t) a (η t) γ s r = L ((s,r),t) := by
  obtain ⟨φ,hφ,hp,he⟩ := strip_retraction h
  let R := fun z : ArcPair × ℝ => (z.1,φ z.2)
  have hr : ContDiff ℝ 2 R := contDiff_fst.prodMk (hφ.comp contDiff_snd)
  let L := physicalGap a γ d η ∘ R
  refine ⟨L,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro z
    by_cases hd : OpticalComparison.point b z.1.1 = OpticalComparison.point b z.1.2
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      have hs : Tendsto (fun x : ArcPair × ℝ => x.1) (𝓝 z) (𝓝 z.1) :=
        continuous_fst.continuousAt
      filter_upwards [hs.eventually (uniform_diagonal_gap hb ha hj hd)] with x hx
      exact hx _ _ (hp x.2).1
    exact ((hp z.2).2 z.1 hd).comp z hr.contDiffAt
  · intro z
    change physicalGap a γ d η (z,φ 0) = 0
    rw [he.self_of_nhds,hz]
  · filter_upwards [he] with t ht
    intro s r
    simp only [L,Function.comp_apply,R,physicalGap,ht]

#print axioms strip_retraction
#print axioms extend_physical_gap
end Helmholtz.Interfaces.RayForms
end

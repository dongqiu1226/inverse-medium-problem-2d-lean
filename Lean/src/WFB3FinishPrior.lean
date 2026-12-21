import WFB3FinishSamples
import FinishStatements
import HourDEscape

/-! The lower examples for Theorem 1.1 lie in one fixed admissible
family for each regularity. The support criterion for these media
gives 2n+Dn[x] ≥ n. Unit geodesic energy converts this directly to a
uniform positive derivative, also at each C¹ limit of the family. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Optimality.AngularParity.Disk (basicGeometry)
open Helmholtz.Optimality.AngularParity.Disk.LogTail (AxisPlancherel)
open Helmholtz.Concentration.Virial (monotone_scalar)
open Helmholtz.Simple.Diff.Regularization
open Helmholtz2D.Radius (radius)
set_option maxHeartbeats 2400000

variable {F : Forward} {H : Radial.Profile} {s k₀ K₀ : ℝ} {S : Set Medium}

theorem escape_annular_class (h : ∀ a ∈ S, basicGeometry a.n) : Escapes S := by
  rintro m hd ⟨u,hu,ht⟩
  have hh (x : Plane) : m x ≤ 2*m x + fderiv ℝ m x x := by
    have hd' : Tendsto (fun i => fderiv ℝ (u i).n x x) atTop (𝓝 (fderiv ℝ m x x)) :=
      ((show Continuous (fun L : Plane →L[ℝ] ℝ => L x) from
        continuous_id.clm_apply continuous_const).tendsto _).comp (limit_derivative ht x)
    apply le_of_tendsto_of_tendsto (limit_value ht x) (((limit_value ht x).const_mul 2).add hd')
    filter_upwards with i
    have hv := ((fderiv ℝ (u i).n x).le_opNorm x).trans ((h _ (hu i)).2.2 x).2.2
    rw [Real.norm_eq_abs] at hv
    linarith [(abs_le.mp hv).1]
  have bound (x : Plane) : m x ≤ 2 :=
    le_of_tendsto (limit_value ht x) (Eventually.of_forall fun i => ((h _ (hu i)).2.2 x).2.1)
  intro Z hz he K hK
  have mono : Monotone (fun t => momentRay m Z t - t/2) := by
    apply monotone_scalar
    intro t
    refine ⟨_,(ray_growth hd hz he t).sub ((hasDerivAt_id' t).div_const 2),?_⟩
    have hb := mul_le_mul_of_nonneg_right (hh (Z t).1) (sq_nonneg ‖(Z t).2‖)
    rw [he t] at hb
    linarith
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Plane => x) K)
  have stayed (t) (ht : (Z t).1 ∈ K) := abs_le.mp
    (ray_bound (by norm_num : (0:ℝ) < 2) bound he t (hR _ ht))
  constructor
  · filter_upwards [eventually_ge_atTop (0:ℝ),
      eventually_gt_atTop (6*R-2*momentRay m Z 0)] with t ht ht'
    intro hk
    have hm := mono ht
    simp only [zero_div,sub_zero] at hm
    linarith [(stayed t hk).2]
  filter_upwards [eventually_le_atBot (0:ℝ),
    eventually_lt_atBot (-6*R-2*momentRay m Z 0)] with t ht ht'
  intro hk
  have hm := mono ht
  simp only [zero_div,sub_zero] at hm
  linarith [(stayed t hk).1]

/-- The high-order class is needed only for the last assertion in
Lemma 5.8. Fix an auxiliary order 5 when testing Theorem 1.1. -/
def AngularClass (s : ℝ) := {n : Medium | AnnularPrior 4 1 1 s n}

theorem angular_priors (s : ℝ) :
    (∀ n ∈ AngularClass s, ∀ x, 1/2 ≤ n.n x ∧ n.n x ≤ 2) ∧
    Escapes (AngularClass s) ∧ (∀ n ∈ AngularClass s, C11 1 n ∧ Sobolev s 1 n) := by
  have hg : ∀ n ∈ AngularClass s, basicGeometry n.n := fun _ h => h.2.2.2.2.2.2
  exact ⟨fun n hn x => ⟨((hg n hn).2.2 x).1,((hg n hn).2.2 x).2.1⟩,
    escape_annular_class hg,fun _ h => ⟨h.2.1,h.2.2.1⟩⟩

def FullTail (S : Set Medium) (F : Forward) (s : ℝ) :=
  ∀ k₀ K₀ : ℝ, 0 < k₀ → k₀ < K₀ → ∃ c : ℝ, 0 < c ∧ ∀ K ≥ K₀,
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ u ∈ S, ∃ v ∈ S,
      onSet F (Icc k₀ K) δ u v ∧ maximum (mismatch F u v) (Icc k₀ K) ≤ δ ∧
      c*(radius K δ)^(-s) ≤ energyError u v

theorem angular_lower (c : ClassicalFacts H) (hp : AxisPlancherel)
    (f : Acoustic.ForwardProblem differentiableMedia F) (hs : 2 ≤ s) :
    FullTail (AngularClass s) F s := by
  intro k₀ K₀ h₀ h₁
  obtain ⟨_,d,_,hd,_,he⟩ := lemma_5_8_physical c hp f h₀ h₁ 4 hs one_pos le_rfl one_pos
  refine ⟨d,hd,?_⟩
  intro K hK δ hδ hu
  obtain ⟨_,u,v,_,_,_,ha,hb,hdata⟩ := he K hK δ hδ hu
  exact ⟨u,ha,v,hb,hdata⟩

theorem Paper.sharp_tails (p : Paper F) (c : ClassicalFacts H) (hp : AxisPlancherel) :
    (PaperRates (AngularClass 2) F 2 (4/5) 2 ∧ FullTail (AngularClass 2) F 2) ∧
    (PaperRates (AngularClass (5/2)) F (5/2) (3/4) (3/2) ∧
      FullTail (AngularClass (5/2)) F (5/2)) := by
  obtain ⟨h₁,e₁,r₁⟩ := angular_priors 2
  obtain ⟨h₂,e₂,r₂⟩ := angular_priors (5/2)
  refine ⟨⟨?_,angular_lower c hp p.physical le_rfl⟩,⟨?_,angular_lower c hp p.physical (by norm_num)⟩⟩
  · exact (p.nontrapping _ _ _ 1 (by norm_num : (0:ℝ) < 1/2) h₁ e₁ zero_le_one).1
      (fun _ h => (r₁ _ h).1)
  exact (p.nontrapping _ _ _ 1 (by norm_num : (0:ℝ) < 1/2) h₂ e₂ zero_le_one).2
    (fun _ h => (r₂ _ h).2)

#print axioms angular_lower
#print axioms Paper.sharp_tails
end Helmholtz.Main
end

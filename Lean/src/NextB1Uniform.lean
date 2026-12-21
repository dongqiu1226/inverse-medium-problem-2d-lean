import NextB1MetricJet

/-! Uniform lower bounds and the six second-jet bounds on the
compactified polar domain. All scalar coefficients are computed.
Jacobi correction jets are obtained by the Volterra inverse; there
is no family-dependent bound on the inverse among the data. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Jets
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces
open Helmholtz.P1S5Polar (Polar Joint Coeffs coords Bounded VariableArea)
open Helmholtz.WFB1.Jacobi (Path PolarData uniform_coefficients field_value coeff_area)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2700000

variable {A : Type} [MetricSpace A] [CompactSpace A] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} {m : A → Medium}

def patch (A : Type) (R : ℝ) : Set (A × Polar) := univ ×ˢ sector R

theorem patch_compact (A : Type) [MetricSpace A] [CompactSpace A] (R : ℝ) :
    IsCompact (patch A R) := isCompact_univ.prod (compact_sector R)

structure ContinuousJets (R : ℝ) (f : A → Polar → F) : Prop where
  regular : ∀ a p, p ∈ sector R → ContDiffAt ℝ 2 (f a) p
  joint : ContinuousOn (fun q : A × Polar => f q.1 q.2) (patch A R)
  derivatives : ∀ i : ℕ, i ≤ 2 → ContinuousOn
    (fun q : A × Polar => iteratedFDeriv ℝ i (f q.1) q.2) (patch A R)

theorem ContinuousJets.bound {f : A → Polar → F} (h : ContinuousJets R f) :
    ∃ B, 0 ≤ B ∧ ∀ a p, p ∈ sector R → Bounded B (f a) p := by
  have hu (i : ℕ) (hi : i ≤ 2) := (patch_compact A R).exists_bound_of_continuousOn
    (h.derivatives i hi)
  obtain ⟨u,h₀⟩ := hu 0 (by decide)
  obtain ⟨v,h₁⟩ := hu 1 (by decide)
  obtain ⟨w,h₂⟩ := hu 2 (by decide)
  refine ⟨|u|+|v|+|w|,by positivity,fun k p hp => ⟨h.regular k p hp,?_⟩⟩
  intro i hi
  have hq : (k,p) ∈ patch A R := ⟨mem_univ _,hp⟩
  interval_cases i
  · exact (h₀ _ hq).trans (by linarith [le_abs_self u,abs_nonneg v,abs_nonneg w])
  · exact (h₁ _ hq).trans (by linarith [le_abs_self v,abs_nonneg u,abs_nonneg w])
  · exact (h₂ _ hq).trans (by linarith [le_abs_self w,abs_nonneg u,abs_nonneg v])

structure PolarJets (m : A → Medium) (R : ℝ) : Prop where
  speed : ContinuousJets R (fun k => a (m k))
  first : ContinuousJets R (fun k => ell (m k))
  distance : ContinuousJets R (fun k => (g (m k)).D)
  defect : ContinuousJets R (fun k => (g (m k)).b₀)
  weights : ContinuousJets R (fun k => b₂ (m k))
  curvature : ContinuousJets R (fun k => profile (m k))

def Unfocal (n : Medium) (R : ℝ) :=
  ∀ x y : Plane, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → 0 < spreading n x y

theorem jacobi_positive {n : Medium} (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n)
    (hf : Unfocal n R) {p : Polar} (hp : p ∈ sector R) :
    0 < (corrected n (g n)).J p := by
  apply jacobi_lower _ _ hp (distance_positive hd hp)
  intro hr
  have hx : ValidPair n R p.1 (endPoint p) := ⟨hd,hp.2.1,hp.2.2⟩
  have he := sector_distinct hp hr
  refine ⟨_,hf _ _ hp.2.1 hp.2.2 he,?_⟩
  rw [← (expansion hn R).metric p hp hr]
  exact hx.scaled he

theorem PolarJets.data (h : PolarJets m R)
    (hd : ∀ k, SimpleDisc (m k) R) (hn : ∀ k, ContDiff ℝ 4 (m k).n)
    (hf : ∀ k, Unfocal (m k) R) :
    ∃ B, PolarData R B (fun k => g (m k)) (fun k => profile (m k)) (patch A R) := by
  obtain ⟨u,hu,h₁⟩ := h.speed.bound
  obtain ⟨v,hv,h₂⟩ := h.first.bound
  obtain ⟨w,hw,h₃⟩ := h.defect.bound
  obtain ⟨x,hx,h₄⟩ := h.weights.bound
  obtain ⟨y,hy,h₅⟩ := h.distance.bound
  obtain ⟨z,hz,h₆⟩ := h.curvature.bound
  refine ⟨u+v+w+x+y+z,patch_compact A R,?_,h.speed.joint,h.distance.joint,h.curvature.joint,?_,?_⟩
  · intro k p he hp hq
    exact ⟨mem_univ _,sector_pair hp hq he⟩
  · intro q hq
    refine ⟨a_pos _ _,distance_positive (hd q.1) hq.2,?_⟩
    have hj := jacobi_positive (hd q.1) (hn q.1) (hf q.1) hq.2
    rw [corrected,coeff_area] at hj
    unfold Helmholtz.WFB1.Jacobi.scaled
    rw [smul_smul,show q.2.2.1*q.2.2.1*((g (m q.1)).D q.2*(g (m q.1)).D q.2) =
        (q.2.2.1*(g (m q.1)).D q.2)*(q.2.2.1*(g (m q.1)).D q.2) by ring]
    exact hj
  · intro k p hp
    exact ⟨(h₁ k p hp.2).mono (by linarith),(h₂ k p hp.2).mono (by linarith),
      (h₃ k p hp.2).mono (by linarith),(h₄ k p hp.2).mono (by linarith),
      (h₅ k p hp.2).mono (by linarith),(h₆ k p hp.2).mono (by linarith)⟩

theorem PolarJets.constants (h : PolarJets m R)
    (hd : ∀ k, SimpleDisc (m k) R) (hn : ∀ k, ContDiff ℝ 4 (m k).n)
    (hf : ∀ k, Unfocal (m k) R) :
    ∃ c B, 0 < c ∧ (∀ k, (corrected (m k) (g (m k))).OnDisk R c B) ∧
    VariableArea R (fun k => corrected (m k) (g (m k))) := by
  obtain ⟨_,hp⟩ := h.data hd hn hf
  exact uniform_coefficients hp

#print axioms PolarJets.constants
end Helmholtz.Simple.Upper.Incoming.Boundary.Jets
end

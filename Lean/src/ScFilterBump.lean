import ScLowMultiplier

/-!
Lemma 4.7, lines 1140–1141. Nonnegative even cutoffs.
The same construction will supply a fixed annulus cutoff
for the two-frequency support in Lemma 4.8.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def plateau (β : Plane → ℝ) (a b : ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ (∀ ξ, 0 ≤ β ξ ∧ β ξ ≤ 1) ∧ (∀ ξ, β (-ξ) = β ξ) ∧
    (∀ ξ, ‖ξ‖ ≤ a → β ξ = 1) ∧ ∀ ξ, b ≤ ‖ξ‖ → β ξ = 0

theorem plateau_exists {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ β : Plane → ℝ, plateau β a b := by
  let p : ContDiffBump (0:Plane) := ⟨a,(a+b)/2,ha,by linarith⟩
  have h₁ (x : Plane) (h : ‖x‖ ≤ a) : p x = 1 := by
    apply p.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h
  have h₂ (x : Plane) (h : b ≤ ‖x‖) : p x = 0 := by
    by_contra hn
    have h' : x ∈ tsupport p := subset_closure hn
    rw [p.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at h'
    change ‖x‖ ≤ (a+b)/2 at h'
    linarith
  refine ⟨fun x ↦ (p x+p (-x))/2,?_,?_,?_,?_,?_⟩
  · exact (p.contDiff.add (p.contDiff.comp contDiff_id.neg)).div_const _
  · intro x
    constructor
    · exact div_nonneg (add_nonneg p.nonneg p.nonneg) (by norm_num)
    change (p x+p (-x))/2 ≤ 1
    linarith [show p x ≤ 1 from p.le_one,show p (-x) ≤ 1 from p.le_one]
  · intro x
    dsimp only
    rw [neg_neg,add_comm]
  · intro x hx
    dsimp only
    rw [h₁ x hx,h₁ (-x) (by simpa using hx)]
    norm_num
  intro x hx
  dsimp only
  rw [h₂ x hx,h₂ (-x) (by simpa using hx)]
  norm_num

theorem plateau_compact {a b : ℝ} {β : Plane → ℝ} (hb : plateau β a b) :
    HasCompactSupport β := by
  refine (isCompact_closedBall (0:Plane) b).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h ↦ hx (hb.2.2.2.2 x h.le))

theorem choose_filter {ε : ℝ} (he : 0 < ε) :
    ∃ (β θ : Plane → ℝ) (B : ℝ → Op) (P : Op),
      flatCut β ε ∧ plateau θ (3/2) 2 ∧
      Acts physicalFrame B (fun ξ ↦ (β ξ:ℂ)) ∧ (∀ h, ‖B h‖ ≤ 1) ∧
      spatial θ P ∧ ‖P‖ ≤ 1 := by
  obtain ⟨β,hb⟩ := plateau_exists he (show ε < 2*ε by linarith)
  obtain ⟨θ,ht⟩ := plateau_exists (by norm_num : (0:ℝ) < 3/2) (by norm_num : (3/2:ℝ) < 2)
  have hm : Measurable (fun ξ ↦ (β ξ:ℂ)) :=
    (Complex.continuous_ofReal.comp hb.1.continuous).measurable
  obtain ⟨B,hB,hn⟩ := scaled_exists physicalFrame hm zero_le_one (fun ξ ↦ by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb.2.1 ξ).1]
    exact (hb.2.1 ξ).2)
  obtain ⟨P,hp,hP⟩ := spatial_map ht.1.continuous.measurable zero_le_one
    (fun x ↦ (abs_of_nonneg (ht.2.1 x).1).le.trans (ht.2.1 x).2)
  exact ⟨β,θ,B,P,hb,ht,hB,hn,hP,hp⟩

#print axioms plateau_exists
#print axioms plateau_compact
#print axioms choose_filter

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

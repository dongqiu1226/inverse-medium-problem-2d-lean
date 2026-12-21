import TerminalLower
import FinishCrossGeometryTravel
import FinishCrossSharpTravel

/-! Appendix B.2, main.tex 2953–2968.
Use the proved local regularity of the affine disk. Compare all stationary
roots directly, including degree zero, under the same polynomial hypotheses.
-/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
set_option maxHeartbeats 2400000
namespace Helmholtz.Concentration.BTwo.Ge.BVP.TravelB8
open Helmholtz.P1Flow

variable {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}

theorem travel (hi : AllDegreeInput J m μ Φ) : TravelConclusion J μ Φ := by
  rcases Nat.eq_zero_or_pos J with rfl | hj
  · exact lemma_B_2_zero hi
  have ht : TravelInput J m μ Φ := ⟨hj,hi⟩
  exact travel_all (simple_of_affine affine_disk_direct) ht

/-- One threshold independent of endpoint separation. All stationary
corrections agree as polynomials, and the critical value for each is the
real Taylor jet of the intrinsic distance. The unconstrained sequence
entry a 0 is never used in correction J a. -/
theorem all_stationary_roots
    (hi : AllDegreeInput J m μ Φ) :
    ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioo 0 H, ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      let d := diskDistance (μ h) J z z'
      ContDiffAt ℝ J d 0 ∧ (∃ θ : ℝ, ‖z'-z‖ • direction θ = z'-z) ∧
      ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
        ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ a 1 j = 0) ∧
          ∀ b : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ b 1 j = 0) →
            correction J b = correction J a ∧
            ∀ j ≤ J, substituted (Φ h) J z z' θ b 0 j = (distanceCoeff d j : ℂ) := by
  obtain ⟨H,hH,ht⟩ := (travel hi).1
  obtain ⟨_,_,δ,_,hδ,hu⟩ := hi
  refine ⟨min H δ,lt_min hH hδ,?_⟩
  intro h hh z hz z' hz' hn
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
  obtain ⟨_,hφ,_,_⟩ := hu h ⟨hh.1,h₂⟩
  have hs := ht h ⟨hh.1,h₁⟩ z hz z' hz' hn
  obtain ⟨α,hα⟩ := chord_angle hn
  refine ⟨(hs α hα).1,⟨α,hα⟩,?_⟩
  intro θ hθ
  obtain ⟨_,a,ha,hc⟩ := hs θ hθ
  refine ⟨a,ha,?_⟩
  intro b hb
  have hL : (‖z'-z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.symm))
  have he := chord_second_derivative (φ := Φ h) hφ hz hz' hθ
  exact ⟨stationary_unique hL he hb ha,
    fun j hj => (critical_unique hL he hb ha j).trans (hc j hj)⟩

/-- At λ = 1 the bound is for the sum of the substituted complex phase
coefficients themselves. Only this estimate uses c₀. -/
theorem critical_at_one
    (hi : AllDegreeInput J m μ Φ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h ∈ Ioo 0 H, ∀ z ∈ K, ∀ z' ∈ K,
      c₀ ≤ ‖z'-z‖ → ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
      ∀ b : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ b 1 j = 0) →
        let s := ∑ j ∈ Finset.range (J+1), substituted (Φ h) J z z' θ b 0 j
        s.im = 0 ∧ ‖(diskDistance (μ h) J z z' 1 : ℂ) - s‖ ≤ C * h^(J+1) := by
  obtain ⟨δ,hδ,hu⟩ := all_stationary_roots hi
  obtain ⟨C,H,hC,hH,ht⟩ := (travel hi).2 c₀ hc₀
  refine ⟨C,min H δ,hC,lt_min hH hδ,?_⟩
  intro h hh z hz z' hz' hsep θ hθ b hb
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
  have hn : z ≠ z' := by
    intro eq
    rw [eq,sub_self,norm_zero] at hsep
    exact hc₀.not_ge hsep
  obtain ⟨_,_,roots⟩ := hu h ⟨hh.1,h₂⟩ z hz z' hz' hn
  obtain ⟨_,_,allRoots⟩ := roots θ hθ
  have he : (∑ j ∈ Finset.range (J+1), substituted (Φ h) J z z' θ b 0 j) =
      ((∑ j ∈ Finset.range (J+1), distanceCoeff (diskDistance (μ h) J z z') j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j hj =>
      (allRoots b hb).2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  dsimp only
  rw [he,Complex.ofReal_im,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨rfl,ht h ⟨hh.1,h₁⟩ z hz z' hz' hsep⟩


#print axioms travel
#print axioms all_stationary_roots
#print axioms critical_at_one

end Helmholtz.Concentration.BTwo.Ge.BVP.TravelB8
end

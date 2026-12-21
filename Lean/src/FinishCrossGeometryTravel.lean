import FinishB2Travel
import P1FiniteAreaExact
import Helmholtz.P1CriticalPath
import TravelUniform

/-!
Class C, Appendix B, main.tex 2844–2857 and 2949–2968. Explicit convergence for
the same nontrivial profile as in B.1, and the critical value for *any*
choice of stationary coefficients in B.2. The angle is real. No complex
extension of the angular function is needed.
-/
noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
set_option maxHeartbeats 2400000

namespace Helmholtz.Concentration.Lines

/-- The support in B.1 has strictly positive as well as finite area.
Both transforms in the witness are absolutely convergent. -/
theorem lemma_B_1_nontrivial (c : ℝ) (hc : 0 < c) (_ : c < 1/32)
    (r D : ℕ) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ), AreaWitness c r D q G ∧
      (∀ s : Plane, Integrable (fun x : ℝ => q !₂[x, s 1 + s 0 * x]) volume) ∧
      Integrable G volume ∧ (∃ s, lineIntegral q s ≠ 0) ∧
      0 < volume (tsupport (lineIntegral q)) := by
  let G := Poles.candidate c (2*D)
  let q := reconstructed (imagPart G)
  have hw : AreaWitness c r D q G := constructed_area hc hr hD
  have eq : lineIntegral q = fun s => (G s).im := funext hw.2.2.2.2.2.1
  have hG : Continuous G := hw.2.2.2.2.2.2.2.1.continuous
  have hf : Continuous (lineIntegral q) := by
    rw [eq]
    exact Complex.continuous_im.comp hG
  obtain ⟨⟨s,hs⟩,_⟩ := Poles.candidate_trace hc (2*D)
  have hn : lineIntegral q s ≠ 0 := by rw [eq]; exact hs
  have ho : IsOpen (Function.support (lineIntegral q)) :=
    isOpen_ne_fun hf continuous_const
  exact ⟨q,G,hw,line_absolute hw,candidate_integrable hc (by omega),⟨s,hn⟩,
    (ho.measure_pos volume ⟨s,hn⟩).trans_le (measure_mono (subset_tsupport _))⟩

#print axioms lemma_B_1_nontrivial
end Helmholtz.Concentration.Lines

namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Helmholtz.P1Flow

variable {J : ℕ} {m : ℝ} {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet}

/-- The coefficient that divides the triangular system comes from the
given real chord. This works for arbitrarily short nonzero chords. -/
theorem chord_second_derivative {φ : PhaseJet} {z z' : Plane} {θ : ℝ}
    (hφ : base_phase φ) (hz : z ∈ K) (hz' : z' ∈ K)
    (hθ : ‖z'-z‖ • direction θ = z'-z) :
    table φ z z' θ 0 2 = -(‖z'-z‖ : ℂ) := by
  have eq : (fun t : ℝ => φ 0 z' t - φ 0 z t) =
      fun t : ℝ => ((‖z'-z‖ * Real.cos (t-θ) : ℝ) : ℂ) := by
    funext t
    have h := chord_cosine z z' θ 1 t hθ
    rw [show chord z z' 1 = z' by simp [chord],one_mul] at h
    rw [hφ z' (K_sub_U hz') t,hφ z (K_sub_U hz) t,← Complex.ofReal_sub,h]
  rw [table,eq]
  exact (leading_derivatives ‖z'-z‖ θ).2

/-- One threshold independent of endpoint separation. All stationary
corrections agree as polynomials, and the critical value for each is the
real Taylor jet of the intrinsic distance. The unconstrained sequence
entry a 0 is never used in correction J a. -/
theorem lemma_B_2_all_roots (ho : PathOmega) (hd : SmoothInitialValue)
    (hi : TravelInput J m μ Φ) :
    ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioo 0 H, ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      let d := diskDistance (μ h) J z z'
      ContDiffAt ℝ J d 0 ∧ (∃ θ : ℝ, ‖z'-z‖ • direction θ = z'-z) ∧
      ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
        ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ a 1 j = 0) ∧
          ∀ b : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ b 1 j = 0) →
            correction J b = correction J a ∧
            ∀ j ≤ J, substituted (Φ h) J z z' θ b 0 j = (distanceCoeff d j : ℂ) := by
  obtain ⟨H,hH,ht⟩ := (lemma_B_2_from_calculus ho hd J m μ Φ hi).1
  obtain ⟨_,_,_,δ,_,hδ,hu⟩ := input_data hi
  refine ⟨min H δ,lt_min hH hδ,?_⟩
  intro h hh z hz z' hz' hn
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
  obtain ⟨_,_,hφ,_,_⟩ := hu h ⟨hh.1,h₂⟩
  have hs := ht h ⟨hh.1,h₁⟩ z hz z' hz' hn
  obtain ⟨α,hα⟩ := chord_angle hn
  refine ⟨(hs α hα).1,⟨α,hα⟩,?_⟩
  intro θ hθ
  obtain ⟨_,a,ha,hc⟩ := hs θ hθ
  refine ⟨a,ha,?_⟩
  intro b hb
  have hL : (‖z'-z‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn.symm))
  have he := chord_second_derivative hφ hz hz' hθ
  exact ⟨stationary_unique hL he hb ha,
    fun j hj => (critical_unique hL he hb ha j).trans (hc j hj)⟩

/-- At λ = 1 the bound is for the sum of the substituted complex phase
coefficients themselves. Only this estimate uses c₀. -/
theorem lemma_B_2_value_at_one (ho : PathOmega) (hd : SmoothInitialValue)
    (hi : TravelInput J m μ Φ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h ∈ Ioo 0 H, ∀ z ∈ K, ∀ z' ∈ K,
      c₀ ≤ ‖z'-z‖ → ∀ θ : ℝ, ‖z'-z‖ • direction θ = z'-z →
      ∀ b : ℕ → ℂ, (∀ j ≤ J, substituted (Φ h) J z z' θ b 1 j = 0) →
        let s := ∑ j ∈ Finset.range (J+1), substituted (Φ h) J z z' θ b 0 j
        s.im = 0 ∧ ‖(diskDistance (μ h) J z z' 1 : ℂ) - s‖ ≤ C * h^(J+1) := by
  obtain ⟨δ,hδ,hu⟩ := lemma_B_2_all_roots ho hd hi
  obtain ⟨C,H,hC,hH,ht⟩ := (lemma_B_2_from_calculus ho hd J m μ Φ hi).2 c₀ hc₀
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

#print axioms chord_second_derivative
#print axioms lemma_B_2_all_roots
#print axioms lemma_B_2_value_at_one
end Helmholtz.Concentration.BTwo.Ge.BVP
end

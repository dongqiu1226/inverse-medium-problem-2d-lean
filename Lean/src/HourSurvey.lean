import HourInterpolation
import HourUpper
import HourDSimple

noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Nontrapping Helmholtz.Simple.Upper Helmholtz.P1S5Flow Helmholtz.HourD
open Helmholtz.Data (Medium Forward energyError uniformError)
open Helmholtz.Interfaces (SimpleFamily)

theorem uniform_prior {l : ℕ} {β ε : ℝ} (hb : 0 < β) (hv : β ≤ 1)
    (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ a ∈ regular l β ε, ∀ b ∈ regular l β ε, Prior a b ((l:ℝ)+β) A := by
  let L := (2:ℝ)^(l+1) * Real.sqrt 3
  let J := (2:ℝ)^(l+1) * (turn⁻¹*2*Real.sqrt Real.pi)
  let T := 2*ε * cost l
  let P := supportCost * (2*ε)
  let U := 1+L+J+T+supportCost*T+P
  have hc := cost_nonneg l
  have hp := supportCost_pos
  have hL : 0 ≤ L := by unfold L; positivity
  have hJ : 0 ≤ J := by unfold J turn; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hST := mul_nonneg hp.le hT
  have hU : 0 < U := by unfold U; positivity
  refine ⟨priorPrice U,hU.trans_le (le_max_left _ _),?_⟩
  intro A hA a ha b hd
  have hy := weak_nonneg a b
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have h₂ := regular_energy_bound ha hd
  have hu : Prior a b ((l:ℝ)+β) (priorPrice U) := by
    apply prior_of_splits hm hU (h₂.trans (by change P ≤ U; unfold U; linarith))
    · intro R hr
      refine (low_prior hb hv he hr ha hd).trans ?_
      rw [mul_add U]
      apply add_le_add
      · unfold weakCost
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
          (show L ≤ U by unfold U; linarith) (by positivity))
        unfold L
        ring
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
          (show supportCost*T ≤ U by unfold U; linarith) (by positivity))
        unfold T
        ring
    · intro R hr
      have hr' := zero_lt_one.trans_le hr
      refine (taylorcut hb hv he hr' ha hd).trans ?_
      rw [mul_add U]
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left (mass_energy a b hr') (by positivity)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (show J ≤ U by unfold U; linarith) (by positivity)
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
          (show T ≤ U by unfold U; linarith) (by positivity))
        unfold T
        ring
  exact ⟨hu.bound.trans hA,hu.weak.trans (mul_le_mul_of_nonneg_right hA hy),
    hu.strong.trans (mul_le_mul_of_nonneg_right hA (by positivity)),fun R hr =>
      (hu.low R hr).trans (mul_le_mul_of_nonneg_right hA (by positivity))⟩

/-- Unresolved optical inputs, separated from the prior interpolation.
    The choice of aperture and the maps may depend on the class. -/
def SurveyData (S : Set Medium) (F : Forward) (m : ℝ) : Prop :=
  ∀ A₀ : ℝ, 0 < A₀ → ∃ (s : Survey) (o : Observation) (k₀ A : ℝ), A₀ ≤ A ∧
    s.Valid S ∧ o.Sound s S F m k₀ ∧
    ∀ a ∈ S, ∃ p : RayMaps s A, p.Estimates ∧ ∀ b ∈ S,
      p.OnPair a b m ∧
      ∀ k : ℝ, 1 ≤ k → k₀ ≤ k → GreenBounds s o a b k (Data.mismatch F a b k) A

variable {S : Set Medium} {F : Forward} {l : ℕ} {β ε : ℝ} {H : Radial.Profile}

theorem survey_geometry (hb : 0 < β) (hv : β ≤ 1)
    (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β) (hS : S ⊆ regular l β ε)
    (h : SurveyData S F ((l:ℝ)+β)) : ∃ p : Parameters ((l:ℝ)+β), Geometric S F _ p := by
  obtain ⟨A₀,h₀,hpr⟩ := uniform_prior hb hv he hm
  obtain ⟨s,o,k₀,A,hA,hV,hO,hP⟩ := h A₀ h₀
  apply Upper.geometric hm (by positivity : 0 ≤ 2*ε)
    (fun _ hu _ hw => regular_uniform_bound (hS hu) (hS hw))
  refine ⟨s,o,k₀,A,h₀.trans_le hA,hV,hO,?_⟩
  intro a ha
  obtain ⟨p,hp,hq⟩ := hP a ha
  exact ⟨p,hp,fun b hb' => ⟨hpr A hA a (hS ha) b (hS hb'),hq b hb'⟩⟩

theorem simple_upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε)
    (hm : 5 ≤ (l:ℝ)+β) (hS : S ⊆ regular l β ε) (hs : SimpleFamily S)
    (o : OpticalFacts) (c : ClassicalFacts H) (f : Acoustic.ForwardProblem S F)
    (h : SurveyData S F ((l:ℝ)+β)) : UpperRates S F ((l:ℝ)+β) := by
  obtain ⟨p,hp⟩ := survey_geometry hb hv he hm hS h
  exact upper_from_geometric rfl hb hv he hS hp c (geometry_simple o hs) f

end Helmholtz.Simple.Diff
end

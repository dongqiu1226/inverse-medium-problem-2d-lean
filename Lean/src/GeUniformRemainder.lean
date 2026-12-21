import GeScaleTaylor

/-!
Appendix B.2, lines 2965 and 2989–3001. Classification C.
All finite-order absorption tests are met by one positive threshold.
The dependence on c₀ enters only in rootCost. The endpoints never
enter the constants.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def travelCost (J : ℕ) (C c : ℝ) :=
  ((J+1).factorial:ℝ) * rootCost c (energyCost (J+1) C) (J+1)

theorem energyCost_nonneg (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ energyCost N C := by
  have h := hC.trans (rowCost_lower N (by norm_num : (0:ℝ) ≤ 2) hC N)
  unfold energyCost speedCost productCost
  positivity

theorem travelCost_pos (J : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    0 < travelCost J C c :=
  mul_pos (by positivity) (rootCost_pos hc (energyCost_nonneg _ hC) _)

theorem one_radius (a : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ h ∈ Ioo 0 η, a*h < 1 := by
  refine ⟨1/(|a|+1),by positivity,?_⟩
  intro h hh
  have h₁ := (lt_div_iff₀ (by positivity : 0 < |a|+1)).mp hh.2
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self a) hh.1.le
  nlinarith [hh.1]

theorem variation_radius (C : ℝ) (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ h ∈ Ioo 0 η, ∀ j ≤ n, variationCost j 2 C*h < 1 := by
  induction n with
  | zero =>
    obtain ⟨η,hη,H⟩ := one_radius (variationCost 0 2 C)
    refine ⟨η,hη,?_⟩
    intro h hh j hj
    rw [show j = 0 by omega]
    exact H _ hh
  | succ k ih =>
    obtain ⟨η,hη,H⟩ := ih
    obtain ⟨ε,hε,G⟩ := one_radius (variationCost (k+1) 2 C)
    refine ⟨min η ε,lt_min hη hε,?_⟩
    intro h hh j hj
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
    rcases eq_or_lt_of_le hj with he|he
    · subst j
      exact G _ ⟨hh.1,h₂⟩
    · exact H _ ⟨hh.1,h₁⟩ j (by omega)

variable {J : ℕ} {μ : MetricJet} {z z' : Plane} {C c h m : ℝ}
  {x p : Trajectory} {g : Multiplier}

theorem scaled_last (hr : RayFamily (J+2) (scaledMetric μ J h) z z' x p g)
    (hm : MetricSmooth J μ) (hb : smallRows J (scaledMetric μ J h) C h)
    (hf : NearFlat (1/2) (scaledMetric μ J h))
    (hz : z ∈ K) (hz' : z' ∈ K) (hc : 0 < c) (hl : c ≤ ‖z'-z‖)
    (hC : 0 ≤ C) (hh : h ∈ Ioo 0 1)
    (hK : ∀ j ≤ J+1, variationCost j 2 C * h < 1)
    {s : ℝ} (hs : s ∈ Window) :
    |rc (travel (scaledMetric μ J h) z z') s (J+1)| ≤
      rootCost c (energyCost (J+1) C) (J+1) := by
  have hne : z ≠ z' := by
    intro he
    rw [he,sub_self,norm_zero] at hl
    exact hc.not_ge hl
  have hd := hr.smooth (scaled_window hm h) hz hs
  have hsq := energy_bound hr hm hb hf hz hz' hne hs hC hh hK
  obtain ⟨h₀,h₁⟩ := travel_pinched hm hf hs hz hz' hne
  exact root_bound hd hsq hc (by linarith) h₁ le_rfl _ le_rfl

theorem uniform_remainder (bSimple : SimpleEndpoint) (J : ℕ)
    (hm : 5 ≤ m) (hC : 0 < C) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ h ∈ Ioo 0 η, ∀ μ : MetricJet,
      MetricSmooth J μ → scaledBound J μ C h m → ∀ z ∈ K, ∀ z' ∈ K, c ≤ ‖z'-z‖ →
        let d := diskDistance μ J z z'
        |d 1 - ∑ j ∈ Finset.range (J+1),distanceCoeff d j| ≤ travelCost J C c*h^(J+1) := by
  obtain ⟨η,hη,hm₀,H⟩ := uniform_endpoints bSimple hC hm J
  obtain ⟨ε,hε,G⟩ := variation_radius C (J+1)
  refine ⟨min η ε,lt_min hη hε,?_⟩
  intro h hh μ hm₁ hμ z hz z' hz' hl
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
  have hh₁ : h ∈ Ioo (0:ℝ) 1 := ⟨hh.1,h₁.trans_le hm₀⟩
  have hne : z ≠ z' := by
    intro he
    rw [he,sub_self,norm_zero] at hl
    exact hc.not_ge hl
  obtain ⟨hf,H₁⟩ := H h ⟨hh.1,h₁⟩ μ hm₁ hμ
  obtain ⟨x,p,g,hr⟩ := H₁ z hz z' hz' hne
  have hb := scaled_rows hm₁ hμ hm hC hh₁
  have hsub : Icc 0 h ⊆ Window :=
    fun _ hs ↦ ⟨lt_of_lt_of_le (by norm_num) hs.1,hs.2.trans_lt hh₁.2⟩
  exact scale_error hh.1 (rootCost_pos hc (energyCost_nonneg _ hC.le) _).le
    (fun _ hs ↦ hr.smooth (scaled_window hm₁ h) hz (hsub hs))
    (fun _ hs ↦ scaled_last hr hm₁ hb hf hz hz' hc hl hC.le hh₁
      (G _ ⟨hh.1,h₂⟩) (hsub hs))

#print axioms energyCost_nonneg
#print axioms travelCost_pos
#print axioms one_radius
#print axioms variation_radius
#print axioms scaled_last
#print axioms uniform_remainder
end Helmholtz.Concentration.BTwo.Ge
end

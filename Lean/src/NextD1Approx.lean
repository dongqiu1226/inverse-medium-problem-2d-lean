import NextD1Closure
import NextB1Complete
import NextB3Fixed

/-! Uniform convergence on each fixed band suffices. Neither convergence
on the whole half-line nor a rate uniform in K is used here. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Set Filter MeasureTheory
open scoped Topology
variable {S U : Set Medium} {F G : Forward} {K : ℝ}

theorem mean_difference {f g : ℝ → ℝ} {r : ℝ}
    (hk : 0 < K) (hf : IntegrableOn f (Data.band K)) (hg : IntegrableOn g (Data.band K))
    (hr : ∀ k ∈ Data.band K, |f k - g k| ≤ r) : |mean f K - mean g K| ≤ r := by
  have sub (u v : ℝ → ℝ) (hu : IntegrableOn u (Data.band K))
      (hv : IntegrableOn v (Data.band K)) (h : ∀ k ∈ Data.band K, u k-v k ≤ r) :
      mean u K - mean v K ≤ r := by
    have ha := Data.mean_le hk (hu.sub hv) h
    unfold Data.mean at *
    rw [← mul_sub,← integral_sub hu hv]
    exact ha
  apply abs_sub_le_iff.mpr
  exact ⟨sub f g hf hg (fun k h => (le_abs_self _).trans (hr k h)),
    sub g f hg hf (fun k h => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hr k h))⟩

def UniformApproximation (S U : Set Medium) (F G : Forward) : Prop :=
  ∀ K : ℝ, 2 ≤ K → ∀ a ∈ S, ∃ u : ℕ → Medium, ∃ r : ℕ → ℝ,
    (∀ i, u i ∈ U) ∧ Tendsto (fun i => (u i).l2) atTop (𝓝 a.l2) ∧
    Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf) ∧
    ContinuousOn (F a) (Data.band K) ∧ (∀ i, ContinuousOn (G (u i)) (Data.band K)) ∧
    Tendsto r atTop (𝓝 0) ∧ ∀ i, ∀ k ∈ Data.band K, ‖G (u i) k - F a k‖ ≤ r i

theorem UniformApproximation.band (h : UniformApproximation S U F G) :
    BandApproximation S U F G := by
  intro K hK a ha b hb
  obtain ⟨u,r,hu,hu₂,hu₀,hf,hg,hr,he⟩ := h K hK a ha
  obtain ⟨v,t,hv,hv₂,hv₀,hf',hg',ht,he'⟩ := h K hK b hb
  have hp : Tendsto (fun i => r i + t i) atTop (𝓝 0) := by simpa using hr.add ht
  have hx (i : ℕ) (k : ℝ) (hk : k ∈ Data.band K) :
      |mismatch G (u i) (v i) k - mismatch F a b k| ≤ r i + t i := by
    unfold mismatch
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (he i k hk) (he' i k hk))
  refine ⟨u,v,hu,hv,(hu₂.sub hv₂).norm,(hu₀.sub hv₀).norm,?_,?_⟩
  · intro k hk
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun i => norm_nonneg _)
      (fun i => by rw [Real.norm_eq_abs]; exact hx i k hk) hp)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun i => norm_nonneg _) ?_ hp
  intro i
  rw [Real.norm_eq_abs]
  exact mean_difference (by linarith : 0 < K)
    (((hg i).sub (hg' i)).norm.integrableOn_compact isCompact_Icc)
    ((hf.sub hf').norm.integrableOn_compact isCompact_Icc) (hx i)
end Helmholtz.Simple.Diff

namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data Helmholtz.HourD Boundary Set
open Helmholtz.Paper.WKB (TwoOrders)

theorem simple_upper_limit {S U : Set Medium} {F G : Forward} {l : ℕ} {β ε : ℝ}
    {Y : Radial.Profile} (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε)
    (hm : 5 ≤ (l:ℝ)+β) (hU : U ⊆ Diff.regular l β ε)
    (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (h₂ : TwoOrders Y) (fo : OpticalFormulas Y) (f : Acoustic.ForwardProblem U G)
    (hn : NormalVariationFormula) (g : U.Nonempty → Nonempty (RawGeometry U ((l:ℝ)+β)))
    (h : Diff.UniformApproximation S U F G) : Diff.UpperRates S F ((l:ℝ)+β) := by
  refine Diff.UpperRates.of_approximation (simple_upper hb hv he hm hU o c hj h₂ fo f ?_) hm h.band
  intro hu
  obtain ⟨d⟩ := g hu
  exact d.disk hu fo hn

#print axioms simple_upper_limit
end Helmholtz.Simple.Upper.Incoming
end

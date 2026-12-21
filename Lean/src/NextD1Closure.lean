import NextD1Simple

/-! main.tex 1442–1444. Transfer both bounds, with a single constant,
from one simultaneous regularization family. The test at equality
of the mean is retained by varying the error budget along the sequence. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Set Filter
open scoped Topology
variable {S U : Set Medium} {F G : Forward} {m K δ : ℝ}

theorem cutoff_limit {t : ℕ → ℝ} (hk : 0 < K) (hd : 0 < δ)
    (ht : Tendsto t atTop (𝓝 δ)) :
    Tendsto (fun i => effectiveRadius K (t i)) atTop (𝓝 (effectiveRadius K δ)) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hb : 0 ≤ errorBudget δ := Real.log_nonneg (by
    exact he.trans (le_add_of_nonneg_right (by positivity)))
  have h₁ : Tendsto (fun i => errorBudget (t i)) atTop (𝓝 (errorBudget δ)) :=
    (Real.continuousAt_log (show Real.exp 1 + 1/δ ≠ 0 by positivity)).tendsto.comp
      (tendsto_const_nhds.add (tendsto_const_nhds.div ht hd.ne'))
  have h₂ : Tendsto (fun i => logScale K (errorBudget (t i))) atTop
      (𝓝 (logScale K (errorBudget δ))) :=
    (Real.continuousAt_log (show Real.exp 1 + errorBudget δ/K ≠ 0 by positivity)).tendsto.comp
      (tendsto_const_nhds.add (h₁.div_const K))
  exact tendsto_const_nhds.add (h₁.div h₂ (zero_lt_one.trans_le (logScale_one hk hb)).ne')

theorem limit_rates {a b t r : ℕ → ℝ} {x y u v C : ℝ}
    (hm : 5 ≤ m) (hv : 0 < v)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝 u)) (hr : Tendsto r atTop (𝓝 v))
    (h : ∀ i, a i ≤ C * psi2 m K (t i) (r i) ∧ b i ≤ C * psiInf m K (t i) (r i)) :
    x ≤ C * psi2 m K u v ∧ y ≤ C * psiInf m K u v := by
  have hp : 0 < m := by linarith
  have tail := hr.rpow_const (Or.inl hv.ne' : v ≠ 0 ∨ 0 ≤ -m)
  constructor
  · refine le_of_tendsto_of_tendsto ha ?_ (Eventually.of_forall fun i => (h i).1)
    exact (((ht.div_const K).rpow_const (Or.inr (by positivity : 0 ≤ m/(m+1/2)))).add
      (ht.rpow_const (Or.inr (by positivity : 0 ≤ m+1/2))) |>.add tail).const_mul C
  · refine le_of_tendsto_of_tendsto hb ?_ (Eventually.of_forall fun i => (h i).2)
    exact (((ht.div_const K).rpow_const (Or.inr (by positivity : 0 ≤ m/(m+3/2)))).add
      (ht.rpow_const (Or.inr hp.le)) |>.add tail).const_mul C

def BandApproximation (S U : Set Medium) (F G : Forward) : Prop :=
  ∀ K : ℝ, 2 ≤ K → ∀ a ∈ S, ∀ b ∈ S, ∃ u v : ℕ → Medium,
    (∀ i, u i ∈ U) ∧ (∀ i, v i ∈ U) ∧
    Tendsto (fun i => energyError (u i) (v i)) atTop (𝓝 (energyError a b)) ∧
    Tendsto (fun i => uniformError (u i) (v i)) atTop (𝓝 (uniformError a b)) ∧
    (∀ k ∈ Data.band K, Tendsto (fun i => mismatch G (u i) (v i) k) atTop
      (𝓝 (mismatch F a b k))) ∧
    Tendsto (fun i => mean (mismatch G (u i) (v i)) K) atTop (𝓝 (mean (mismatch F a b) K))

theorem UpperRates.of_approximation (h : UpperRates U G m) (hm : 5 ≤ m)
    (p : BandApproximation S U F G) : UpperRates S F m := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro K hK a ha b hb
  have hk : 0 < K := by linarith
  obtain ⟨u,v,hu,hv,hx,hy,ht,hr⟩ := p K hK a ha b hb
  have q := fun i => h K hK (u i) (hu i) (v i) (hv i)
  constructor
  · intro k hk'
    exact limit_rates hm hk hx hy (ht k hk') tendsto_const_nhds (fun i => (q i).1 k hk')
  intro δ hd hd'
  let z := mean (mismatch F a b) K
  let t := fun i => δ + |mean (mismatch G (u i) (v i)) K - z|
  have tt : Tendsto t atTop (𝓝 δ) := by
    simpa only [z,sub_self,abs_zero,add_zero] using!
      ((hr.sub_const z).abs.const_add δ : Tendsto t atTop (𝓝 (δ+|z-z|)))
  apply limit_rates hm (hk.trans_le (radius_budget hk hd).1) hx hy tt (cutoff_limit hk hd tt)
  intro i
  apply (q i).2 (t i) (by unfold t; positivity)
  change z ≤ δ at hd'
  change mean (mismatch G (u i) (v i)) K ≤ δ + |mean (mismatch G (u i) (v i)) K - z|
  linarith [le_abs_self (mean (mismatch G (u i) (v i)) K - z)]

#print axioms UpperRates.of_approximation
end Helmholtz.Simple.Diff
end

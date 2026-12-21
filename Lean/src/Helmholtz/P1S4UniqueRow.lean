import Helmholtz.P1S4Family

/-! Lemma 4.4, C. The normalized physical row is independent
of the choice of continuous representative. Its output support
is contained in the projection of the support of b. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mean
open scoped Real
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {h : ℝ} {J : Op} {K V : Single} {χ : ℝ → ℝ}

theorem test_zero {f : Plane → ℂ} (hc : Continuous f)
    (hf : ∀ u : State, Integrable (fun y => f y*u y) ∧ (∫ y, f y*u y) = 0) (y : Plane) :
    f y = 0 := by
  have hr : Represents (0:Op) (fun q => f q.2) := by
    intro u _
    filter_upwards with x
    exact ⟨(hf u).1,by simp [(hf u).2]⟩
  have he := sample_limit (hc.comp continuous_snd) hr (0,y)
  have hz : Tendsto (sample (0:Op) (0,y)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [show sample (0:Op) (0,y) = fun _ => (0:ℂ) by funext r; simp [sample,pair]]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique he hz

theorem ContinuousThree.row (hc : ContinuousThree K) (p : Plane) (t : ℝ) :
    Continuous (fun y => K p y t) :=
  hc.comp (show Continuous (fun y : Plane => ((p,y),t)) by fun_prop)

theorem Decodes.unique (hk : Decodes b χ J h K) (hv : Decodes b χ J h V)
    (hc : ContinuousThree K) (hd : ContinuousThree V) : K = V := by
  funext p y t
  apply sub_eq_zero.mp
  refine test_zero ((hc.row p t).sub (hd.row p t)) ?_ y
  intro u
  have h₁ := hk p t u
  have h₂ := hv p t u
  change Integrable (fun z => (K p z t - V p z t)*u z) ∧
    (∫ z, (K p z t - V p z t)*u z) = 0
  simp only [sub_mul]
  refine ⟨h₁.1.sub h₂.1,?_⟩
  rw [integral_sub h₁.1 h₂.1,h₁.2,h₂.2,sub_self]

theorem Decodes.support (hk : Decodes b χ J h K) (hc : ContinuousThree K)
    {p : Plane} (hp : p ∉ Prod.fst '' tsupport (Function.uncurry b)) (y : Plane) (t : ℝ) :
    K p y t = 0 := by
  have hz (ξ) : b p ξ = 0 := by
    by_contra hn
    exact hp ⟨(p,ξ),subset_tsupport (Function.uncurry b) hn,rfl⟩
  refine test_zero (hc.row p t) ?_ y
  intro u
  exact ⟨(hk p t u).1,(hk p t u).2.trans (by simp [series,P1S4Rows.value,lift,hz])⟩

#print axioms test_zero
#print axioms ContinuousThree.row
#print axioms Decodes.unique
#print axioms Decodes.support
end Helmholtz.P1S4Actual
end

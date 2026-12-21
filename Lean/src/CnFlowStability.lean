import CnExactDefect

/-!
Lemma 2.1, first sentence. The initial data and metrics may vary simultaneously. Convergence of the metrics is in C¹ alone. There is no uniform Lipschitz or Sobolev assumption on the approximating sequence.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

variable {m : Fn} {C : ℝ}

theorem bad_indices {Good Goal : ℕ → Prop} (hg : ∀ᶠ i in atTop, Good i)
    (hh : ¬ ∀ᶠ i in atTop, Goal i) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ i, Good (σ i) ∧ ¬ Goal (σ i) := by
  have he (n : ℕ) : ∃ i, n ≤ i ∧ Good i ∧ ¬ Goal i := by
    by_contra hx
    apply hh
    filter_upwards [eventually_ge_atTop n,hg] with i hi hgi
    exact Classical.byContradiction (fun h ↦ hx ⟨i,hi,hgi,h⟩)
  choose σ hσ using he
  exact ⟨σ,tendsto_atTop_mono (fun i ↦ (hσ i).1) tendsto_id,fun i ↦ (hσ i).2⟩

theorem actual.eq_of_initial (hu : AllUnique m) {x y : ℝ → State}
    (hx : actual m x) (hy : actual m y) (h₀ : x 0 = y 0) : x = y := by
  funext t
  obtain ⟨h₁,h₂⟩ := hu _ _ _ _ hx hy (congrArg Prod.fst h₀) (congrArg Prod.snd h₀) t
  exact Prod.ext h₁ h₂

theorem stability (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hu : AllUnique m)
    {z : ℝ → State} (hz : actual m z) {M : ℕ → Fn} (hM : convergesC1 M m)
    (hD : ∀ i, ContDiff ℝ 1 (M i)) {Z : ℕ → ℝ → State}
    (hZ : ∀ i, actual (M i) (Z i)) (h₀ : Tendsto (fun i ↦ Z i 0) atTop (𝓝 (z 0))) :
    UniformTime Z z := by
  let e := fun i ↦ level (M i) (Z i 0)
  let E := |level m (z 0)|+1
  let B := ‖z 0‖+1
  have he := level_continuous hm hd.continuous hM h₀
  have he' : ∀ᶠ i in atTop, |e i| < E := he.abs.eventually (Iio_mem_nhds
    (by unfold E; linarith))
  have hb' : ∀ᶠ i in atTop, ‖Z i 0‖ < B := h₀.norm.eventually (Iio_mem_nhds
    (by unfold B; linarith))
  have hg := (hm.eventually hM).and (hb'.and he')
  intro R hR ε hε
  by_contra hh
  obtain ⟨σ,hσ,hs⟩ := bad_indices hg hh
  have hb : 0 < B := by unfold B; positivity
  have hE : 0 < E := by unfold E; positivity
  have hm' : ∀ i, Bounds (M (σ i)) (2*C) := fun i ↦ (hs i).1.1
  have hM' : convergesC1 (fun i ↦ M (σ i)) m :=
    fun δ hδ ↦ hσ.eventually (hM δ hδ)
  have ha := exact_defect hm' (fun i ↦ hD (σ i)) (fun i ↦ hZ (σ i)) hb hE
    (fun i ↦ (hs i).1.2.1.le) (fun i ↦ (hs i).1.2.2.le)
  obtain ⟨τ,w,hτ,_,hw,_,hsol⟩ := ha.subsolution hm hd hM' (he.comp hσ)
    (fun i ↦ level_shell (hm' i) _)
  have hw' : w 0 = z 0 :=
    tendsto_nhds_unique (hw.evaluate 0) ((h₀.comp hσ).comp hτ.tendsto_atTop)
  have hzw : w = z := actual.eq_of_initial hu hsol hz hw'
  subst w
  obtain ⟨i,hi⟩ := (hw R hR ε hε).exists
  exact (hs (τ i)).2 hi

def CompleteFlow (m : Fn) : Prop :=
  (∀ x p : Plane, ∃ z : ℝ → State, z 0 = (x,p) ∧ actual m z) ∧
  AllUnique m ∧
  ∀ z : ℝ → State, actual m z →
    ∀ M : ℕ → Fn, convergesC1 M m → (∀ i, ContDiff ℝ 1 (M i)) →
      ∀ Z : ℕ → ℝ → State, (∀ i, actual (M i) (Z i)) →
        Tendsto (fun i ↦ Z i 0) atTop (𝓝 (z 0)) → UniformTime Z z

theorem complete_flow (hP : LinearPeano) (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (hu : UniqueArc m) : CompleteFlow m := by
  have h := all_unique hm hd hu
  refine ⟨?_,h,fun z hz M hM hD Z hZ h₀ ↦ stability hm hd h hz hM hD hZ h₀⟩
  intro x p
  obtain ⟨X,P,hx,hp,hs⟩ := global_exists hP hm hd x p
  exact ⟨fun t ↦ (X t,P t),Prod.ext hx hp,hs⟩

theorem flow_C11 (hP : LinearPeano) (hm : Coefficient m C) : CompleteFlow m :=
  complete_flow hP (of_coefficient hm) (classical_contdiff hm) (classical_unit_unique hm)

theorem flow_Hfive (hPeano : LinearPeano) (hi : Inversion) (hP : Plancherel)
    (hS : PartialSchwartz) (hd : Differentiation) (hc : Convolution)
    (hD : SmoothDerivative) (hE : Embedding) (hC : Composition)
    {ρ : Fn} {R M : ℝ} (hρ : Bump ρ) (hm : Bounds m C) (hcm : Continuous m)
    (hf : flatOutside m R) (h₅ : Hfive (contrast m) M) : CompleteFlow m := by
  obtain ⟨h₁,h₂⟩ := admits_of_sobolev hi hP hS hd hc hD hE hC hρ hcm hm.pos hf h₅
  exact complete_flow hPeano hm h₁ (unit_unique hm h₁ h₂)

#print axioms bad_indices
#print axioms actual.eq_of_initial
#print axioms stability
#print axioms complete_flow
#print axioms flow_C11
#print axioms flow_Hfive

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

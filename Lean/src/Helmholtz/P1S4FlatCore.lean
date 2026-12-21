import Helmholtz.P1S4ShortActual

/-! Lemma 4.4, C. For each positive spatially constant
coefficient, identify the actual canonical propagator row
pointwise with the oscillatory integral at every time. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus
open Helmholtz.P1S4Profile Helmholtz.P1S4Wave
open scoped Real ComplexConjugate ContDiff
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {b : Symbol} {χ : ℝ → ℝ} {h a : ℝ}

theorem core_of_rep {K : Single} (hc : ContinuousThree K)
    (hd : Decodes b χ (resolvent (m h) h) h K) :
    core m b χ h = K := by
  have H : ∃ V : Single, ContinuousThree V ∧ Decodes b χ (resolvent (m h) h) h V :=
    ⟨K,hc,hd⟩
  rw [core,dif_pos H]
  exact H.choose_spec.2.unique hd H.choose_spec.1 hc

theorem flat_core (hp : 0 < a) (he : m h = fun _ => a) (hh : 0 < h)
    (hb : Pure b) (H : Profile χ) (p y : Plane) (t : ℝ) :
    core m b χ h p y t = lead b χ a p (h⁻¹ • (p-y)) t := by
  obtain ⟨_,_,hr⟩ := budget hb.smooth hb.compact
  obtain ⟨q,g,hg⟩ := H.clock
  obtain ⟨_,_,h₁⟩ := smooth_bound g
  obtain ⟨L⟩ := exists_model (m:=fun _ => a) h hp hp continuous_const (fun _ => ⟨le_rfl,le_rfl⟩)
  obtain ⟨F,hF,hf,_⟩ := solution hr hh hg L (h₁ _)
  let K := fun p y t => (h:ℂ)^2 * conj (F p y t)
  have hc : ContinuousThree K := continuous_const.mul (continuous_star.comp hF)
  have hd : Decodes b χ (resolvent (m h) h) h K := by
    rw [he,L.realizes]
    exact decodes hr hh hf
  rw [core_of_rep hc hd]
  obtain ⟨G,hG,h₂,h₃⟩ := frozen hr hh H L p t
  have heq := (Continuous.ae_eq_iff_eq volume (hF.row p t) hG).mp ((hf p t).symm.trans h₂)
  change (h:ℂ)^2 * conj (F p y t) = _
  rw [congrFun heq y,h₃ y]

theorem flat_smoothing (ha : 0 < a) : Smoothing (fun _ _ => a) := by
  refine ⟨⟨a,a,ha,ha,Eventually.of_forall (fun _ => ⟨contDiff_const,
    fun _ => ⟨le_rfl,le_rfl⟩⟩)⟩,?_,?_⟩
  · intro α hα hα'
    refine ⟨1,zero_lt_one,Eventually.of_forall fun _ x y => ?_⟩
    simp only [fderiv_const_apply,sub_zero,norm_zero]
    positivity
  intro j hj
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh x
  have hp : 0 < h := hh
  rw [iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,norm_zero]
  positivity

#print axioms core_of_rep
#print axioms flat_core
#print axioms flat_smoothing
end Helmholtz.P1S4Actual
end

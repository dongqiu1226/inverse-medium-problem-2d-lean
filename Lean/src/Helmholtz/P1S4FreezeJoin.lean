import Helmholtz.P1S4ActualRow
import Helmholtz.P1S4FrozenLead

/-! Lemma 4.4, C. Freeze one physical cutoff propagator at
its observation point. All estimates are simultaneous in time,
including the polynomial growth bound on the difference. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus
open Helmholtz.P1S4Profile Helmholtz.P1S4Wave
open scoped Real ComplexConjugate ContDiff
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol}

theorem derivative (hs : Smoothing m) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p x,
      |m h x-m h p| ≤ E*‖x-p‖ := by
  obtain ⟨E,hE,he⟩ := hs.2.2 1 le_rfl
  obtain ⟨_,_,_,_,hl⟩ := hs.1
  refine ⟨E,hE,?_⟩
  filter_upwards [he,hl] with h hh hm p x
  have hd (z) : ‖fderiv ℝ (m h) z‖ ≤ E := by
    simpa [norm_iteratedFDeriv_one] using hh z
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hm.1.differentiable (by simp) z) (fun z _ => hd z) (mem_univ p) (mem_univ x)

theorem tau_bound (t : ℝ) : (1+‖tau t‖)^2 ≤ (1+2*π)^2 * (1+‖t‖)^2 := by
  rw [← mul_pow,tau,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos,norm_nonneg t]) _

theorem one (hs : Smoothing m) (H : Profile χ)
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hk : HasCompactSupport (Function.uncurry b)) :
    ∃ U Z : ℝ, 0 < U ∧ 0 < Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ K : Single, ContinuousThree K ∧ Decodes b χ (resolvent (m h) h) h K ∧
        (∀ p y t, ‖K p y t‖ ≤ U) ∧
        ∀ p y t, ‖K p y t - lead b χ (m h p) p (h⁻¹ • (p-y)) t‖ ≤ Z*h*(1+‖t‖)^2 := by
  obtain ⟨A,R,hr⟩ := budget hb hk
  obtain ⟨q,g,hg⟩ := H.clock
  obtain ⟨B,hB,h₁⟩ := smooth_bound g
  obtain ⟨c,C,hc,hC,hm⟩ := hs.1
  obtain ⟨E,hE,he⟩ := derivative hs
  have hR := hr.radius
  obtain ⟨Z,hZ,h₂⟩ := P1S4FreeAction.uniform_freezing H hc C
    (show 0 < 2*π*R by positivity) hr.pos.le hE.le
  refine ⟨1+|rowCost c C A R B|,Z*(1+2*π)^2,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hm,he] with h hh h₃ h₄
  have hp : 0 < h := hh
  obtain ⟨L⟩ := exists_model h hc hC h₃.1.continuous h₃.2
  obtain ⟨F,hF,hf,hbound⟩ := solution hr hp hg L (h₁ _)
  rw [L.realizes]
  refine ⟨fun p y t => (h:ℂ)^2 * conj (F p y t),?_,decodes hr hp hf,?_,?_⟩
  · unfold ContinuousThree at *
    exact continuous_const.mul (continuous_star.comp hF)
  · intro p y t
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,RCLike.norm_conj]
    exact (hbound p y t).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  intro p y t
  obtain ⟨N⟩ := exists_model (m:=fun _ => m h p) h hc hC continuous_const (fun _ => h₃.2 p)
  obtain ⟨G,hG,h₅,h₆⟩ := frozen hr hp H N p t
  have hf' : Continuous (fun y => F p y t) :=
    hF.comp (show Continuous (fun y : Plane => ((p,y),t)) by fun_prop)
  have h₇ := h₂ L N hp (packet_scaled hr hp p) (h₄ p) (tau t) hf' hG (hf p _) h₅ y
  rw [← h₆ y,← mul_sub,← map_sub,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hp.le,RCLike.norm_conj]
  exact h₇.trans ((mul_le_mul_of_nonneg_left (tau_bound t) (by positivity)).trans_eq (by ring))

#print axioms derivative
#print axioms tau_bound
#print axioms one
end Helmholtz.P1S4Actual
end

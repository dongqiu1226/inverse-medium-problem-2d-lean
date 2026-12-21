import Helmholtz.P1S4PacketRow
import Helmholtz.P1S4FrozenAction

/-! Lemma 4.4, C. Identify a continuous adjoint solution with
the normalized row of the physical cutoff propagator. The test
identity holds at every output point for every L² input. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus
open scoped Real ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {A R h : ℝ} {χ : ℝ → ℝ}

abbrev Single := Plane → Plane → ℝ → ℂ

def Decodes (b : Symbol) (χ : ℝ → ℝ) (J : Op) (h : ℝ) (K : Single) : Prop :=
  ∀ (p : Plane) (t : ℝ) (u : State), Integrable (fun y => K p y t * u y) ∧
    (∫ y, K p y t * u y) =
      (h:ℂ)^2 * series (lift b) h (propagator J χ h (h*tau t) u) p

theorem adjoint (J : Op) (χ : ℝ → ℝ) (h s : ℝ) :
    (propagator J χ h (h*s))† = propagator J χ h (-h*s) := by
  rw [← star_eq_adjoint,propagator,propagator,← cfc_star]
  refine cfc_congr fun z _ => ?_
  change conj (time χ h (h*s) z) = _
  rw [time,time,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,mul_neg _ Complex.I,← neg_mul _ Complex.I,
    ← Complex.ofReal_neg]
  simp [neg_div]

theorem decodes (hb : Budget (lift b) A R) (hh : 0 < h)
    {J : Op} {F : Single}
    (hf : ∀ p t, ⇑(propagator J χ h (-h*tau t) (packet hb hh p)) =ᵐ[volume]
      (fun y => F p y t)) :
    Decodes b χ J h (fun p y t => (h:ℂ)^2 * conj (F p y t)) := by
  intro p t u
  let v := propagator J χ h (-h*tau t) (packet hb hh p)
  have he : (fun y => (h:ℂ)^2 * inner ℂ (v y) (u y)) =ᵐ[volume]
      (fun y => (h:ℂ)^2 * conj (F p y t) * u y) := by
    filter_upwards [hf p t] with y hy
    change v y = _ at hy
    rw [hy,RCLike.inner_apply,mul_comm (u y),mul_assoc]
  refine ⟨((L2.integrable_inner (𝕜:=ℂ) v u).const_mul _).congr he,?_⟩
  rw [← integral_congr_ae he,integral_const_mul,← L2.inner_def,← P1S4Embed.represent hb hh,
    ← adjoint_inner_left,adjoint]
  rfl

#print axioms adjoint
#print axioms decodes
end Helmholtz.P1S4Actual
end

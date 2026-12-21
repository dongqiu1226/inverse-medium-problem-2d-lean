import Helmholtz.P1S4MiddleError
import Helmholtz.P1S4Config

/-! Lemma 4.7, C. Measurability of all masked and unmasked
factors and a common pair of polynomial and rapid budgets. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.ShortSymbol Helmholtz.P1S4Mode
open Helmholtz.P1S4Mask Helmholtz.P1S4RawProp Helmholtz.P1S4Profile
open Helmholtz.P1S4Reference
open scoped Real SchwartzMap ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {h : ℝ} {β γ : 𝓢(Plane,ℂ)} {W : Family}

theorem input_meas (hh : 0 < h) (β : 𝓢(Plane,ℂ)) {f : Func} (hf : Continuous f) :
    Measurable (input (mask β h) f) := by
  have hc : Continuous (fun p : Interfaces.Pair => row (mask β h) p.2 p.1 * f p.2) :=
    ((row_continuous β hh).comp continuous_swap).mul (hf.comp continuous_snd)
  exact (hc.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem filtered (hh : 0 < h) (β γ : 𝓢(Plane,ℂ)) :
    ∃ U, Filtered U (mask β h) ∧ Filtered U (mask γ h) := by
  obtain ⟨A,_,ha⟩ := β.decay 0 0
  obtain ⟨B,_,hb⟩ := γ.decay 0 0
  let C := ∫ ξ, ‖mask β h ξ‖
  let D := ∫ ξ, ‖mask γ h ξ‖
  refine ⟨max (max A B) (max C D),
    ⟨(mass hh β).1,?_,(le_max_left C D).trans (le_max_right _ _),row_continuous β hh⟩,
    ⟨(mass hh γ).1,?_,(le_max_right C D).trans (le_max_right _ _),row_continuous γ hh⟩⟩
  · intro ξ
    refine le_trans ?_ ((le_max_left A B).trans (le_max_left _ _))
    simpa [mask] using ha ((2*π*h) • ξ)
  intro ξ
  refine le_trans ?_ ((le_max_right A B).trans (le_max_left _ _))
  simpa [mask] using hb ((2*π*h) • ξ)

theorem middle_meas (hh : 0 < h) (β γ : 𝓢(Plane,ℂ)) {H : Plane → Func}
    (hc : Continuous (Function.uncurry H)) {A : ℝ} (ha : ∀ x y, ‖H x y‖ ≤ A) :
    Measurable (Function.uncurry (middle (mask γ h) (mask β h) H)) := by
  have hH : Raw univ A H := ⟨hc.measurable,by simp,ha⟩
  obtain ⟨_,hb,hg⟩ := filtered hh β γ
  exact hH.middle_measurable hg hb

def SidePair (W : Family) (β : 𝓢(Plane,ℂ)) (h U G : ℝ) : Prop :=
  ∀ t x, Measurable (side W h t x) ∧ Measurable (input (mask β h) (side W h t x)) ∧
    ∀ y, ‖side W h t x y‖ ≤ U ∧
      ‖input (mask β h) (side W h t x) y - side W h t x y‖ ≤ G

def CenterPair (W : Family) (γ β : 𝓢(Plane,ℂ)) (h U G : ℝ) : Prop :=
  ∀ t, Measurable (Function.uncurry (hub W h t)) ∧
    Measurable (Function.uncurry (middle (mask γ h) (mask β h) (hub W h t))) ∧
    ∀ x y, ‖hub W h t x y‖ ≤ U ∧
      ‖middle (mask γ h) (mask β h) (hub W h t) x y - hub W h t x y‖ ≤ G

def Arm (W : Family) (β : 𝓢(Plane,ℂ)) : Prop :=
  ∃ m b c χ δ, W = physical m b c χ ∧ Pure b ∧ Pure c ∧ Profile χ ∧
    Plateau b β δ ∧ 0 < δ ∧ ∀ ξ, conj (β ξ) = β ξ

def Center (W : Family) (γ β : 𝓢(Plane,ℂ)) : Prop :=
  ∃ m b c χ δ ε, W = physical m b c χ ∧ Pure b ∧ Pure c ∧ Profile χ ∧
    Plateau b β δ ∧ 0 < δ ∧ (∀ ξ, conj (β ξ) = β ξ) ∧ Plateau c γ ε ∧ 0 < ε

theorem Arm.ready (h : Arm W β) : Ready (SidePair W β) := by
  obtain ⟨m,b,c,χ,δ,rfl,hb,hc,H,hg,hd,hr⟩ := h
  obtain ⟨A,hA,h₁⟩ := physical_bound (m:=m) hb hc H
  refine ⟨A,hA,?_⟩
  intro N
  obtain ⟨D,hD,h₂⟩ := side_error (m:=m) hb hc H hg hd hr N
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh U G hu hg t x
  have hs : Continuous (side (physical m b c χ) h t x) :=
    continuous_star.comp ((physical_cont hb hc hh m χ t).comp
      (continuous_id.prodMk continuous_const))
  refine ⟨hs.measurable,input_meas hh β hs,fun y => ⟨?_,(h₂ h hh t x y).trans hg⟩⟩
  rw [side,RCLike.norm_conj]
  exact (h₁ h hh _ _).trans hu

theorem Center.ready (h : Center W γ β) : Ready (CenterPair W γ β) := by
  obtain ⟨m,b,c,χ,δ,ε,rfl,hb,hc,H,hg,hd,hr,hk,he⟩ := h
  obtain ⟨A,hA,h₁⟩ := physical_bound (m:=m) hb hc H
  refine ⟨A,hA,?_⟩
  intro N
  obtain ⟨D,hD,h₂⟩ := middle_error (m:=m) hb hc H hg hd hr hk he N
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh U G hu hg t
  have hs : Continuous (Function.uncurry (hub (physical m b c χ) h t)) :=
    continuous_star.comp ((physical_cont hb hc hh m χ t).comp continuous_swap)
  have hm (x y) : ‖hub (physical m b c χ) h t x y‖ ≤ U := by
    rw [hub,RCLike.norm_conj]
    exact (h₁ h hh _ _).trans hu
  refine ⟨hs.measurable,middle_meas hh β γ hs hm,fun x y => ⟨?_,(h₂ h hh t x y).trans hg⟩⟩
  rw [hub,RCLike.norm_conj]
  exact (h₁ h hh _ _).trans hu

#print axioms input_meas
#print axioms filtered
#print axioms middle_meas
#print axioms Arm.ready
#print axioms Center.ready
end Helmholtz.P1S4Actual
end

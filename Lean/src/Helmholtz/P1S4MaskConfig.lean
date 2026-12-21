import Helmholtz.P1S4MaskData
import Helmholtz.P1S4TermError

/-! Lemma 4.7, C. Transfer all mask errors to a single
unmasked configuration. The auxiliary functions are required
to be one on the expanded momentum supports. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.P1Path Helmholtz.P1S4Reference
open Helmholtz.P1S4Mask Helmholtz.P1S4RawProp Helmholtz.P1S4Triple
open scoped Real
namespace Helmholtz.P1S4Actual

variable {Z B : Set Phase} {Ω : Set Plane} {Φ : Flow} {T R l d r ρ : ℝ}

def Prepared (K : Config Z B Ω Φ T R l d r ρ) : Prop :=
  Arm (K.W 0) K.a ∧ Center (K.W 1) K.b K.e ∧ Arm (K.W 2) K.c

def original (K : Config Z B Ω Φ T R l d r ρ) (h : ℝ) (x : Plane)
    (t : Times) (A : ℂ) (q v : Func) : ℂ :=
  A * P1S4Integral.term
    (side (K.W 0) h (-t 0) x)
    (side (K.W 2) h (-t 2) x)
    (hub (K.W 1) h (t 1)) q v

def Compare (K : Config Z B Ω Φ T R l d r ρ) (h U G : ℝ) : Prop :=
  ∀ (x : Plane) (t : Times) (A : ℂ) (q v : Func), Integrable q → Integrable v →
    ‖original K h x t A q v - K.value h x t A q v‖ ≤
      ‖A‖ * (3*(U+G)^2*G*((∫ z, ‖q z‖)*(∫ y, ‖v y‖)))

theorem Prepared.compare {K : Config Z B Ω Φ T R l d r ρ} (h : Prepared K) :
    Ready (fun h U G => 0 ≤ U → 0 ≤ G → Compare K h U G) := by
  obtain ⟨ha,hb,hc⟩ := h
  refine (ha.ready.and (hb.ready.and hc.ready)).mono ?_
  rintro h U G ⟨h₁,h₂,h₃⟩ hu hg x t A q v hq hv
  obtain ⟨l₁,l₂,l₃⟩ := h₁ (-t 0) x
  obtain ⟨k₁,k₂,k₃⟩ := h₂ (t 1)
  obtain ⟨n₁,n₂,n₃⟩ := h₃ (-t 2) x
  have lifted {a b : ℂ} (h : ‖b‖ ≤ U ∧ ‖a-b‖ ≤ G) : ‖a‖ ≤ U+G :=
    (norm_le_norm_sub_add a b).trans ((add_le_add h.2 h.1).trans_eq (add_comm _ _))
  have base {a b : ℂ} (h : ‖b‖ ≤ U ∧ ‖a-b‖ ≤ G) : ‖b‖ ≤ U+G :=
    h.1.trans (le_add_of_nonneg_right hg)
  rw [original,Config.value,← mul_sub,norm_mul,norm_sub_rev]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact term_error (add_nonneg hu hg) hg
    ⟨fun z => lifted (l₃ z),fun z y => lifted (k₃ z y),fun y => lifted (n₃ y),l₂,k₂,n₂⟩
    ⟨fun z => base (l₃ z),fun z y => base (k₃ z y),fun y => base (n₃ y),l₁,k₁,n₁⟩
    hq hv (fun z => (l₃ z).2) (fun y => (n₃ y).2) (fun z y => (k₃ z y).2)

#print axioms Prepared.compare
end Helmholtz.P1S4Actual
end

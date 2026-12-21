import NextA1Separated

/-! Remove all four momentum screens using the physical symbol plateaux.
There is no restriction on the times in this comparison. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.P1S4Reference Helmholtz.P1S4Actual
open Helmholtz.P1S4Mask Helmholtz.P1S4RawProp Helmholtz.P1S4Triple Helmholtz.P1S4Mass
open scoped Real

variable {m n : ℝ → Plane → ℝ} {Z : Set Phase} {r h U G S Q V : ℝ}

theorem RayLeg.arm (L : RayLeg m r) (hr : 0 < r) :
    Arm L.W (screen hr L.stop) :=
  ⟨m,L.b,L.c,L.χ,_,rfl,L.out,L.incoming,L.energy,L.endNear.plateau hr,by positivity,
    screen_real hr L.stop⟩

theorem RayLeg.center (L : RayLeg m r) (hr : 0 < r) :
    Center L.W (screen hr L.start) (screen hr L.stop) :=
  ⟨m,L.b,L.c,L.χ,_,_,rfl,L.out,L.incoming,L.energy,L.endNear.plateau hr,by positivity,
    screen_real hr L.stop,L.beginNear.plateau hr,by positivity⟩

namespace Triplet

def Difference (K : Triplet m n Z r) (hr : 0 < r) (h U G : ℝ) : Prop :=
  ∀ (x : Plane) (t : Times) (A : ℂ) (q v : Func), Integrable q → Integrable v →
    ‖K.term h x t A q v - K.value hr h x t A q v‖ ≤
      ‖A‖ * (3*(U+G)^2*G*((∫ z, ‖q z‖)*(∫ y, ‖v y‖)))

theorem comparison (K : Triplet m n Z r) (hr : 0 < r) :
    Ready (fun h U G => 0 ≤ U → 0 ≤ G → K.Difference hr h U G) := by
  have ha := K.first.arm hr
  have hb := K.second.center hr
  have hc := K.third.arm hr
  refine (ha.ready.and (hb.ready.and hc.ready)).mono ?_
  rintro h U G ⟨h₁,h₂,h₃⟩ hu hg x t A q v hq hv
  obtain ⟨l₁,l₂,l₃⟩ := h₁ (-t 0) x
  obtain ⟨k₁,k₂,k₃⟩ := h₂ (t 1)
  obtain ⟨n₁,n₂,n₃⟩ := h₃ (-t 2) x
  have lifted {a b : ℂ} (h : ‖b‖ ≤ U ∧ ‖a-b‖ ≤ G) : ‖a‖ ≤ U+G :=
    (norm_le_norm_sub_add a b).trans ((add_le_add h.2 h.1).trans_eq (add_comm _ _))
  have base {a b : ℂ} (h : ‖b‖ ≤ U ∧ ‖a-b‖ ≤ G) : ‖b‖ ≤ U+G :=
    h.1.trans (le_add_of_nonneg_right hg)
  rw [term,value,← mul_sub,norm_mul,norm_sub_rev]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact term_error (add_nonneg hu hg) hg
    ⟨fun z => lifted (l₃ z),fun z y => lifted (k₃ z y),fun y => lifted (n₃ y),l₂,k₂,n₂⟩
    ⟨fun z => base (l₃ z),fun z y => base (k₃ z y),fun y => base (n₃ y),l₁,k₁,n₁⟩
    hq hv (fun z => (l₃ z).2) (fun y => (n₃ y).2) (fun z y => (k₃ z y).2)

variable {K : Triplet m n Z r} {hr : 0 < r}

theorem Difference.transfer (hc : K.Difference hr h U G) (hu : 0 ≤ U) (hg : 0 ≤ G)
    (hgu : G ≤ U) (hq' : 0 ≤ Q) (_hv' : 0 ≤ V)
    {q v : Func} (hq : Mass q S U G Q) (hv : Mass v S U G V)
    (x : Plane) (t : Times) (A : ℂ) (ha : ‖A‖ ≤ U)
    (hmask : ‖K.value hr h x t A q v‖ ≤ U^5*G*Q*V) :
    ‖K.term h x t A q v‖ ≤ 13*(U^5*G*Q*V) := by
  have h₁ := hc x t A q v hq.space hv.space
  have h₂ := mul_le_mul hq.physical hv.physical
    (integral_nonneg fun _ => norm_nonneg _) (by positivity : 0 ≤ U*Q)
  have h₃ : 3*(U+G)^2*G ≤ 3*(2*U)^2*G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)) hg
  have h₄ : 0 ≤ (∫ z, ‖q z‖)*(∫ y, ‖v y‖) :=
    mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have h₅ := h₁.trans (mul_le_mul ha (mul_le_mul h₃ h₂ h₄ (by positivity)) (by positivity) hu)
  exact (norm_le_norm_sub_add _ (K.value hr h x t A q v)).trans
    ((add_le_add h₅ hmask).trans_eq (by ring))

end Triplet
end Helmholtz.Nontrapping.ShellGain.Early
end

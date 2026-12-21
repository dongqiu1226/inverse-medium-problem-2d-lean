import Helmholtz.P1S4Scaled

/-! Lemma 4.4, C. The first-order Fourier budget gives
uniform first moments at precisely the scales used by the
variable-medium resolvent comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Amplitudes
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4Centered

def cost (R : ℝ) := 2*R*Real.sqrt unitArea + R^2 * unitArea / π

variable {p : Plane} {h R A B : ℝ} {u v : State}

theorem cost_pos (hr : 0 < R) : 0 < cost R := by
  have hc := unit_pos
  unfold cost
  positivity

theorem Scaled.mono (hu : Scaled p h R A u) (ha : A ≤ B) : Scaled p h R B u := by
  obtain ⟨f,hf,hs,h⟩ := hu
  exact ⟨f,⟨hf.nonneg.trans ha,hf.smooth,fun x hx => (hf.size _ hx).trans ha,
    fun x hx => (hf.derivative _ hx).trans ha⟩,hs,h⟩

theorem Scaled.mul (hu : Scaled p h R A u) {g : Plane → ℂ} (hg : Bound g R B)
    (he : ∀ᵐ ξ ∂volume, (𝓕 v : State) ξ = g ((2*π*h) • ξ) * (𝓕 u : State) ξ) :
    Scaled p h R (2*B*A) v := by
  obtain ⟨f,hf,hs,h⟩ := hu
  refine ⟨fun ξ => g ξ * f ξ,hg.mul hf,(tsupport_mul_subset_right (f:=g) (g:=f)).trans hs,?_⟩
  filter_upwards [he,h] with ξ hξ hξ'
  rw [hξ,hξ',mul_left_comm]

theorem Scaled.bound (hu : Scaled p h R A u) (hr : 0 < R) (hh : 0 < h) :
    Moment p u (cost R*A) ∧ SupMoment p u (cost R*A/h) := by
  obtain ⟨w,hw,hb⟩ := hu.packet hh
  obtain ⟨⟨v,hv,he⟩,hs⟩ := moments hb (by positivity) hw
  have ha : 0 ≤ A := by obtain ⟨_,hf,_⟩ := hu; exact hf.nonneg
  have hc := unit_pos
  constructor
  · refine ⟨v,hv.trans ?_,he⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ R^2*unitArea / π by positivity)) ha)
    exact le_of_eq (by field_simp)
  filter_upwards [hs] with x hx
  refine hx.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (show 0 ≤ 2*R*Real.sqrt unitArea by positivity)) ha) hh.le)
  unfold P1S4Mean.area
  exact le_of_eq (by field_simp)

#print axioms cost_pos
#print axioms Scaled.mono
#print axioms Scaled.mul
#print axioms Scaled.bound
end Helmholtz.P1S4Centered
end

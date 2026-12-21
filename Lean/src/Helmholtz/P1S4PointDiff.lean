import Helmholtz.P1S4PointRead
import Helmholtz.P1S4Bulk

/-! Lemma 4.4, C. Pointwise evaluation of the last
resolvent difference. An L² moment and an L∞ moment of the
reference output suffice. The evaluation point is unrestricted. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real InnerProduct
namespace Helmholtz.P1S4Resolvent

def SupMoment (p : Plane) (f : State) (D : ℝ) : Prop :=
  ∀ᵐ x ∂volume, ‖x-p‖ * ‖f x‖ ≤ D

def pointCost (c C : ℝ) := readCost c C * (1 / Real.sqrt c + 1) + 1 / Real.sqrt c

variable {p : Plane} {m n : Plane → ℝ} {h c C : ℝ} {f : State} {D E : ℝ}
variable (L : Model m h c C) (N : Model n h c C)

theorem Model.sup_mass (hf : SupMoment p f D) (he : 0 ≤ E)
    (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) :
    ∀ᵐ x ∂volume, ‖(L.M-N.M) f x‖ ≤ (E/Real.sqrt c)*D := by
  have hc := L.lower
  filter_upwards [hf,L.mass f,N.mass f,Lp.coeFn_sub (L.M f) (N.M f)]
    with x hx h₁ h₂ h₃
  rw [sub_apply,h₃,Pi.sub_apply,h₁,h₂,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  have h₄ := (sqrt_diff hc (L.bounds x).1 (N.bounds x).1).trans
    (div_le_div_of_nonneg_right (hm x) (Real.sqrt_nonneg c))
  refine (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ E/Real.sqrt c))

theorem Model.point (hh : 0 < h) (hf : Moment p f D) (hg : Moment p (N.reference f) D)
    (hinf : SupMoment p (N.reference f) (D/h))
    (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) :
    ∀ᵐ x ∂volume, ‖L.J f x - N.J f x‖ ≤ pointCost c C * E * D / h := by
  obtain ⟨_,hu⟩ := L.one_sided hh
  have hc := L.lower
  have ha := readCost_nonneg hc C L.upper
  have h₁ := hu.applied (L.error N f)
  have h₂ := L.error_bound N hf hg he hm
  have h₃ := L.sup_mass N hinf he hm
  let w := (L.M * L.R) (L.error N f)
  let v := (L.M-N.M) (N.reference f)
  have hv : L.J f - N.J f = w + v := L.difference N f
  filter_upwards [h₁,h₃,Lp.coeFn_sub (L.J f) (N.J f),Lp.coeFn_add w v]
    with x hx hy hz ht
  have hw : ‖w x‖ ≤ readCost c C / h * ((1/Real.sqrt c + 1)*E*D) :=
    hx.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [← Pi.sub_apply,← hz,hv,ht,Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add hw hy).trans_eq ?_)
  unfold pointCost
  ring

theorem Model.compare (hh : 0 < h) (hf : Moment p f D) (hg : Moment p (N.reference f) D)
    (hinf : SupMoment p (N.reference f) (D/h))
    (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖)
    (g : State) {F G : Plane → ℂ} (hc : Continuous F) (hd : Continuous G)
    (hF : ⇑(L.J g) =ᵐ[volume] F) (hG : ⇑(N.J f) =ᵐ[volume] G) (x : Plane) :
    ‖F x-G x‖ ≤ constant c C / h * ‖g-f‖ + pointCost c C * E * D / h := by
  obtain ⟨_,hu⟩ := L.read hh
  refine upgrade (hc.sub hd).norm ?_ x
  have hz := hu.applied (g-f)
  rw [map_sub] at hz
  filter_upwards [hz,Lp.coeFn_sub (L.J g) (L.J f),L.point N hh hf hg hinf he hm,hF,hG]
    with y h₁ h₂ h₃ h₄ h₅
  rw [h₂,Pi.sub_apply,h₄] at h₁
  rw [h₅] at h₃
  exact (norm_sub_le_norm_sub_add_norm_sub (F y) (L.J f y) (G y)).trans (add_le_add h₁ h₃)

#print axioms Model.sup_mass
#print axioms Model.point
#print axioms Model.compare
end Helmholtz.P1S4Resolvent
end

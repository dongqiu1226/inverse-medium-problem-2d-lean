import Helmholtz.P1S4Model

/-! Lemma 4.2, C. The fixed point and the Fourier equation
are equivalent for every forcing, including the zero forcing. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct Real
namespace Helmholtz.P1S4Resolvent.Model

variable {m : Plane → ℝ} {h c C : ℝ} (L : Model m h c C)

theorem green_iff (f w : State) : L.R f = w ↔ L.K (f + L.V w) = w := by
  have he : L.R = L.K + L.K * L.V * L.R := fixed L.lower L.upper L.hK L.hV
  have ha : L.K (f + L.V (L.R f)) = L.R f := by
    rw [map_add]
    exact congrArg (fun Z : Op => Z f) he.symm
  constructor
  · rintro rfl
    exact ha
  intro h
  have hlt : ‖L.K*L.V‖ < 1 := by
    have hc := L.lower
    have hC := L.upper
    refine ((norm_mul_le _ _).trans (mul_le_mul L.hK L.hV (norm_nonneg _) (by positivity))).trans_lt ?_
    exact (inv_mul_lt_iff₀ hC).mpr (by linarith)
  have hz : (L.K*L.V) (L.R f - w) = L.R f - w := by
    change L.K (L.V _) = _
    rw [map_sub,map_sub]
    rw [map_add] at ha h
    calc
      _ = (L.K f + L.K (L.V (L.R f))) - (L.K f + L.K (L.V w)) := by abel
      _ = _ := by rw [ha,h]
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have ht := ((L.K*L.V).le_opNorm (L.R f - w)).trans_lt
    (mul_lt_of_lt_one_left hp hlt)
  rw [hz] at ht
  exact lt_irrefl _ ht

theorem mass_sq (w : State) : L.M (L.M w) = (C:ℂ) • w - L.V w := by
  apply Lp.ext
  filter_upwards [L.mass (L.M w),L.mass w,L.potential w,Lp.coeFn_smul (C:ℂ) w,
    Lp.coeFn_sub ((C:ℂ) • w) (L.V w)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₅,Pi.sub_apply,h₃,h₄,Pi.smul_apply,smul_eq_mul,← mul_assoc,← sq,
    ← Complex.ofReal_pow,Real.sq_sqrt (L.lower.le.trans (L.bounds x).1),Complex.ofReal_sub]
  ring

#print axioms green_iff
#print axioms mass_sq
end Helmholtz.P1S4Resolvent.Model
end

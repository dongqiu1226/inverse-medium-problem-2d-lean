import Helmholtz.P1S4Zoom

/-! Lemma 4.4, C. The exact exponent after dilation is
j - (39/40)(j-1), strictly positive. No lower bound on L
is needed to retain the full smoothing class. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff
namespace Helmholtz.P1S4Local

variable {m : ℝ → Plane → ℝ} {R D : ℝ}

def medium (m : ℝ → Plane → ℝ) (p : Track R D) (e : ℝ) :=
  zoom (m ((p e).h e)) (p e).y (p e).L

theorem scale_power {L e : ℝ} (hL : 0 < L) (hr : L ≤ R) (he : 0 < e) (j : ℕ) :
    (e*L)^(-(39/40:ℝ)*((j:ℝ)-1)) * L^j ≤
    R^((j:ℝ)-(39/40:ℝ)*((j:ℝ)-1)) * e^(-(39/40:ℝ)*((j:ℝ)-1)) := by
  rw [Real.mul_rpow he.le hL.le,mul_assoc,← Real.rpow_natCast,← Real.rpow_add hL,
    mul_comm (e^(_:ℝ))]
  have hs : (-(39/40:ℝ)*((j:ℝ)-1))+(j:ℝ) = (j:ℝ)-(39/40:ℝ)*((j:ℝ)-1) := by ring
  rw [hs]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL.le hr
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])) (by positivity)

theorem smooth (hm : Smoothing m) (hR : 0 < R) (p : Track R D) :
    Smoothing (medium m p) := by
  obtain ⟨c,C,hc,hC,h₁⟩ := hm.1
  have ht := small_parameter p
  refine ⟨⟨c,C,hc,hC,?_⟩,?_,?_⟩
  · filter_upwards [ht.eventually h₁] with e he
    refine ⟨he.1.comp (show ContDiff ℝ ∞ (fun x => (p e).y+(p e).L • x) by fun_prop),?_⟩
    exact fun x => he.2 _
  · intro α hα hα'
    obtain ⟨A,hA,h₂⟩ := hm.2.1 α hα hα'
    refine ⟨R*(A*R^α),by positivity,?_⟩
    filter_upwards [ht.eventually h₁,ht.eventually h₂] with e he hf x y
    have hd := he.1.differentiable (by simp)
    have hl := (p e).positive
    have hr := (p e).radius
    rw [medium,zoom_derivative hd,zoom_derivative hd,← smul_sub,norm_smul,Real.norm_of_nonneg hl.le]
    refine (mul_le_mul_of_nonneg_left (hf _ _) hl.le).trans ?_
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hl.le,
      Real.mul_rpow hl.le (norm_nonneg _),← mul_assoc A,← mul_assoc (p e).L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le hr hα.le) hA.le)
      (by positivity) hR.le) (by positivity)
  intro j hj
  obtain ⟨A,hA,h₂⟩ := hm.2.2 j hj
  refine ⟨A*R^((j:ℝ)-(39/40:ℝ)*((j:ℝ)-1)),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually h₁,ht.eventually h₂] with e he hf hg x
  have hl := (p e).positive
  refine (zoom_order hf.1 _ hl j x).trans ?_
  refine (mul_le_mul_of_nonneg_right (hg _) (by positivity : 0 ≤ (p e).L^j)).trans ?_
  rw [mul_assoc A,mul_assoc A]
  exact mul_le_mul_of_nonneg_left (scale_power hl (p e).radius he j) hA.le

#print axioms scale_power
#print axioms smooth
end Helmholtz.P1S4Local
end

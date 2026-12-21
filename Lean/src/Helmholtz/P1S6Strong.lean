import Helmholtz.P1S6Coercivity

/-! Section 6. The transverse operator on the smooth exponentially decaying core. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

structure Strong (q : ℝ) (f : ℝ → ℝ) : Prop extends Regular f where
  rhs : Decays (transverse q f)

variable {f g : ℝ → ℝ} {q : ℝ} {m j : ℕ}

theorem mode_strong (hm : (m:ℝ) < q) : Strong q (mode q m) := by
  have hr := mode_regular m hm
  refine ⟨hr,?_⟩
  rw [funext (mode_state q m)]
  exact hr.toDecays.scale _

theorem mode_pos (hm : (m:ℝ) < q) : 0 < pair (mode q m) (mode q m) := by
  have he := (mode_regular m hm).toDecays
  have hd := he.mul he
  obtain ⟨x,hx⟩ := ladder_nonzero (q-m) (by linarith) m
  exact integral_pos_of_integrable_nonneg_nonzero hd.smooth.continuous hd.integrable
    (fun y => mul_self_nonneg _) (x:=x) (mul_ne_zero hx hx)

theorem Strong.symm (hf : Strong q f) (hg : Strong q g) :
    pair (transverse q f) g = pair f (transverse q g) := by
  rw [pair_transverse q hf.toRegular hg.toRegular hf.rhs,
    pair_symm f (transverse q g),pair_transverse q hg.toRegular hf.toRegular hg.rhs,
    pair_symm g f,pair_symm (lower q g) (lower q f)]

theorem Strong.mode_pair (hf : Strong q f) (hm : (m:ℝ) < q) :
    pair (transverse q f) (mode q m) = -(q-m)^2 * pair f (mode q m) := by
  rw [hf.symm (mode_strong hm),funext (mode_state q m),pair_scale]

theorem mode_orthogonal (hj : j < m) (hm : (m:ℝ) < q) :
    pair (mode q j) (mode q m) = 0 := by
  have hlt : (j:ℝ) < m := by exact_mod_cast hj
  have hs := (mode_strong (hlt.trans hm)).mode_pair hm
  rw [funext (mode_state q j),pair_symm _ (mode q m),pair_scale,pair_symm (mode q m) _] at hs
  have hp : 0 < (q-j)^2 - (q-m)^2 := by
    rw [sq_sub_sq]
    exact mul_pos (by linarith) (by linarith)
  exact (mul_eq_zero.mp (show ((q-j)^2-(q-m)^2) * pair (mode q j) (mode q m) = 0 by
    linarith)).resolve_left hp.ne'

theorem sub_deriv (hf : Decays f) (hg : Decays g) (c : ℝ) :
    deriv (fun y => f y - c*g y) = fun y => deriv f y - c*deriv g y :=
  funext (fun y => ((hf.smooth.differentiable (by simp) y).hasDerivAt.sub
    ((hg.smooth.differentiable (by simp) y).hasDerivAt.const_mul c)).deriv)

theorem sub_transverse (q : ℝ) (hf : Regular f) (hg : Regular g) (c : ℝ) :
    transverse q (fun y => f y - c*g y) =
      fun y => transverse q f y - c*transverse q g y := by
  funext y
  unfold transverse
  rw [sub_deriv hf.toDecays hg.toDecays,sub_deriv hf.d hg.d]
  ring

theorem Strong.sub (hf : Strong q f) (hg : Strong q g) (c : ℝ) :
    Strong q (fun y => f y - c*g y) := by
  refine ⟨⟨hf.toDecays.sub (hg.toDecays.scale _),?_⟩,?_⟩
  · rw [sub_deriv hf.toDecays hg.toDecays]
    exact hf.d.sub (hg.d.scale _)
  · rw [sub_transverse q hf.toRegular hg.toRegular]
    exact hf.rhs.sub (hg.rhs.scale _)

#print axioms mode_strong
#print axioms mode_pos
#print axioms Strong.symm
#print axioms Strong.mode_pair
#print axioms mode_orthogonal
#print axioms sub_deriv
#print axioms sub_transverse
#print axioms Strong.sub
end Helmholtz.Instability.P1Strip

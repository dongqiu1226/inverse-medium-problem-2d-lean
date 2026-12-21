import CnGronwall

/-!
Appendix A, lines 2681–2688. Push a nonnegative continuous majorant forward along a strictly monotone coordinate using a primitive. The path need not have an explicitly chosen inverse.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

/- Adapted from the standalone CnRotate.lean. The frame is chosen so
that the first coordinate increases along the arc. -/
namespace ArcFrame

def rotate (u p : Plane) :=
  pair (u 0*p 0-u 1*p 1) (u 1*p 0+u 0*p 1)
def reverse (u p : Plane) :=
  pair (u 0*p 0+u 1*p 1) (u 0*p 1-u 1*p 0)

theorem square_plane (p : Plane) : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,pair_formula,sq,sq]
theorem pair_zero (x y : ℝ) : pair x y 0 = x := (pair_eval x y).1
theorem pair_one (x y : ℝ) : pair x y 1 = y := (pair_eval x y).2

theorem plane_ext {u v : Plane} (h₀ : u 0=v 0) (h₁ : u 1=v 1) : u=v := by
  ext i
  fin_cases i <;> assumption

def rotation (u : Plane) (hu : ‖u‖=1) : Frame where
  toFun := rotate u
  invFun := reverse u
  map_add' := by
    intro p q
    apply plane_ext <;>
      simp only [rotate,PiLp.add_apply,pair_zero,pair_one] <;> ring
  map_smul' := by
    intro c p
    apply plane_ext <;>
      simp only [rotate,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,pair_zero,pair_one] <;> ring
  left_inv := by
    intro p
    have he := square_plane u
    rw [hu,one_pow] at he
    apply plane_ext <;> simp only [rotate,reverse,pair_zero,pair_one]
    · linear_combination -p 0*he
    · linear_combination -p 1*he
  right_inv := by
    intro p
    have he := square_plane u
    rw [hu,one_pow] at he
    apply plane_ext <;> simp only [rotate,reverse,pair_zero,pair_one]
    · linear_combination -p 0*he
    · linear_combination -p 1*he
  norm_map' := by
    intro p
    change ‖rotate u p‖=‖p‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he := square_plane u
    rw [hu,one_pow] at he
    rw [square_plane,square_plane]
    simp only [rotate,pair_zero,pair_one]
    linear_combination -((p 0)^2+(p 1)^2)*he

def projection (O : Frame) : Plane →L[ℝ] ℝ :=
  (proj 0).comp O.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem projection_eq (O : Frame) (v : Plane) : projection O v = foot O v := by
  change proj 0 (O.symm v) = _
  rw [proj_eval]
  rfl

theorem rotation_first (u : Plane) (hu : ‖u‖ = 1) (p : Plane) :
    projection (rotation u hu) p = inner ℝ u p := by
  rw [projection_eq,pair_formula]
  change reverse u p 0 = _
  rw [reverse,pair_zero]

theorem positive_axis {p : Plane} (hp : 0 < ‖p‖) :
    ∃ O : Frame, 0 < projection O p := by
  let v := ‖p‖⁻¹ • p
  have hv : ‖v‖=1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  refine ⟨rotation v hv,?_⟩
  rw [rotation_first]
  unfold v
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  positivity

#print axioms square_plane
#print axioms pair_zero
#print axioms pair_one
#print axioms plane_ext
#print axioms projection_eq
#print axioms rotation_first
#print axioms positive_axis


end ArcFrame

export ArcFrame (square_plane pair_zero pair_one rotation projection projection_eq rotation_first positive_axis)

variable {a b c r A : ℝ} {F : Fn} {O : Frame} {Z V : ℝ → Plane}

theorem through_axis {g : ℝ → ℝ} (hg : Continuous g) (hi : Integrable g)
    (hn : ∀ x, 0 ≤ g x) (hab : a ≤ b) (hc : 0 < c)
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ s ∈ Icc a b, HasDerivAt u (v s) s)
    (hp : ∀ s ∈ Icc a b, c ≤ v s) :
    (∫ s in a..b, g (u s)) ≤ (∫ x, g x)/c := by
  have h₀ : u a ≤ u b := by
    apply sub_nonneg.mp
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hd s (by simpa only [uIcc_of_le hab] using hs))
      (hv.intervalIntegrable a b)]
    exact intervalIntegral.integral_nonneg hab (fun s hs ↦ hc.le.trans (hp s hs))
  have hx := hg.comp hu
  have hJ : Continuous (fun s => g (u s) * v s) := hx.mul hv
  have he (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun t ↦ prim g (u t)) (g (u s)*v s) s :=
    (prim_deriv hg (u s)).comp s (hd s (by simpa only [uIcc_of_le hab] using hs))
  rw [le_div_iff₀ hc,← intervalIntegral.integral_mul_const]
  apply (intervalIntegral.integral_mono_on hab ((hx.intervalIntegrable _ _).mul_const c)
    (hJ.intervalIntegrable _ _) (fun s hs ↦
      mul_le_mul_of_nonneg_left (hp s hs) (hn _))).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (hJ.intervalIntegrable _ _),
    ← integral_prim hg,intervalIntegral.integral_of_le h₀]
  exact setIntegral_le_integral hi (Eventually.of_forall hn)

theorem Supported.arc (h : Supported F (A*r^2)) (hF : Continuous F)
    (hr : 0 < r) (hab : a ≤ b) (hc : 0 < c) (hz : Continuous Z) (hv : Continuous V)
    (hd : ∀ t ∈ Icc a b, HasDerivAt Z (V t) t)
    (hp : ∀ t ∈ Icc a b, c ≤ projection O (V t)) :
    (∫ s in a..b, F (Z s)) ≤ (b-a+A/c)*r := by
  obtain ⟨g,hg,hi,hn,hm,hu⟩ := h O
  have hx := (projection O).continuous.comp hz
  have hy := (projection O).continuous.comp hv
  have h₀ := through_axis hg hi hn hab hc hx hy
    (fun s hs ↦ (projection O).hasFDerivAt.comp_hasDerivAt s (hd s hs)) hp
  have h₁ := (hF.comp hz).intervalIntegrable (μ := volume) a b
  have h₂ := (hg.comp hx).intervalIntegrable (μ := volume) a b
  have h₃ (s : ℝ) (_ : s ∈ Icc a b) : r*F (Z s) ≤ r^2+g (projection O (Z s)) := by
    rw [projection_eq]
    nlinarith only [sq_nonneg (r-F (Z s)),sq_nonneg (F (Z s)),hu (Z s)]
  have he := intervalIntegral.integral_mono_on hab (h₁.const_mul r)
    (intervalIntegrable_const.add h₂) h₃
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    intervalIntegrable_const h₂,intervalIntegral.integral_const,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hr
  apply he.trans
  apply (add_le_add le_rfl (h₀.trans (div_le_div_of_nonneg_right hm hc.le))).trans_eq
  simp only [div_eq_mul_inv]
  ring

#print axioms through_axis
#print axioms Supported.arc

end Helmholtz.Concentration.Shortening.Rounding.Trace
end

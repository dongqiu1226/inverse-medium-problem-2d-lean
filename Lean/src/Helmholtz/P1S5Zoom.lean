import Helmholtz.P1S5BoundsAt

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Exact change of scale. A bounded two-jet of the normalized kernel gives
a bounded gradient and a Hessian bounded by the inverse distance.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open scoped ContDiff
set_option maxHeartbeats 1100000

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P} {p : E} {r C : ℝ} {Z : P × E → ℝ}

def zoom (a : P) (p : E) (r : ℝ) (q : E) : P × E :=
  (a,r⁻¹ • (q-p))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem zoom_self : zoom a p r p = (a,0) := by simp [zoom]

theorem zoom_diff : ContDiffAt ℝ 2 (zoom a p r) p := by
  unfold zoom
  fun_prop

theorem zoom_deriv (q : E) :
    fderiv ℝ (zoom a p r) q = r⁻¹ • ContinuousLinearMap.inr ℝ P E := by
  have h : HasFDerivAt (fun q : E => r⁻¹ • (q-p))
      (r⁻¹ • ContinuousLinearMap.id ℝ E) q :=
    ((hasFDerivAt_id q).sub_const p).const_smul _
  have he : HasFDerivAt (zoom a p r)
      ((0 : E →L[ℝ] P).prod (r⁻¹ • ContinuousLinearMap.id ℝ E)) q :=
    (hasFDerivAt_const a q).prodMk h
  rw [he.fderiv]
  ext q <;> simp

theorem zoom_bound (hr : 0 < r) (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 2) :
    ‖iteratedFDeriv ℝ i (zoom a p r) p‖ ≤ r⁻¹^i := by
  interval_cases i
  · rw [norm_iteratedFDeriv_one,zoom_deriv,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),pow_one]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_inr_le_one ℝ P E)
  change ‖iteratedFDeriv ℝ (1+1) (zoom a p r) p‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,
    show fderiv ℝ (zoom a p r) = fun _ => r⁻¹ • ContinuousLinearMap.inr ℝ P E
      from funext zoom_deriv, fderiv_const_apply, norm_zero]
  positivity

theorem zoom_estimate (hr : 0 < r) (hz : Bounded C Z (a,0)) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (fun q => r • Z (zoom a p r q)) p‖ ≤
      r * ((n.factorial:ℝ)*C*r⁻¹^n) := by
  have h : Bounded C Z (zoom a p r p) := by rwa [zoom_self]
  have hd := h.1.comp p zoom_diff
  have he := local_comp (B:=r⁻¹) h zoom_diff hn (fun i hi hj =>
    zoom_bound hr i hi (hj.trans hn))
  change ‖iteratedFDeriv ℝ n (r • (Z ∘ zoom a p r)) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (a:=r) (hd.of_le (by exact_mod_cast hn : (n:ℕ∞ω) ≤ 2)),
    norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left he hr.le

theorem zoom_jets (hr : 0 < r) (hz : Bounded C Z (a,0)) {A : E → ℝ}
    (he : A = fun q => r • Z (zoom a p r q)) :
    ContDiffAt ℝ 2 A p ∧ ‖fderiv ℝ A p‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ A) p‖ ≤ 2*C/r := by
  have h : Bounded C Z (zoom a p r p) := by rwa [zoom_self]
  subst A
  refine ⟨(show ContDiffAt ℝ 2 (fun _ : E => r) p from contDiffAt_const).smul (h.1.comp p zoom_diff),?_,?_⟩
  · rw [← norm_iteratedFDeriv_one]
    refine (zoom_estimate hr hz (by decide : 1 ≤ 2)).trans ?_
    simp only [Nat.factorial_one,Nat.cast_one,pow_one,one_mul]
    exact le_of_eq (by field_simp)
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  refine (zoom_estimate hr hz (by decide : 2 ≤ 2)).trans ?_
  norm_num [Nat.factorial]
  exact le_of_eq (by field_simp)

#print axioms zoom_self
#print axioms zoom_diff
#print axioms zoom_deriv
#print axioms zoom_bound
#print axioms zoom_estimate
#print axioms zoom_jets
end Helmholtz.P1S5Polar
end

import CnArcC11

/-!
Lemma 2.1, lines 2697–2699. Apply the autonomous Peano existence theorem with linear growth to an auxiliary vector field with frozen initial energy. The equality of this energy along the solution is proved afterwards.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

abbrev State := Plane × Plane
def rhs (m : Fn) (E : ℝ) (z : State) : State :=
  (velocity m z.1 z.2,E • force m z.1)

def LinearPeano : Prop :=
  ∀ F : State → State, Continuous F →
    (∃ B : ℝ, 0 < B ∧ ∀ z, ‖F z‖ ≤ B*(1+‖z‖)) →
      ∀ z : State, ∃ Z : ℝ → State, Z 0 = z ∧ ∀ t, HasDerivAt Z (F (Z t)) t

def Frozen (m : Fn) (E : ℝ) (X P : ℝ → Plane) :=
  ∀ t : ℝ, HasDerivAt X (velocity m (X t) (P t)) t ∧
    HasDerivAt P (E • force m (X t)) t

variable {m : Fn} {C E : ℝ} {X P : ℝ → Plane}

theorem rhs_cont (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (E : ℝ) :
    Continuous (rhs m E) :=
  ((continuous_const.div (hd.continuous.comp continuous_fst)
    (fun z ↦ (hm.pos _).ne')).smul continuous_snd).prodMk
      (((force_cont hm hd).comp continuous_fst).const_smul E)

theorem norm_velocity (hm : Bounds m C) (x p : Plane) :
    ‖velocity m x p‖ ≤ (2*C)*‖p‖ := by
  have hp := hm.pos x
  rw [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/m x),
    show 2/m x = 2*(1/m x) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.inv x)
    (by norm_num)) (norm_nonneg _)

theorem rhs_growth (hm : Bounds m C) (E : ℝ) (z : State) :
    ‖rhs m E z‖ ≤ (2*C+|E| * C^2)*(1+‖z‖) := by
  have hC := hm.cp
  have hp : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [rhs,Prod.norm_def]
  apply max_le
  · apply (norm_velocity hm _ _).trans
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (hp.trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) (by positivity)
  · rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (hm.force_bound z.1) (abs_nonneg E)).trans
    exact (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*C)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))

theorem Frozen.xcont (h : Frozen m E X P) : Continuous X :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).1.continuousAt

theorem Frozen.pcont (h : Frozen m E X P) : Continuous P :=
  continuous_iff_continuousAt.mpr fun t ↦ (h t).2.continuousAt

theorem frozen_exists (hPeano : LinearPeano) (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (E : ℝ) (x p : Plane) :
    ∃ X P : ℝ → Plane, X 0=x ∧ P 0=p ∧ Frozen m E X P := by
  have hC := hm.cp
  obtain ⟨Z,hz,h⟩ := hPeano _ (rhs_cont hm hd E)
    ⟨_,by positivity,rhs_growth hm E⟩ (x,p)
  exact ⟨fun t ↦ (Z t).1,fun t ↦ (Z t).2,congrArg Prod.fst hz,congrArg Prod.snd hz,
    fun t ↦ ⟨(h t).fst,(h t).snd⟩⟩

theorem constant_of_zero {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] {f : ℝ → D}
    (h : ∀ t, HasDerivAt f (0 : D) t) (t : ℝ) : f t=f 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h s)
    (show IntervalIntegrable (fun _ : ℝ ↦ (0:D)) MeasureTheory.volume 0 t from
      intervalIntegrable_const)
  rw [intervalIntegral.integral_const,smul_zero] at he
  exact sub_eq_zero.mp he.symm

theorem norm_deriv {t : ℝ} {v : Plane} (h : HasDerivAt P v t) :
    HasDerivAt (fun s ↦ ‖P s‖^2) (2*inner ℝ (P t) v) t := by
  have hi := h.inner ℝ h
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm v (P t),two_mul] using hi

theorem Frozen.shell (h : Frozen m E X P) (hd : Differentiable ℝ m)
    (h₀ : ‖P 0‖^2 = E*m (X 0)) (t : ℝ) : ‖P t‖^2 = E*m (X t) := by
  let f := fun s ↦ ‖P s‖^2-E*m (X s)
  have he (s : ℝ) : HasDerivAt f 0 s := by
    have h₁ := norm_deriv (h s).2
    have h₂ := ((hd _).hasFDerivAt.comp_hasDerivAt s (h s).1).const_mul E
    have hu := h₁.sub h₂
    have hz : 2*inner ℝ (P s) (E • force m (X s)) -
        E*fderiv ℝ m (X s) (velocity m (X s) (P s)) = 0 := by
      rw [real_inner_smul_right,force_inner,velocity,map_smul,smul_eq_mul]
      simp only [div_eq_mul_inv]
      ring
    rw [hz] at hu
    exact hu
  have hh := constant_of_zero he t
  unfold f at hh
  rw [h₀,sub_self] at hh
  exact sub_eq_zero.mp hh

theorem Frozen.solves (h : Frozen m E X P) (hm : Bounds m C)
    (hd : Differentiable ℝ m) (h₀ : ‖P 0‖^2 = E*m (X 0)) :
    Virial.solves m X P := by
  intro t
  refine ⟨(h t).1,_,(h t).2,?_⟩
  intro v
  have hp := hm.pos (X t)
  rw [real_inner_smul_right,force_inner,h.shell hd h₀]
  field_simp
  <;> ring

theorem global_exists (hPeano : LinearPeano) (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (x p : Plane) :
    ∃ X P : ℝ → Plane, X 0=x ∧ P 0=p ∧ solves m X P := by
  obtain ⟨X,P,hx,hp,h⟩ := frozen_exists hPeano hm hd (‖p‖^2/m x) x p
  exact ⟨X,P,hx,hp,h.solves hm (hd.differentiable one_ne_zero)
    (by rw [hx,hp,div_mul_cancel₀ _ (hm.pos x).ne'])⟩

#print axioms rhs_cont
#print axioms norm_velocity
#print axioms rhs_growth
#print axioms Frozen.xcont
#print axioms Frozen.pcont
#print axioms frozen_exists
#print axioms constant_of_zero
#print axioms norm_deriv
#print axioms Frozen.shell
#print axioms Frozen.solves
#print axioms global_exists

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

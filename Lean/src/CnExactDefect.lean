import CnLimitHamilton

/-!
Appendix A, line 2699. Exact solutions have zero primitive error. Bounds on the data and the initial energies suffice for a uniform right hand side on the whole time axis.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

def level (m : Fn) (z : State) := ‖z.2‖^2 / m z.1
def actual (m : Fn) (z : ℝ → State) :=
  solves m (fun t ↦ (z t).1) (fun t ↦ (z t).2)

variable {M : ℕ → Fn} {m : Fn} {C E B : ℝ} {Z : ℕ → ℝ → State} {z : ℝ → State}

theorem level_shell (hm : Bounds m C) (p : State) : shell m (level m p) p :=
  (div_mul_cancel₀ _ (hm.pos p.1).ne').symm

theorem level_continuous (hm : Bounds m C) (hd : Continuous m) (hc : convergesC1 M m)
    {x : ℕ → State} {p : State} (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i ↦ level (M i) (x i)) atTop (𝓝 (level m p)) :=
  (hx.snd_nhds.norm.pow 2).div (hc.evaluate hd hx.fst_nhds) (hm.pos _).ne'

theorem actual.frozen (h : actual m z) (hm : Bounds m C) (hd : ContDiff ℝ 1 m) :
    Frozen m (level m (z 0)) (fun t ↦ (z t).1) (fun t ↦ (z t).2) :=
  freeze hm (hd.differentiable one_ne_zero) h rfl

theorem actual.cont (h : actual m z) (hm : Bounds m C) (hd : ContDiff ℝ 1 m) :
    Continuous z :=
  (h.frozen hm hd).xcont.prodMk (h.frozen hm hd).pcont

theorem actual.exact (h : actual m z) (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (t : ℝ) :
    z t = corrected (z 0) (output m (level m (z 0)) z) t := by
  let F := output m (level m (z 0)) z
  have hc : Continuous F := (rhs_cont hm hd _).comp (h.cont hm hd)
  have hv (s : ℝ) : HasDerivAt z (F s) s :=
    ((h.frozen hm hd s).1).prodMk (h.frozen hm hd s).2
  change z t = z 0 + ∫ s in (0:ℝ)..t, F s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hv s)
    (hc.intervalIntegrable 0 t)]
  abel

def outputCost (C E : ℝ) := 2*C*(E*C+1)+E*C^2

theorem actual.output_bound (h : actual m z) (hm : Bounds m C) (hd : ContDiff ℝ 1 m)
    (he : |level m (z 0)| ≤ E) (t : ℝ) :
    ‖output m (level m (z 0)) z t‖ ≤ outputCost C E := by
  have hC := hm.cp
  have hE := (abs_nonneg _).trans he
  have hs := (h.frozen hm hd).shell (hd.differentiable one_ne_zero) (level_shell hm (z 0)) t
  have hp : ‖(z t).2‖ ≤ E*C+1 := by
    have h₁ : ‖(z t).2‖^2 ≤ E*C := hs.trans_le
      (mul_le_mul ((le_abs_self _).trans he) (hm.upper _) (hm.pos _).le hE)
    nlinarith [sq_nonneg (‖(z t).2‖-1)]
  rw [output,rhs,Prod.norm_def]
  refine max_le ((norm_velocity hm _ _).trans
    ((mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))) ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul he (hm.force_bound _) (norm_nonneg _) hE).trans
    (le_add_of_nonneg_left (by positivity))

theorem Bounds.eventually (hm : Bounds m C) (h : convergesC1 M m) :
    ∀ᶠ i in atTop, Bounds (M i) (2*C) := by
  have hC := hm.cp
  filter_upwards [h _ (by positivity : 0 < 1/(2*C))] with i hi
  have he (x : Plane) := hm.neighbour (le_refl (1/(2*C))) (hi x)
  refine ⟨by linarith [hm.one],fun x ↦ (he x).1,fun x ↦ (he x).2.2,fun x ↦ (he x).2.1,?_⟩
  intro x
  have h₀ : 1/(2*C) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith [hm.one])
  have ht := triangle_norm (fderiv ℝ (M i) x) (fderiv ℝ m x) 0
  rw [sub_zero,sub_zero] at ht
  linarith [(hi x).2,hm.grad x,hm.one]

theorem exact_defect (hm : ∀ i, Bounds (M i) C) (hd : ∀ i, ContDiff ℝ 1 (M i))
    (hu : ∀ i, actual (M i) (Z i)) (hb : 0 < B) (he : 0 < E)
    (hz : ∀ i, ‖Z i 0‖ ≤ B) (hE : ∀ i, |level (M i) (Z i 0)| ≤ E) :
    Defect Z (fun i ↦ output (M i) (level (M i) (Z i 0)) (Z i)) (B+outputCost C E) := by
  have hC := (hm 0).cp
  have hc : 0 < outputCost C E := by unfold outputCost; positivity
  refine ⟨add_pos hb hc,fun i ↦ (hz i).trans (le_add_of_nonneg_right hc.le),
    fun i ↦ (rhs_cont (hm i) (hd i) _).comp ((hu i).cont (hm i) (hd i)),
    fun i t ↦ ((hu i).output_bound (hm i) (hd i) (hE i) t).trans
      (le_add_of_nonneg_left hb.le),?_⟩
  intro R _ ε hε
  exact Eventually.of_forall fun i t _ ↦ by
    rw [← (hu i).exact (hm i) (hd i) t,sub_self,norm_zero]
    exact hε.le

#print axioms level_shell
#print axioms level_continuous
#print axioms actual.frozen
#print axioms actual.cont
#print axioms actual.exact
#print axioms actual.output_bound
#print axioms Bounds.eventually
#print axioms exact_defect

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

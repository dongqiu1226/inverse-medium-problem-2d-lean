import Helmholtz.P1S5JetSpace

/-!
Class C. Lemma 5.5, source/main.tex 1665–1668.
Identify every limit jet by differentiating its lower components.
No derivative of the limiting field is presupposed.
-/
noncomputable section
namespace Helmholtz.P1S5Prior
open Helmholtz.Data Helmholtz.Interfaces Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1500000

def part (g : Section) (i : ℕ) (hi : i ≤ 4) (x : Plane) : Der i :=
  g x ⟨i,by omega⟩

def value (g : Section) (x : Plane) :=
  continuousMultilinearCurryFin0 ℝ Plane ℝ (part g 0 (by omega) x)

def link (i : ℕ) : Der (i+1) ≃ₗᵢ[ℝ] (Plane →L[ℝ] Der i) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℝ

def Approach (F : ℕ → Plane → ℝ) (g : Section) : Prop :=
  ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (fun n => jet (F n)) g atTop K

variable {F : ℕ → Plane → ℝ} {g : Section}

theorem Approach.project (h : Approach F g) (i : ℕ) (hi : i ≤ 4) (K : Set Plane)
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ i (F n)) (part g i hi) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK) ε he] with n hn
  intro x hx
  have hh := hn x hx
  rw [dist_eq_norm] at hh ⊢
  exact (norm_le_pi_norm (g x - jet (F n) x) ⟨i,by omega⟩).trans_lt hh

theorem Approach.derivative (h : Approach F g) (hd : ∀ n, ContDiff ℝ (4:ℕ) (F n))
    (i : ℕ) (hi : i < 4) (x : Plane) :
    HasFDerivAt (part g i hi.le) (link i (part g (i+1) hi x)) x := by
  have ht : TendstoUniformlyOn (fun n => fderiv ℝ (iteratedFDeriv ℝ i (F n)))
      (fun y => link i (part g (i+1) hi y)) atTop (ball x 1) := by
    exact (link i).isometry.uniformContinuous.comp_tendstoUniformlyOn
      ((h.project (i+1) hi _ (isCompact_closedBall x 1)).mono ball_subset_closedBall)
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball ht
    (fun n y _ => ((contDiff_nat_iff_continuous_differentiable.mp (hd n)).2 i hi y).hasFDerivAt)
    (fun y _ => (h.project i hi.le _ (isCompact_singleton (x:=y))).tendsto_at (mem_singleton y))
    (mem_ball_self one_pos)

theorem Approach.identify (h : Approach F g) (hd : ∀ n, ContDiff ℝ (4:ℕ) (F n))
    (i : ℕ) (hi : i ≤ 4) : iteratedFDeriv ℝ i (value g) = part g i hi := by
  induction i with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,value,
      LinearIsometryEquiv.symm_apply_apply]
  | succ i ih =>
    funext x
    apply (link i).injective
    change fderiv ℝ (iteratedFDeriv ℝ i (value g)) x = _
    rw [ih (by omega)]
    exact (h.derivative hd i hi x).fderiv

theorem Approach.smooth (h : Approach F g) (hd : ∀ n, ContDiff ℝ (4:ℕ) (F n)) :
    ContDiff ℝ (4:ℕ) (value g) := by
  apply contDiff_nat_iff_continuous_differentiable.mpr
  constructor
  · intro i hi
    rw [h.identify hd i hi]
    exact (continuous_apply (⟨i,by omega⟩ : Fin 5)).comp g.continuous
  intro i hi
  rw [h.identify hd i hi.le]
  exact fun x => (h.derivative hd i hi x).differentiableAt

#print axioms Approach.project
#print axioms Approach.derivative
#print axioms Approach.identify
#print axioms Approach.smooth
end Helmholtz.P1S5Prior
end

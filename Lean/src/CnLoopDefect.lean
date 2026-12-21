import CnLoopShift

/-!
Appendix A, lines 2705–2724. Integrate the true loop equation. The residual is exactly the primitive of the forcing in the momentum coordinate. Both positive and negative times are covered.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

def path (X p : ℝ → Plane) (t : ℝ) : State := (X t,p t)
def loopCost (R C : ℝ) := |R|+C+1+outputCost C 1

variable {m : Fn} {C D R P t : ℝ} {X p F : ℝ → Plane}

theorem loop_output_cont (hd : Coefficient m D) (g : Loop m R P X p F) :
    Continuous (output m 1 (path X p)) :=
  (rhs_cont (of_coefficient hd) (classical_contdiff hd) 1).comp
    (g.position.prodMk g.momentum)

theorem loop_output_bound (hm : Bounds m C) (g : Loop m R P X p F) (t : ℝ) :
    ‖output m 1 (path X p) t‖ ≤ loopCost R C := by
  have hC := hm.cp
  apply le_trans (b := outputCost C 1)
  · rw [output,rhs,Prod.norm_def,one_smul]
    unfold outputCost
    rw [one_mul,one_mul]
    refine max_le ((norm_velocity hm _ _).trans ?_) ((hm.force_bound _).trans ?_)
    · exact (mul_le_mul_of_nonneg_left (momentum_control hm g t).2
        (by positivity : 0 ≤ 2*C)).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_nonneg_left (by positivity)

theorem loop_initial (hm : Bounds m C) (g : Loop m R P X p F) :
    ‖path X p 0‖ ≤ loopCost R C := by
  have hC := hm.cp
  rw [path,Prod.norm_def]
  have hc : 0 < outputCost C 1 := by unfold outputCost; positivity
  unfold loopCost
  exact max_le ((g.bounded _).trans (by linarith [le_abs_self R]))
    ((momentum_control hm g 0).2.trans (by linarith [abs_nonneg R]))

theorem loop_difference (hd : Coefficient m D) (g : Loop m R P X p F) (t : ℝ) :
    path X p t - corrected (path X p 0) (output m 1 (path X p)) t = (0,prim F t) := by
  let H := output m 1 (path X p)
  let U := fun s ↦ path X p s - corrected (path X p 0) H s - ((0:Plane),prim F s)
  have he (s : ℝ) : HasDerivAt U 0 s := by
    have hx := (g.dx s).prodMk (g.dp s)
    have hy := (prim_deriv (loop_output_cont hd g) s).const_add (path X p 0)
    have hz := (hasDerivAt_const s (0:Plane)).prodMk (prim_deriv g.cont s)
    have hv := (hx.sub hy).sub hz
    have h₀ : ((2/m (X s)) • p s,force m (X s)+F s) - output m 1 (path X p) s -
        ((0:Plane),F s) = 0 := by
      apply Prod.ext <;> simp [output,rhs,velocity,path]
    rw [h₀] at hv
    exact hv
  have hu := constant_of_zero he t
  have hz : U 0 = 0 := by simp [U,corrected,prim]
  rw [hz] at hu
  exact sub_eq_zero.mp hu

theorem remainder_bound (hd : Coefficient m D) (g : Loop m R P X p F)
    {n : ℕ} (ht : |t| ≤ (n:ℝ)*P) :
    ‖path X p t - corrected (path X p 0) (output m 1 (path X p)) t‖ ≤
      (n:ℝ) * ∫ s in (0:ℝ)..P, ‖F s‖ := by
  rw [loop_difference hd g,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact primitive_cost g ht

theorem loop_defect {M : ℕ → Fn} {D P : ℕ → ℝ} {X p F : ℕ → ℝ → Plane}
    (hm : ∀ i, Bounds (M i) C) (hd : ∀ i, Coefficient (M i) (D i))
    (g : ∀ i, Loop (M i) R (P i) (X i) (p i) (F i))
    (hs : ∀ i, shortTime C < P i)
    (he : Tendsto (fun i ↦ ∫ s in (0:ℝ)..P i, ‖F i s‖) atTop (𝓝 0)) :
    Defect (fun i ↦ path (X i) (p i))
      (fun i ↦ output (M i) 1 (path (X i) (p i))) (loopCost R C) := by
  have hC := (hm 0).cp
  refine ⟨by unfold loopCost outputCost; positivity,fun i ↦ loop_initial (hm i) (g i),
    fun i ↦ loop_output_cont (hd i) (g i),fun i ↦ loop_output_bound (hm i) (g i),?_⟩
  intro T _ ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (T / shortTime C)
  have hu : T < (n:ℝ)*shortTime C := (div_lt_iff₀ (shortTime_pos hC)).mp hn
  have hv := (he.const_mul (n:ℝ)).eventually
    (Iio_mem_nhds (show (n:ℝ)*0 < ε by simpa using hε))
  filter_upwards [hv] with i hi
  intro t ht
  have hp : |t| ≤ (n:ℝ)*P i :=
    ht.trans (hu.le.trans (mul_le_mul_of_nonneg_left (hs i).le (by positivity)))
  exact (remainder_bound (hd i) (g i) hp).trans (show
    (n:ℝ)*(∫ s in (0:ℝ)..P i, ‖F i s‖) < ε from hi).le

#print axioms loop_output_cont
#print axioms loop_output_bound
#print axioms loop_initial
#print axioms loop_difference
#print axioms remainder_bound
#print axioms loop_defect

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

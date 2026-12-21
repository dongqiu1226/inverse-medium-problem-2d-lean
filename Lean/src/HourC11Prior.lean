import HourADifference
import HourDifference

/- Appendix to the §4 argument. Produce the required full H² prior
   from the actual C¹,¹ bounds by two differences and Plancherel. -/
noncomputable section
namespace Helmholtz.Nontrapping.PhysicalPrior
open MeasureTheory Filter FourierTransform ShellGain LongChain Metric Set
open Helmholtz.Data (Medium energyError)
open Helmholtz.P1S5Kernel (direction dir_norm factor phase_limit fatou_l2)
open scoped Topology

def carrier (u : Medium) (x : Plane) : ℂ := Complex.ofRealCLM (u.n x - 1)

def C11 (M : ℝ) (u : Medium) : Prop :=
  (∀ x, ‖carrier u x‖ ≤ M) ∧ derivativeControl (carrier u) M

theorem pair_eq (u v : Medium) :
    mediumDifference u v = carrier u - carrier v := by
  funext x
  rw [Pi.sub_apply,carrier,carrier,← map_sub,sub_sub_sub_cancel_right]
  rfl

theorem pair_derivative {u v : Medium} {M : ℝ} (hu : C11 M u) (hv : C11 M v) :
    derivativeControl (mediumDifference u v) (2*M) := by
  rw [pair_eq]
  refine ⟨hu.2.1.sub hv.2.1,?_⟩
  intro x y
  rw [fderiv_sub (hu.2.1 y) (hv.2.1 y),fderiv_sub (hu.2.1 x) (hv.2.1 x),
    sub_sub_sub_comm,two_mul,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu.2.2 x y) (hv.2.2 x y))

def ballCost (M : ℝ) := Real.sqrt ((4*M)^2 * volume.real (closedBall (0:Plane) 3))

theorem supported_norm {g : Plane → ℂ} {M : ℝ} (hc : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ 4*M) (hs : ∀ x, 3 < ‖x‖ → g x = 0) :
    ∃ u : Signal, ‖u‖ ≤ ballCost M ∧ (u : Plane → ℂ) =ᵐ[volume] g := by
  let B := closedBall (0:Plane) 3
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 3)
    intro x hx
    exact hs x (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx))
  have h2 : MemLp g 2 volume := hc.memLp_of_hasCompactSupport hk
  let u : Signal := h2.toLp g
  have he : (u : Plane → ℂ) =ᵐ[volume] g := h2.coeFn_toLp
  refine ⟨u,?_,he⟩
  unfold ballCost
  apply Real.le_sqrt_of_sq_le
  rw [signal_energy]
  have hB : MeasurableSet B := measurableSet_closedBall
  have hi : Integrable (B.indicator fun _ => (4*M)^2) :=
    (integrableOn_const (isCompact_closedBall (0:Plane) 3).measure_lt_top.ne).integrable_indicator hB
  refine (integral_mono_ae (Lp.memLp u).norm.integrable_sq hi ?_).trans_eq ?_
  · filter_upwards [he] with x hx
    rw [hx]
    by_cases h : x ∈ B
    · rw [indicator_of_mem h]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    rw [indicator_of_notMem h,hs x (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h))]
    simp
  · rw [integral_indicator hB,setIntegral_const,smul_eq_mul,mul_comm]

theorem pair_energy {u v : Medium} {M : ℝ} (hm : 0 ≤ M) (hu : C11 M u) (hv : C11 M v) :
    energyError u v ^ 2 ≤ ballCost M ^ 2 := by
  obtain ⟨w,hw,hwe⟩ := supported_norm (M := M) (g := mediumDifference u v)
    (Complex.ofRealCLM.continuous.comp (u.cont.sub v.cont)) (fun x => by
      rw [pair_eq,Pi.sub_apply]
      exact (norm_sub_le _ _).trans ((add_le_add (hu.1 x) (hv.1 x)).trans (by linarith)))
    (fun x hx => by simp [mediumDifference,u.exterior x (by linarith),v.exterior x (by linarith)])
  have he : w = contrast u v := Lp.ext (hwe.trans (difference_ae u v))
  rw [contrast_norm,← he]
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

def twice (f : Plane → ℂ) (j : Fin 2) (t : ℝ) :=
  increment 1 j t (increment 1 j t f)

theorem twice_value (f : Plane → ℂ) (j : Fin 2) (t : ℝ) (x : Plane) :
    twice f j t x = (t⁻¹)^2 • (f (t • direction j + (x+t • direction j)) +
      f (-(t • direction j) + (x+t • direction j)) - 2 * f (x+t • direction j)) := by
  rw [show -(t • direction j) + (x+t • direction j) = x by abel,
      add_comm (t • direction j) (x+t • direction j)]
  simp only [twice,increment,one_mul,Complex.real_smul,Complex.ofReal_pow]
  ring

theorem twice_signal {u v : Medium} {M t : ℝ} (hm : 0 ≤ M)
    (hu : C11 M u) (hv : C11 M v) (j : Fin 2) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ w : Signal, ‖w‖ ≤ ballCost M ∧
      (w : Plane → ℂ) =ᵐ[volume] twice (mediumDifference u v) j t := by
  have hf := pair_derivative hu hv
  have hc := hf.1.continuous
  have hd : ‖t • direction j‖ = t := by
    rw [norm_smul,dir_norm,mul_one,Real.norm_of_nonneg ht.le]
  apply supported_norm
  · unfold twice increment
    fun_prop
  · intro x
    rw [twice_value,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left
      (centered_difference (by positivity) hf (x+t • direction j) (t • direction j))
      (sq_nonneg t⁻¹)).trans_eq ?_
    rw [hd]
    field_simp
    <;> ring
  · intro x hx
    have h₁ : 2 < ‖x+t • direction j‖ := by
      linarith [norm_le_norm_sub_add x (x+t • direction j),
        show ‖x - (x+t • direction j)‖ = t by rw [show ∀ a b : Plane, a-(a+b) = -b from fun _ _ => by abel,norm_neg,hd]]
    have h₂ : 1 ≤ ‖x+t • direction j+t • direction j‖ := by
      linarith [norm_le_norm_sub_add (x+t • direction j) (x+t • direction j+t • direction j),
        show ‖x+t • direction j - (x+t • direction j+t • direction j)‖ = t by
          rw [show ∀ a b : Plane, a-(a+b) = -b from fun _ _ => by abel,norm_neg,hd]]
    have out (z : Plane) (hz : 1 ≤ ‖z‖) : mediumDifference u v z = 0 := by
      simp [mediumDifference,u.exterior z hz,v.exterior z hz]
    simp only [twice,increment,out x (by linarith),out (x+t • direction j) (by linarith),
      out _ h₂,sub_zero,smul_zero]

end Helmholtz.Nontrapping.PhysicalPrior
end

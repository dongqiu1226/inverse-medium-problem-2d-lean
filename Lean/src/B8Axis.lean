import InxMoments
import WFA2Plane
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Topology Real ContDiff InnerProductSpace
namespace Helmholtz.Optimality.AngularParity.Disk.LogTail.B8
open Helmholtz.Concentration Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.WFA2
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1024

theorem component (i : Fin 2) (w : Plane) :
    inner ℝ w (axisVector i) = w i := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  fin_cases i <;> simp [axisVector]

abbrev liftF (f : Plane → ℝ) := Complex.ofRealCLM ∘ f
lemma smooth_le (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

theorem derivative_cyclic (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ℕ) (i : Fin 2) (w : Plane) :
    𝓕 (liftF (pureDerivative f j i)) w =
    (-(2*π*Complex.I))^j * (((-w i)^j:ℝ):ℂ) * 𝓕 (liftF f) w := by
  let v : Fin j → Plane := fun _ => axisVector i
  have hd : ContDiff ℝ ∞ (liftF f) := Complex.ofRealCLM.contDiff.comp hf
  have hs : HasCompactSupport (liftF f) := hc.comp_left (g:=Complex.ofRealCLM) (by simp)
  have hi (n : ℕ) (_ : (n:ℕ∞) ≤ ⊤) : Integrable (iteratedFDeriv ℝ n (liftF f)) :=
    (hd.continuous_iteratedFDeriv (smooth_le n)).integrable_of_hasCompactSupport
      (hs.iteratedFDeriv n)
  have he : 𝓕 (liftF (pureDerivative f j i)) w =
      𝓕 (iteratedFDeriv ℝ j (liftF f)) w v := by
    rw [Real.fourier_eq',Real.fourier_eq']
    rw [ContinuousMultilinearMap.integral_apply]
    · apply integral_congr_ae
      filter_upwards with x
      unfold liftF pureDerivative
      rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (smooth_le j)]
      rfl
    · apply Continuous.integrable_of_hasCompactSupport
      · exact (by fun_prop : Continuous (fun x : Plane =>
          Complex.exp ((↑(-2 * π * inner ℝ x w)) * Complex.I))).smul
          (hd.continuous_iteratedFDeriv (smooth_le j))
      · apply HasCompactSupport.intro (show IsCompact (tsupport (liftF f)) from hs)
        intro z hz
        have h0 : iteratedFDeriv ℝ j (liftF f) z = 0 := by
          by_contra hh
          exact hz (support_iteratedFDeriv_subset (𝕜:=ℝ) j hh)
        rw [h0,smul_zero]
  rw [he,Real.fourier_iteratedFDeriv (N:=⊤) hd hi (le_top : (j:ℕ∞) ≤ ⊤)]
  have hw : innerSL ℝ w (axisVector i) = w i := component i w
  simp [v,hw,Complex.real_smul,mul_assoc]

theorem density (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : ℕ) (i : Fin 2) :
    momentDensity f j i = fun ξ => ‖hat (liftF (pureDerivative f j i)) ξ‖^2 := by
  ext ξ
  obtain ⟨w,rfl⟩ : ∃ w : Plane, ξ = (2*π) • w :=
    ⟨(2*π)⁻¹ • ξ,(smul_inv_smul₀ (by positivity : 2*π ≠ 0) ξ).symm⟩
  change (((((2*π) • w : Plane) i)^2)^j * ‖hat (liftF f) ((2*π) • w)‖^2) = _
  rw [angular_scale,angular_scale,derivative_cyclic f hf hc]
  simp only [PiLp.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_I,mul_one,Complex.norm_ofNat,norm_neg,
    abs_of_pos Real.pi_pos]
  simp only [mul_pow]
  simp only [← pow_mul,Nat.mul_comm j 2]
  simp only [pow_mul,sq_abs]
  ring


theorem axis : AxisPlancherel := by
  intro f hf hz j i
  have hs : tsupport f ⊆ Metric.closedBall (0:Plane) 1 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro z h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun l => h (hz z l.le))
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport f) hs
  let g := pureDerivative f j i
  have hg : Continuous g := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Plane) ℝ
      (fun _ => axisVector i)).continuous.comp (hf.continuous_iteratedFDeriv (smooth_le j))
  have hout (x : Plane) (hx : x ∉ Metric.closedBall (0:Plane) 1) : g x = 0 := by
    have he : iteratedFDeriv ℝ j f x = 0 := by
      by_contra h
      exact hx (hs (support_iteratedFDeriv_subset (𝕜:=ℝ) j h))
    simp [g,pureDerivative,he]
  have ht : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1) hout
  have hh : HasCompactSupport (liftF g) := ht.comp_left (g:=Complex.ofRealCLM) (by simp)
  have hd : Continuous (liftF g) := Complex.ofRealCLM.continuous.comp hg
  obtain ⟨hi, he⟩ := l1_plancherel (liftF g) (hd.integrable_of_hasCompactSupport hh)
    (hd.memLp_of_hasCompactSupport hh)
  rw [density f hf hc]
  refine ⟨hi, ((show Continuous (fun x => ‖g x‖^2) from by fun_prop).integrable_of_hasCompactSupport
    (ht.comp_left (g:=fun x : ℝ => ‖x‖^2) (by simp))).restrict, he.trans ?_⟩
  unfold unitDisk
  rw [← integral_indicator (show MeasurableSet ballOne from measurableSet_ball)]
  have hb : ∀ᵐ x : Plane ∂volume, x ∉ Metric.sphere (0:Plane) 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Plane) 1
  apply integral_congr_ae
  filter_upwards [hb] with x hx
  change ‖(g x : ℂ)‖^2 = ballOne.indicator (fun y => ‖g y‖^2) x
  rw [Complex.norm_real]
  by_cases b : x ∈ ballOne
  · rw [indicator_of_mem b]
  rw [indicator_of_notMem b]
  have ho : x ∉ Metric.closedBall (0:Plane) 1 := by
    simp only [ballOne,Metric.mem_ball,Metric.mem_sphere,Metric.mem_closedBall] at b hx ⊢
    exact fun h => hx (le_antisymm h (le_of_not_gt b))
  simp [hout x ho]

#print axioms axis
end Helmholtz.Optimality.AngularParity.Disk.LogTail.B8
end

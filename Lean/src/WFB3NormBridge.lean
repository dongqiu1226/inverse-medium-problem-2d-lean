import Helmholtz.P1S5PhysicalClass

/-!
Theorem 1.2, 2097–2101. All contrasts have fixed support. Transfer
between the L∞ and L² representatives without assuming a pointwise
bound on a chosen representative. The constant is independent of the
small Hölder ball and of the forward map.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Data Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff

def supportCost : ℝ := 1 + volume.real (closedBall (0:Plane) 1) ^ ((1:ℝ)/2)

theorem supportCost_pos : 0 < supportCost := by
  unfold supportCost
  positivity

theorem energy_le_uniform (u v : Medium) :
    energyError u v ≤ supportCost * uniformError u v := by
  let B := closedBall (0:Plane) 1
  let A := uniformError u v
  have hA : 0 ≤ A := norm_nonneg _
  have hs : MeasurableSet B := measurableSet_closedBall
  have hfin : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hu : ∀ᵐ z ∂(volume : Measure Plane), ‖(u.linf-v.linf) z‖ ≤ A := by
    have h := ae_le_lpNorm_exponent_top (Lp.memLp (u.linf-v.linf))
    rwa [← toReal_eLpNorm (Lp.memLp (u.linf-v.linf)).aestronglyMeasurable,← Lp.norm_def] at h
  have he : ‖u.l2-v.l2‖ ≤ ‖indicatorConstLp 2 hs hfin A‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu,u.linf_ae,v.linf_ae,u.l2_ae,v.l2_ae,Lp.coeFn_sub u.linf v.linf,
      Lp.coeFn_sub u.l2 v.l2,@indicatorConstLp_coeFn _ _ _ 2 _ _ _ hs hfin A]
      with z hz hui hvi hu2 hv2 hi h2 hB
    rw [hi,Pi.sub_apply,hui,hvi] at hz
    rw [h2,Pi.sub_apply,hu2,hv2,hB]
    by_cases h : z ∈ B
    · rw [indicator_of_mem h,Real.norm_eq_abs A,abs_of_nonneg hA]
      exact hz
    · have h' : 1 ≤ ‖z‖ := (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h)).le
      simp only [u.exterior z h',v.exterior z h',sub_self,norm_zero]
      exact norm_nonneg _
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.norm_eq_abs,abs_of_nonneg hA] at he
  change energyError u v ≤ _ * A
  have hk : energyError u v ≤ A * volume.real B ^ ((1:ℝ)/2) := by
    simpa [energyError] using he
  unfold supportCost
  rw [add_mul,one_mul,mul_comm _ A]
  exact hk.trans (le_add_of_nonneg_left hA)

variable {l : ℕ} {β ε : ℝ} {u v : Medium}

theorem small_pointwise (hu : u ∈ smallClass l β ε) (x : Plane) :
    ‖u.n x - 1‖ ≤ ε := by
  obtain ⟨_,_,B,D,hD,hbd,hB,_⟩ := hu
  have h₀ := hB 0 (Nat.zero_le _) x
  rw [norm_iteratedFDeriv_zero] at h₀
  have hsum : B 0 ≤ ∑ j ∈ Finset.range (l+1), B j :=
    Finset.single_le_sum (f := B)
      (fun j hj => (norm_nonneg _).trans (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x))
      (Finset.mem_range.mpr (Nat.succ_pos _))
  exact h₀.trans (hsum.trans ((le_add_of_nonneg_right hD).trans hbd))

theorem small_uniform_bound (hu : u ∈ smallClass l β ε) (hv : v ∈ smallClass l β ε) :
    uniformError u v ≤ 2*ε := by
  have he := (norm_nonneg _).trans (small_pointwise hu 0)
  have h : ∀ᵐ z ∂(volume : Measure Plane), ‖(u.linf-v.linf) z‖ ≤ 2*ε := by
    filter_upwards [u.linf_ae,v.linf_ae,Lp.coeFn_sub u.linf v.linf] with z hz hw hi
    rw [hi,Pi.sub_apply,hz,hw,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (small_pointwise hu z) (small_pointwise hv z))
  unfold uniformError
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem small_energy_bound (hu : u ∈ smallClass l β ε) (hv : v ∈ smallClass l β ε) :
    energyError u v ≤ supportCost * (2*ε) :=
  (energy_le_uniform u v).trans
    (mul_le_mul_of_nonneg_left (small_uniform_bound hu hv) supportCost_pos.le)

#print axioms supportCost_pos
#print axioms energy_le_uniform
#print axioms small_pointwise
#print axioms small_uniform_bound
#print axioms small_energy_bound
end Helmholtz.P1S5Flow
end

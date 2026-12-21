import ShellDecay

/-!
An elementary L¹ bound for the weight (1+|x-y|)⁻³ without polar
coordinates. The summability exponent comes from covering the
plane by balls of radii 2ⁿ with amplitudes 8·2⁻³ⁿ.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set Metric MeasureTheory

def diskWeight (x : Plane) (n : ℕ) : Plane → ℝ :=
  (closedBall x ((2:ℝ)^n)).indicator (fun _ => 8*((1:ℝ)/8)^n)

theorem disk_nonneg (x : Plane) (n : ℕ) (y : Plane) : 0 ≤ diskWeight x n y := by
  unfold diskWeight
  by_cases h : y ∈ closedBall x ((2:ℝ)^n)
  · rw [Set.indicator_of_mem h]; positivity
  · rw [Set.indicator_of_notMem h]

theorem disk_sum (x y : Plane) : Summable (fun n => diskWeight x n y) := by
  refine Summable.of_nonneg_of_le (fun n => disk_nonneg x n y) ?_
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
      (by norm_num : (1:ℝ)/8 < 1)).mul_left 8)
  intro n
  unfold diskWeight
  by_cases h : y ∈ closedBall x ((2:ℝ)^n)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; positivity

theorem least_radius (r : ℝ) (hr : 0 ≤ r) :
    ∃ n : ℕ, r ≤ (2:ℝ)^n ∧ (2:ℝ)^n ≤ 2*(1+r) := by
  classical
  have h : ∃ n : ℕ, r ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases hn : Nat.find h with
  | zero => rw [pow_zero]; linarith
  | succ n =>
    have hn' : n < Nat.find h := by omega
    have hh : ¬ r ≤ (2:ℝ)^n := Nat.find_min h hn'
    rw [pow_succ]
    linarith

theorem disk_majorizes (x y : Plane) :
    radialTail (dist x y) ≤ ∑' n, diskWeight x n y := by
  obtain ⟨n,hn,hg⟩ := least_radius (dist x y) dist_nonneg
  have hy : y ∈ closedBall x ((2:ℝ)^n) := mem_closedBall.mpr (by rwa [dist_comm])
  refine le_trans ?_ ((disk_sum x y).le_tsum n (fun i _ => disk_nonneg x i y))
  unfold diskWeight radialTail
  rw [Set.indicator_of_mem hy]
  have h3 := pow_le_pow_left₀ (by positivity) hg 3
  have hpow : ((2:ℝ)^n)^3 = (8:ℝ)^n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [hpow,mul_pow] at h3
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem disk_integrable (x : Plane) (n : ℕ) : Integrable (diskWeight x n) := by
  have h : IntegrableOn (fun _ : Plane => 8*((1:ℝ)/8)^n) (closedBall x ((2:ℝ)^n)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact h.integrable_indicator measurableSet_closedBall


def diskArea : ℝ := (volume (closedBall (0:Plane) 1)).toReal

theorem disk_area (x : Plane) (n : ℕ) :
    (volume (closedBall x ((2:ℝ)^n))).toReal = ((2:ℝ)^n)^2 * diskArea := by
  have hr : 0 ≤ (2:ℝ)^n := by positivity
  rw [Measure.addHaar_closedBall _ _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [diskArea,Plane]

theorem disk_mass (x : Plane) (n : ℕ) :
    (∫ y, diskWeight x n y) = 8*diskArea*((1:ℝ)/2)^n := by
  unfold diskWeight
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,Measure.real,
    disk_area,smul_eq_mul]
  have he : ((2:ℝ)^n)^2 * ((1:ℝ)/8)^n = ((1:ℝ)/2)^n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    norm_num
  calc
    _ = 8*diskArea*(((2:ℝ)^n)^2 * ((1:ℝ)/8)^n) := by ring
    _ = _ := by rw [he]

theorem disk_mass_summable (x : Plane) :
    Summable (fun n => ∫ y, ‖diskWeight x n y‖) := by
  have he (n : ℕ) : (∫ y, ‖diskWeight x n y‖) = 8*diskArea*((1:ℝ)/2)^n := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (disk_nonneg x n _)]
    exact disk_mass x n
  simp_rw [he]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left _

theorem plane_tail :
    ∃ W : ℝ, 0 < W ∧ ∀ x : Plane, Integrable (fun y => radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W := by
  have ha : 0 ≤ diskArea := ENNReal.toReal_nonneg
  refine ⟨8*diskArea*2+1,by positivity,?_⟩
  intro x
  have hd := disk_integrable x
  have hs := disk_mass_summable x
  have he : (∫ y, ∑' n, diskWeight x n y) = 8*diskArea*2 := by
    rw [← integral_tsum_of_summable_integral_norm hd hs]
    simp_rw [disk_mass]
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)]
    norm_num
  have hint : Integrable (fun y => ∑' n, diskWeight x n y) := by
    have hpos : 0 < diskArea := ENNReal.toReal_pos
      (measure_closedBall_pos volume (0:Plane) zero_lt_one).ne' measure_closedBall_lt_top.ne
    by_contra h
    rw [integral_undef h] at he
    exact (show 0 < 8*diskArea*2 by positivity).ne he
  have hc : Continuous (fun y : Plane => radialTail (dist x y)) := by
    unfold radialTail
    exact continuous_const.div (by fun_prop) (by intro y; positivity)
  have hi := hint.mono_nonneg hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by unfold radialTail; positivity)
    (Filter.Eventually.of_forall (disk_majorizes x))
  refine ⟨hi,(integral_mono hi hint (disk_majorizes x)).trans ?_⟩
  exact he.trans_le (le_add_of_nonneg_right zero_le_one)

#print axioms disk_nonneg
#print axioms disk_sum
#print axioms least_radius
#print axioms disk_majorizes
#print axioms disk_integrable
#print axioms disk_area
#print axioms disk_mass
#print axioms disk_mass_summable
#print axioms plane_tail

end Helmholtz.Nontrapping.EscapeGraph
end

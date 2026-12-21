import TravelPaths

/- Extended time interval, so that subsequent local regularity is
two-sided even at the endpoints of the original chord. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set MeasureTheory Metric

abbrev J := Icc (-1/32 : ℝ) (33/32)
abbrev Space := C(↥J, Plane)
def cut (s : ℝ) : J := projIcc _ _ (by norm_num) s
theorem cut_cont : Continuous cut := continuous_projIcc (h := by norm_num)
theorem cut_eq {s : ℝ} (hs : s ∈ J) : cut s = ⟨s,hs⟩ := projIcc_of_mem _ hs
theorem insideJ {s : ℝ} (hs : s ∈ seg) : s ∈ J :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

def anti (f : Space) (t : ℝ) := ∫ s in (0:ℝ)..t, f (cut s)
theorem anti_deriv (f : Space) (t : ℝ) : HasDerivAt (anti f) (f (cut t)) t := by
  have h := f.continuous.comp cut_cont
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

def prim (f : Space) : Space where
  toFun t := anti f t
  continuous_toFun := (continuous_iff_continuousAt.mpr
    (fun t => (anti_deriv f t).continuousAt)).comp continuous_subtype_val

theorem anti_le (f : Space) (t : J) : ‖anti f t‖ ≤ ‖f‖ * |(t:ℝ)| := by
  simpa only [anti,sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(t:ℝ)) (f:=fun s => f (cut s)) (fun _ _ => f.norm_coe_le_norm _)

theorem prim_le (f : Space) : ‖prim f‖ ≤ 2 * ‖f‖ := by
  apply ((prim f).norm_le (by positivity)).mpr
  intro t
  have ht : |(t:ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  exact (anti_le f t).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (mul_comm _ _))

def integL : Space →ₗ[ℝ] Space where
  toFun := prim
  map_add' f g := by
    apply ContinuousMap.ext
    intro t
    exact intervalIntegral.integral_add
      ((f.continuous.comp cut_cont).intervalIntegrable 0 (t:ℝ))
      ((g.continuous.comp cut_cont).intervalIntegrable 0 (t:ℝ))
  map_smul' c f := by
    apply ContinuousMap.ext
    intro t
    change (∫ s in (0:ℝ)..(t:ℝ), c • f (cut s)) = c • ∫ s in (0:ℝ)..(t:ℝ), f (cut s)
    rw [intervalIntegral.integral_smul]

def integ : Space →L[ℝ] Space := integL.mkContinuous 2 prim_le
def mean (f : Space) := anti f 1
theorem mean_le (f : Space) : ‖mean f‖ ≤ ‖f‖ := by
  simpa only [mean,abs_one,mul_one] using anti_le f ⟨1,by constructor <;> norm_num⟩

def reset (f : Space) : Space := integ f - ContinuousMap.const _ (mean (integ f))

theorem reset_le (f : Space) : ‖reset f‖ ≤ 4 * ‖f‖ := by
  apply ((reset f).norm_le (by positivity)).mpr
  intro t
  refine (norm_sub_le (integ f t) (mean (integ f))).trans ?_
  have h : ‖integ f‖ ≤ 2 * ‖f‖ := prim_le f
  linarith [(integ f).norm_coe_le_norm t,mean_le (integ f)]

theorem reset_sub (f g : Space) : reset f - reset g = reset (f-g) := by
  have hm : mean (integ (f-g)) = mean (integ f) - mean (integ g) := by
    rw [map_sub]
    exact intervalIntegral.integral_sub
      (((integ f).continuous.comp cut_cont).intervalIntegrable 0 1)
      (((integ g).continuous.comp cut_cont).intervalIntegrable 0 1)
  apply ContinuousMap.ext
  intro t
  change (integ f t - mean (integ f)) - (integ g t - mean (integ g)) =
    integ (f-g) t - mean (integ (f-g))
  rw [hm,map_sub,ContinuousMap.sub_apply]
  abel

theorem reset_mean (f : Space) : mean (reset f) = 0 := by
  change (∫ s in (0:ℝ)..1, integ f (cut s) - mean (integ f)) = 0
  rw [intervalIntegral.integral_sub (μ := volume) (f := fun s => integ f (cut s)) (g := fun _ => mean (integ f))
    (((integ f).continuous.comp cut_cont).intervalIntegrable 0 1) intervalIntegrable_const]
  simp [mean,anti]

#print axioms cut_cont
#print axioms cut_eq
#print axioms insideJ
#print axioms anti_deriv
#print axioms anti_le
#print axioms prim_le
#print axioms mean_le
#print axioms reset_le
#print axioms reset_sub
#print axioms reset_mean
end Helmholtz.Concentration.BTwo.Ge.BVP
end

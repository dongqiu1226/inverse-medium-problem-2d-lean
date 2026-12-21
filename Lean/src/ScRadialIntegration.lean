import ScWindowRows

/-!
Lemma 4.3, lines 930–936. Direct dyadic integration over disks
for the weighted inverse-radius singularity. The exponent is
allowed to be any real L>1/2. No polar-coordinate system and
no assumption of L² for an unweighted Green row are needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Metric Helmholtz.Nontrapping.EscapeGraph


def geometricDisk (x : Plane) (r a C b : ℝ) (n : ℕ) : Plane → ℝ :=
  (closedBall x (r*a^n)).indicator (fun _ ↦ C*b^n)

def diskSeries (x : Plane) (r a C b : ℝ) (y : Plane) :=
  ∑' n, geometricDisk x r a C b n y

variable {r a C b : ℝ}

theorem geometric_disk_integral (hr : 0 < r) (ha : 0 < a) (x : Plane) (n : ℕ) :
    Integrable (geometricDisk x r a C b n) ∧
      (∫ y, geometricDisk x r a C b n y) = (C*r^2*diskArea)*(a^2*b)^n := by
  have hi : IntegrableOn (fun _ : Plane ↦ C*b^n) (closedBall x (r*a^n)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he : (volume (closedBall x (r*a^n))).toReal = (r*a^n)^2 * diskArea := by
    rw [Measure.addHaar_closedBall _ _ (by positivity : 0 ≤ r*a^n),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [diskArea,Plane]
  refine ⟨hi.integrable_indicator measurableSet_closedBall,?_⟩
  rw [geometricDisk,integral_indicator measurableSet_closedBall,setIntegral_const,
    Measure.real,he,smul_eq_mul,mul_pow r,← pow_mul,Nat.mul_comm n 2,pow_mul,
    mul_pow (a^2)]
  ring

theorem geometric_disk_nonneg (hc : 0 ≤ C) (hb : 0 ≤ b)
    (x y : Plane) (n : ℕ) : 0 ≤ geometricDisk x r a C b n y := by
  unfold geometricDisk
  by_cases h : y ∈ closedBall x (r*a^n)
  · rw [indicator_of_mem h]
    positivity
  · rw [indicator_of_notMem h]

theorem disk_series_mass (hr : 0 < r) (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (h : a^2*b < 1) (x : Plane) :
    Integrable (diskSeries x r a C b) ∧
      (∫ y, diskSeries x r a C b y) = C*r^2*diskArea*(1-a^2*b)⁻¹ := by
  have hi := fun n ↦ (geometric_disk_integral (C := C) (b := b) hr ha x n).1
  have he := fun n ↦ (geometric_disk_integral (C := C) (b := b) hr ha x n).2
  have hs : Summable (fun n ↦ ∫ y, ‖geometricDisk x r a C b n y‖) := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (geometric_disk_nonneg hc hb _ _ _),he]
    exact (summable_geometric_of_lt_one (by positivity) h).mul_left _
  have hmass : (∫ y, diskSeries x r a C b y) = C*r^2*diskArea*(1-a^2*b)⁻¹ := by
    unfold diskSeries
    rw [← integral_tsum_of_summable_integral_norm hi hs]
    simp_rw [he]
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) h]
  refine ⟨?_,hmass⟩
  rcases hc.eq_or_lt with hc | hc
  · subst C
    have hz : diskSeries x r a 0 b = fun _ ↦ 0 := by
      funext y
      simp [diskSeries, geometricDisk, Set.indicator]
    rw [hz]
    exact integrable_zero _ _ _
  by_contra hbad
  have hpos : 0 < diskArea := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:Plane) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hden : 0 < 1 - a^2*b := sub_pos.mpr h
  rw [integral_undef hbad] at hmass
  exact (show 0 < C*r^2*diskArea*(1-a^2*b)⁻¹ by positivity).ne hmass

theorem disk_term (hc : 0 ≤ C) (hb : 0 ≤ b) {x y : Plane} (hy : 0 < dist x y)
    (ha : a = 1/2 ∨ b < 1) (hr : 0 < r)
    (n : ℕ) (hn : dist x y ≤ r*a^n) :
    C*b^n ≤ diskSeries x r a C b y := by
  have hs : Summable (fun j ↦ geometricDisk x r a C b j y) := by
    rcases ha with h | h
    · subst a
      have ht : Tendsto (fun j : ℕ ↦ r*((1:ℝ)/2)^j) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul r
      obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hy))
      refine summable_of_ne_finset_zero (s := Finset.range N) ?_
      intro j hj
      have hu := hN j (le_of_not_gt (mt Finset.mem_range.mpr hj))
      exact indicator_of_notMem (by rw [mem_closedBall,dist_comm]; exact not_le.mpr hu) _
    · refine Summable.of_nonneg_of_le (fun i ↦ geometric_disk_nonneg hc hb _ _ _) ?_
        ((summable_geometric_of_lt_one hb h).mul_left C)
      intro i
      unfold geometricDisk
      by_cases h : y ∈ closedBall x (r*a^i)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        positivity
  have hm : y ∈ closedBall x (r*a^n) := by rw [mem_closedBall,dist_comm]; exact hn
  have ht := hs.le_tsum n (fun i _ ↦ geometric_disk_nonneg hc hb _ _ _)
  rw [geometricDisk,indicator_of_mem hm] at ht
  exact ht


def innerDisks (x : Plane) := diskSeries x 4 (1/2) 1 2

def outerDisks (x : Plane) (p : ℝ) :=
  diskSeries x 1 2 ((4:ℝ)^p) (((2:ℝ)^p)⁻¹)

theorem inner_control (x y : Plane) (hy : 0 < dist x y) (hs : dist x y ≤ 1) :
    (dist x y)⁻¹ ≤ innerDisks x y := by
  obtain ⟨n,h₁,h₂⟩ := least_radius _ (inv_nonneg.mpr hy.le)
  have h₃ : dist x y ≤ 4*((1:ℝ)/2)^n := by
    rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have h₄ := mul_le_mul_of_nonneg_left h₂ hy.le
    have h₅ : dist x y * (dist x y)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    nlinarith
  have ht := disk_term zero_le_one (by norm_num : (0:ℝ) ≤ 2) hy
    (Or.inl rfl) (by norm_num : (0:ℝ) < 4) n h₃
  exact h₁.trans (by simpa [innerDisks] using ht)

theorem exterior_ratio {p : ℝ} (hp : 2 < p) :
    (2:ℝ)^2 * ((2:ℝ)^p)⁻¹ < 1 := by
  rw [← div_eq_mul_inv,div_lt_one (by positivity),← Real.rpow_two]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp

theorem outer_control (x y : Plane) (hs : 1 ≤ dist x y) {p : ℝ} (hp : 2 < p) :
    (dist x y)^(-p) ≤ outerDisks x p y := by
  have hy := zero_lt_one.trans_le hs
  obtain ⟨n,h₁,h₂⟩ := least_radius _ hy.le
  have h₃ : (dist x y)⁻¹ ≤ 4/(2:ℝ)^n := by
    rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ hy]
    linarith
  have h₄ := Real.rpow_le_rpow (inv_nonneg.mpr hy.le) h₃ (by linarith : 0 ≤ p)
  rw [Real.inv_rpow hy.le,Real.div_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm (n:ℝ) p,
    Real.rpow_mul (by norm_num),Real.rpow_natCast,div_eq_mul_inv,← inv_pow] at h₄
  have hb : ((2:ℝ)^p)⁻¹ < 1 := by
    have h := exterior_ratio hp
    linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]
  rw [Real.rpow_neg hy.le]
  exact h₄.trans (disk_term (by positivity) (by positivity) hy
    (Or.inr hb) (by norm_num) n (by simpa using h₁))

theorem radial_integrable {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Plane,
      Integrable (fun y ↦ innerDisks x y + outerDisks x p y) ∧
      (∫ y, innerDisks x y + outerDisks x p y) ≤ C := by
  let b := ((2:ℝ)^p)⁻¹
  let u := (1:ℝ)*4^2*diskArea*(1-(1/2)^2*2)⁻¹
  let v := (4:ℝ)^p*1^2*diskArea*(1-2^2*b)⁻¹
  refine ⟨|u+v|+1,by positivity,?_⟩
  intro x
  obtain ⟨hi,he⟩ := disk_series_mass (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) < 1/2) zero_le_one (by norm_num : (0:ℝ) ≤ 2) (by norm_num) x
  obtain ⟨ho,he'⟩ := disk_series_mass zero_lt_one (by norm_num : (0:ℝ) < 2)
    (by positivity : (0:ℝ) ≤ (4:ℝ)^p) (by positivity) (exterior_ratio hp) x
  refine ⟨hi.add ho,?_⟩
  unfold innerDisks outerDisks
  rw [integral_add hi ho,he,he']
  exact (le_abs_self (u+v)).trans (le_add_of_nonneg_right zero_le_one)

#print axioms geometric_disk_integral
#print axioms geometric_disk_nonneg
#print axioms disk_series_mass
#print axioms disk_term
#print axioms inner_control
#print axioms exterior_ratio
#print axioms outer_control
#print axioms radial_integrable

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

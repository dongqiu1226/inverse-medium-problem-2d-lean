import DiskNicholson

/-!
# Two-sided Graf majorant and point-source energy on the support disk

Class C, Lemmas 5.1 and 5.8. The only additional series hypothesis is the
pointwise classical Graf identity. The low angular estimate and the entire
high-mode majorant are proved, including the sum over both signs.
For small k the factors of k in the response must be retained.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

def zigzag : ℤ ≃ ℕ where
  toFun i := if i < 0 then 2*i.natAbs-1 else 2*i.natAbs
  invFun j := if j % 2 = 0 then ((j / 2 : ℕ) : ℤ) else -(((j+1)/2 : ℕ) : ℤ)
  left_inv i := by dsimp only; split_ifs <;> omega
  right_inv j := by dsimp only; split_ifs <;> omega

theorem zigzag_bounds (i : ℤ) :
    zigzag i ≤ 2*i.natAbs ∧ 2*i.natAbs ≤ zigzag i + 1 := by
  change (if i < 0 then 2*i.natAbs-1 else 2*i.natAbs) ≤ _ ∧
    _ ≤ (if i < 0 then 2*i.natAbs-1 else 2*i.natAbs) + 1
  split <;> omega

def blockStep (W j : ℕ) : ℝ := if j < W then 1 else 0

theorem blockStep_sum (W : ℕ) : HasSum (blockStep W) (W:ℝ) := by
  induction W with
  | zero =>
    have hz : blockStep 0 = (fun _ => (0:ℝ)) := by funext; simp [blockStep]
    rw [hz,Nat.cast_zero]
    exact hasSum_zero
  | succ W ih =>
    have hs : HasSum (fun j : ℕ => if j = W then (1:ℝ) else 0) 1 := by
      first
      | exact hasSum_ite_eq' W 1
      | exact hasSum_ite_eq W 1
    rw [Nat.cast_succ]
    convert ih.add hs using 1
    funext j
    simp only [blockStep]
    split_ifs <;> norm_num <;> omega

def shellBound (x : ℝ) (i : ℤ) :=
  (Real.sqrt x)⁻¹ * (if i.natAbs ≤ cutoffIndex x then 1 else (4/5:ℝ)^i.natAbs)

theorem shell_nonneg (x : ℝ) (i : ℤ) : 0 ≤ shellBound x i := by
  unfold shellBound
  split <;> positivity

def shellSum (x : ℝ) := (Real.sqrt x)⁻¹ * (2*(cutoffIndex x : ℝ) + 11)

theorem shell_summable (x : ℝ) :
    Summable (shellBound x) ∧ (∑' i, shellBound x i) ≤ shellSum x := by
  let W := 2*cutoffIndex x + 1
  let g (j : ℕ) := blockStep W j + (9/10:ℝ)^j
  have hg : HasSum g ((W:ℝ)+10) := by
    have ht : HasSum (fun j : ℕ => (9/10:ℝ)^j) 10 := by
      have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 9/10 by norm_num)
        (show (9/10:ℝ) < 1 by norm_num)
      convert hs using 1
      norm_num
    exact (blockStep_sum W).add ht
  have hh : HasSum (fun i : ℤ => (Real.sqrt x)⁻¹ * g (zigzag i)) (shellSum x) := by
    rw [shellSum,show 2*(cutoffIndex x : ℝ) + 11 = W + (10:ℝ) by unfold W; push_cast; ring]
    exact (zigzag.hasSum_iff.mpr hg).mul_left _
  have he (i : ℤ) : shellBound x i ≤ (Real.sqrt x)⁻¹ * g (zigzag i) := by
    unfold shellBound g
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hz := zigzag_bounds i
    split
    next hi =>
      have hW : zigzag i < W := by unfold W; omega
      rw [blockStep,if_pos hW]
      exact le_add_of_nonneg_right (by positivity)
    next hi =>
      have hn : 0 ≤ blockStep W (zigzag i) := by unfold blockStep; split <;> norm_num
      refine le_trans ?_ (le_add_of_nonneg_left hn)
      calc
        _ ≤ ((9/10:ℝ)^2)^i.natAbs := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (9/10:ℝ)^(2*i.natAbs) := by rw [pow_mul]
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hz.1
  have hs := Summable.of_nonneg_of_le (shell_nonneg x) he hh.summable
  exact ⟨hs,(hs.tsum_le_tsum he hh.summable).trans_eq hh.tsum_eq⟩

theorem shell_estimate {H : Profile} (h : Nicholson H) {k x : ℝ}
    (hk : 0 < k) (hx : k ≤ x) (i : ℤ) :
    ∀ᵐ z ∂μ, ‖signedFactor H x i‖/4 * ‖radialColumns hk.le i z‖ ≤ shellBound x i := by
  by_cases hi : i.natAbs ≤ cutoffIndex x
  · rw [shellBound,if_pos hi,mul_one]
    exact low_column h hk hx i hi
  · rw [shellBound,if_neg hi]
    exact high_column h hk hx i (lt_of_not_ge hi)

theorem shell_tail (x : ℝ) (i : ℤ) (hi : cutoffIndex x < i.natAbs) :
    shellBound x i ≤ (Real.sqrt x)⁻¹ * (4/5:ℝ)^i.natAbs :=
  le_of_eq (by rw [shellBound,if_neg (not_le_of_gt hi)])

/-- Free kernel with the variable mass factor k² left to the response. -/
def pointKernel (H : Profile) (k R t : ℝ) (z : Plane) : ℂ :=
  Complex.I / 4 * H 0 (k * gap R t z)

theorem point_mem {H : Profile} (d : Relations H) (h : Nicholson H)
    {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) (t : ℝ) :
    MemLp (pointKernel H k R t) 2 μ := by
  have hr := zero_lt_one.trans_le hR
  have hm : Measurable (fun z => H 0 |k * gap R t z|) :=
    (zero_measurable d).comp (by unfold gap; fun_prop : Measurable (fun z => k * gap R t z))
  have he : pointKernel H k R t =
      (fun z => Complex.I/4 * H 0 |k * gap R t z|) := by
    funext z
    rw [abs_of_nonneg (mul_nonneg hk.le (show 0 ≤ gap R t z from norm_nonneg _))]
    <;> rfl
  have hm' : Measurable (pointKernel H k R t) := by
    rw [he]
    exact measurable_const.mul hm
  refine MemLp.of_bound hm'.aestronglyMeasurable
    (‖Complex.I / 4‖ * (2 / Real.sqrt (k * (R/2)))) ?_
  filter_upwards [domain_ae] with z hz
  have he₁ := mul_le_mul_of_nonneg_left (gap_bounded hR t hz).2 hk.le
  have hp : 0 < k * (R/2) := by positivity
  rw [pointKernel,norm_mul]
  exact mul_le_mul_of_nonneg_left ((zero_decay h (hp.trans_le he₁)).trans
    (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hp)
      (Real.sqrt_le_sqrt he₁))) (norm_nonneg _)

def pointState {H : Profile} (d : Relations H) (h : Nicholson H)
    {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) (t : ℝ) : State :=
  (point_mem d h hk hR t).toLp (pointKernel H k R t)

theorem point_value {H : Profile} (d : Relations H) (h : Nicholson H)
    {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) (t : ℝ) :
    ∀ᵐ z ∂μ, pointState d h hk hR t z = pointKernel H k R t z :=
  (point_mem d h hk hR t).coeFn_toLp

/-- Scalar equality to check against Graf's formula. It contains no bound,
response, integrated projection, truncation or medium. -/
def ScalarGraf (H : Profile) (k R : ℝ) : Prop :=
  ∀ t : ℝ, ∀ z ∈ domain, HasSum
    (fun i : ℤ => character (-i) t *
      (Complex.I/4 * signedFactor H (k*R) i * cylindrical k i z))
    (pointKernel H k R t z)

theorem point_series {H : Profile} (d : Relations H) (h : Nicholson H)
    {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) (hg : ScalarGraf H k R) (t : ℝ) :
    ∀ᵐ z ∂μ, HasSum (fun i : ℤ => character (-i) t *
      (Complex.I/4 * signedFactor H (k*R) i * radialColumns hk.le i z))
      (pointState d h hk hR t z) := by
  have hc : ∀ᵐ z ∂μ, ∀ i : ℤ, radialColumns hk.le i z = cylindrical k i z :=
    ae_all_iff.mpr (column_cylindrical hk.le)
  filter_upwards [domain_ae,hc,point_value d h hk hR t] with z hz hs hv
  simp_rw [hs,hv]
  exact hg t z hz

def remainderCost (k x : ℝ) (B : Response State) :=
  2*k * responseBound B * (μ.real univ)^2 * (Real.sqrt x)⁻¹ *
    (4/5:ℝ)^cutoffIndex x * shellSum x ^ 3

theorem disk_graf_energy {H : Profile} (d : Relations H) (h : Nicholson H)
    {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) (hg : ScalarGraf H k R)
    (B : Response State) :
    k * areaEnergy (measurement B (pointState d h hk hR) (pointState d h hk hR) 1) ≤
    8*π * areaEnergy (measurement B (negativeWave k) (positiveWave k) (farPrefactor k))
      + remainderCost k (k*R) B := by
  have hx : k ≤ k*R := le_mul_of_one_le_right hk.le hR
  obtain ⟨h₁,h₂⟩ := shell_summable (k*R)
  have h₃ := graf_energy B h₁ (shell_nonneg (k*R)) (shell_estimate h hk hx)
    (point_series d h hk hR hg) (expansion_negative hk.le) (expansion_positive hk.le)
    hk (low_cutoff h hk hx) (show 0 ≤ (Real.sqrt (k*R))⁻¹ by positivity)
    (show 0 ≤ (4/5:ℝ) by norm_num) (by norm_num) (shell_tail (k*R))
  rw [show lowBound 16 = 8*π by unfold lowBound; ring] at h₃
  refine h₃.trans (add_le_add le_rfl ?_)
  unfold remainderCost
  have hs : 0 ≤ ∑' i, shellBound (k*R) i := tsum_nonneg (shell_nonneg _)
  have hb : 0 ≤ responseBound B := sq_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h₂ 3) (by positivity)

theorem remainder_simplify {k x : ℝ} (hx : 0 < x) (B : Response State) :
    remainderCost k x B =
      2*k * responseBound B * (μ.real univ)^2 * (4/5:ℝ)^cutoffIndex x *
        (2*(cutoffIndex x : ℝ) + 11)^3 / x^2 := by
  have hr := Real.sqrt_pos.mpr hx
  unfold remainderCost shellSum
  calc
    _ = 2*k * responseBound B * (μ.real univ)^2 * (4/5:ℝ)^cutoffIndex x *
        (2*(cutoffIndex x : ℝ) + 11)^3 / ((Real.sqrt x)^2)^2 := by
      field_simp <;> ring
    _ = _ := by rw [Real.sq_sqrt hx.le]

#print axioms zigzag_bounds
#print axioms blockStep_sum
#print axioms shell_nonneg
#print axioms shell_summable
#print axioms shell_estimate
#print axioms shell_tail
#print axioms point_mem
#print axioms point_value
#print axioms point_series
#print axioms disk_graf_energy
#print axioms remainder_simplify

end Helmholtz.Optimality.AngularParity.Disk
end

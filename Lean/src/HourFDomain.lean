import HourFWeyl

/-! A fixed spatial taper on the full sphere chart. It is one on the
open corridor, not merely at the two observation sections. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {r p j : ℕ} (h : LensData r p)

def centerX (r j : ℕ) := j*spacing r + spacing r/2

def domain (j : ℕ) : Set ℂ :=
  {z | |z.re-centerX r j| < 15*spacing r/16 ∧ |z.im| < 7*height h/4}

theorem height_pos : 0 < height h := half_pos (width_bounds h.positive p).1

theorem corridor_domain (j : ℕ) : corridor h j ⊆ domain h j := by
  intro z hz
  refine ⟨?_,by linarith [hz.2,height_pos h]⟩
  rw [centerX,abs_lt]
  constructor <;> linarith [hz.1.1,hz.1.2,spacing_pos r]

theorem domain_bounds (hj : j+1 < 2^r) {z : ℂ} (hz : z ∈ domain h j) :
    z.re ∈ Ioo (-(1/4)) (1/4) ∧ |z.im| < width h.w p := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz.1
  unfold centerX at h₁ h₂
  have hx := span hj
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (spacing_pos r).le
  constructor
  · constructor <;> linarith [(spacing_bound r).2,spacing_pos r]
  have hh := hz.2
  unfold height at hh
  linarith [(width_bounds h.positive p).1]

theorem domain_disk (hj : j+1 < 2^r) :
    domain h j ⊆ Metric.closedBall (0:ℂ) 2 := by
  intro z hz
  obtain ⟨hx,hy⟩ := domain_bounds h hj hz
  have hx' : |z.re| < 1/4 := abs_lt.mpr hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (by linarith [(width_bounds h.positive p).2,h.upper])

abbrev globe (r : ℕ) := fun z : ℂ => mercator (frequency r) z.re z.im

theorem domain_round (hj : j+1 < 2^r) :
    IsRound (medium h) (frequency r) (domain h j) (globe r) := by
  refine round_on h ?_ ?_ ?_
  · exact (isOpen_lt (show Continuous (fun z : ℂ => |z.re-centerX r j|) by fun_prop)
      continuous_const).inter (isOpen_lt Complex.continuous_im.abs continuous_const)
  · intro z hz
    have he : InStrip (axis 0) (axis 1) (chart.symm z) (-(1/4)) (1/4) (width h.w p) := by
      rw [InStrip,axis_coord,axis_coord]
      exact domain_bounds h hj hz
    have hp := h.full_chart.profile _ he
    rw [axis_coord,one_div,← inv_pow] at hp
    exact hp
  intro x hx y hy
  have h₁ := abs_lt.mp hx.1
  have h₂ := abs_lt.mp hy.1
  rw [abs_lt]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,spacing_pos r]

def taperX (r : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨3*spacing r/4,7*spacing r/8,by linarith [spacing_pos r],by linarith [spacing_pos r]⟩

def taperY : ContDiffBump (0:ℝ) :=
  ⟨height h,3*height h/2,height_pos h,by linarith [height_pos h]⟩

def chartCut (j : ℕ) : C(ℂ,ℝ) :=
  ⟨fun z => taperX r (z.re-centerX r j) * taperY h z.im,
    ((taperX r).continuous.comp (Complex.continuous_re.sub continuous_const)).mul
      ((taperY h).continuous.comp Complex.continuous_im)⟩

theorem chartCut_smooth (j : ℕ) : ContDiff ℝ ∞ (chartCut h j) :=
  ((taperX r).contDiff.comp (Complex.reCLM.contDiff.sub contDiff_const)).mul
    ((taperY h).contDiff.comp Complex.imCLM.contDiff)

theorem chartCut_support (j : ℕ) : tsupport (chartCut h j) ⊆ domain h j := by
  let K := {z : ℂ | |z.re-centerX r j| ≤ 7*spacing r/8 ∧ |z.im| ≤ 3*height h/2}
  have hc : IsClosed K :=
    (isClosed_le (show Continuous (fun z : ℂ => |z.re-centerX r j|) by fun_prop)
      continuous_const).inter (isClosed_le Complex.continuous_im.abs continuous_const)
  have hs : tsupport (chartCut h j) ⊆ K := by
    refine closure_minimal ?_ hc
    intro z hz
    change taperX r (z.re-centerX r j)*taperY h z.im ≠ 0 at hz
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
    constructor
    · exact le_of_not_gt (fun he => hx ((taperX r).zero_of_le_dist
        (by rw [dist_zero_right,Real.norm_eq_abs];exact he.le)))
    · exact le_of_not_gt (fun he => hy ((taperY h).zero_of_le_dist
        (by rw [dist_zero_right,Real.norm_eq_abs];exact he.le)))
  intro z hz
  have hh := hs hz
  exact ⟨hh.1.trans_lt (by linarith [spacing_pos r]),hh.2.trans_lt (by linarith [height_pos h])⟩

theorem chartCut_one {z : ℂ} (hz : z ∈ corridor h j) : chartCut h j z = 1 := by
  have hx : |z.re-centerX r j| ≤ 3*spacing r/4 := by
    rw [abs_le,centerX]
    constructor <;> linarith [hz.1.1,hz.1.2]
  change taperX r (z.re-centerX r j) * taperY h z.im = 1
  rw [(taperX r).one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact hx),
    (taperY h).one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact hz.2.le),one_mul]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end

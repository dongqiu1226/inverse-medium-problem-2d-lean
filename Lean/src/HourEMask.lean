import HourEInverse

/-! Construct the Fourier multiplier used for the inverse estimates
from the actual differences of order l+1. All shifted copies have
frequency support inside the same disk. The high-frequency error is
bounded pointwise, with the same multiplier used later in L². -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Simple.Diff
open Helmholtz.Nontrapping (cut bump turn chart cut_unit cut_support kernel_mass
  mediumDifference difference_integrable lowPart)
open Set MeasureTheory Filter Metric FourierTransform
open scoped Real
set_option maxHeartbeats 2300000

variable {R A B : ℝ} {φ ψ f : SpectrumE} {l : ℕ} {β ε : ℝ} {a b : Medium}

theorem BandE.sub (h : BandE φ A R) (g : BandE ψ B R) : BandE (φ-ψ) (A+B) R :=
  ⟨add_nonneg h.pos g.pos,h.meas.sub g.meas,
    fun ξ => (norm_sub_le _ _).trans (add_le_add (h.size ξ) (g.size ξ)),
    fun ξ hx => by simp [h.support ξ hx,g.support ξ hx]⟩

theorem BandE.add (h : BandE φ A R) (g : BandE ψ B R) : BandE (φ+ψ) (A+B) R :=
  ⟨add_nonneg h.pos g.pos,h.meas.add g.meas,
    fun ξ => (norm_add_le _ _).trans (add_le_add (h.size ξ) (g.size ξ)),
    fun ξ hx => by simp [h.support ξ hx,g.support ξ hx]⟩

def samplesE (R : ℝ) : ℕ → ℕ → SpectrumE
  | 0,j => fun ξ => cut ((R/j)⁻¹ • ξ)
  | n+1,j => samplesE R n j - samplesE R n (j+1)

def totalE (R : ℝ) : ℕ → SpectrumE
  | 0 => 0
  | n+1 => totalE R n + samplesE R n 1

def maskE (l : ℕ) (R : ℝ) := totalE R (l+1)

theorem samplesE_band (hr : 0 < R) (n j : ℕ) (hj : 0 < j) :
    BandE (samplesE R n j) (2^n) R := by
  induction n generalizing j with
  | zero =>
    have h : (1:ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
    have hp : 0 < R/j := by positivity
    have hc : Continuous cut := bump.continuous
    rw [samplesE,pow_zero]
    refine ⟨zero_le_one,(hc.comp ((continuous_const (y := (R/(j:ℝ))⁻¹)).smul (continuous_id (X := Plane)))).measurable,
      fun _ => cut_unit _,?_⟩
    intro ξ hξ
    refine cut_support hp _ ?_
    rw [mul_smul,smul_inv_smul₀ hp.ne',mem_ball,dist_zero_right,chart.norm_map,
      norm_smul,Real.norm_of_nonneg (by unfold turn; positivity),not_lt]
    have hj' := div_le_self hr.le h
    have ht : 2 ≤ turn := by unfold turn; linarith [Real.pi_gt_three]
    exact mul_le_mul ht (hj'.trans hξ) hp.le (by linarith)
  | succ n ih =>
    rw [samplesE,pow_succ,mul_two]
    exact (ih j hj).sub (ih (j+1) (Nat.succ_pos _))

theorem totalE_band (hr : 0 < R) (n : ℕ) : BandE (totalE R n) (2^n) R := by
  induction n with
  | zero =>
    rw [totalE,pow_zero]
    exact ⟨zero_le_one,measurable_const,by simp,by simp⟩
  | succ n ih =>
    rw [totalE,pow_succ,mul_two]
    exact ih.add (samplesE_band hr n 1 one_pos)

theorem samplesE_repr (hr : 0 < R) (hi : Integrable f) (n j : ℕ) (hj : 0 < j) :
    Integrable (samplesE R n j*𝓕 f) ∧
    ∀ x, inverseE (samplesE R n j*𝓕 f) x = (average f x R n j).re := by
  induction n generalizing j with
  | zero =>
    have hp : 0 < R/j := by positivity
    change Integrable (slice f (R/j)) ∧
      ∀ x, inverseE (slice f (R/j)) x = (average f x R 0 j).re
    refine ⟨(slice_cont hi _).integrable_of_hasCompactSupport (slice_compact hp f),?_⟩
    intro x
    rw [inverseE,← to_slice hi hp,Helmholtz.Simple.Diff.average,integrand_zero _ _ _ hj] <;> rfl
  | succ n ih =>
    obtain ⟨h₁,hx⟩ := ih j hj
    obtain ⟨h₂,hy⟩ := ih (j+1) (Nat.succ_pos _)
    rw [samplesE,sub_mul]
    refine ⟨h₁.sub h₂,?_⟩
    intro x
    rw [inverseE_sub h₁ h₂,hx,hy,avg_succ hi _ hr,Complex.sub_re]

theorem totalE_repr (hr : 0 < R) (hi : Integrable f) (n : ℕ) :
    Integrable (totalE R n*𝓕 f) ∧ ∀ x, inverseE (totalE R n*𝓕 f) x =
      (f x).re - (average f x R n 0).re := by
  induction n with
  | zero =>
    rw [totalE,zero_mul]
    refine ⟨integrable_zero _ _ _,?_⟩
    intro x
    simp [inverseE,Real.fourierInv_eq_fourier_neg,Real.fourier_eq,
      Helmholtz.Simple.Diff.average,Helmholtz.Simple.Diff.integrand,Helmholtz.Simple.Diff.step,integral_mul_const,kernel_mass]
  | succ n ih =>
    obtain ⟨h₁,hx⟩ := ih
    obtain ⟨h₂,hy⟩ := samplesE_repr hr hi n 1 one_pos
    rw [totalE,add_mul]
    refine ⟨h₁.add h₂,?_⟩
    intro x
    rw [inverseE_add h₁ h₂,hx,hy,avg_succ hi _ hr,Complex.sub_re]
    simp only [Nat.zero_add]
    ring

def highPriceE (l : ℕ) (ε : ℝ) := 2*ε*cost l

theorem highPriceE_nn (l : ℕ) (he : 0 ≤ ε) : 0 ≤ highPriceE l ε :=
  mul_nonneg (by positivity) (cost_nonneg _)

theorem maskE_error (hr : 0 < R) (hb : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε)
    (ha : a ∈ regular l β ε) (hb' : b ∈ regular l β ε) (x : Plane) :
    |a.n x - b.n x - inverseE (maskE l R*𝓕 (mediumDifference a b)) x| ≤
      highPriceE l ε*R^(-((l:ℝ)+β)) := by
  rw [maskE,(totalE_repr hr (difference_integrable a b) (l+1)).2 x]
  change |a.n x-b.n x-(a.n x-b.n x-_)| ≤ _
  rw [sub_sub_cancel]
  refine (Complex.abs_re_le_norm _).trans ((avg_small hb ht he hr ha hb' x).trans_eq ?_)
  unfold highPriceE
  ring

end Helmholtz.Simple.Upper
end

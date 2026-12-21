import HourBRiesz

/-! main.tex 1989–1995, 2006–2011. Keep the Cartesian probe center
arbitrary. Polar integration is around that center, not the origin. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Paper.Schur
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open MeasureTheory Filter Set Metric
open scoped Real

def kernelEnvelope (R r : ℝ) := R^3 / (1+R*r)^3

theorem envelope_mass {R : ℝ} (hr : 0 < R) :
    Integrable (fun x : Plane ↦ kernelEnvelope R ‖x‖) ∧
    (∫ x : Plane, kernelEnvelope R ‖x‖) ≤ 2*polarFactor*R := by
  have ht := inv_pos.mpr hr
  obtain ⟨hi₁,hb₁⟩ := below_mass ht (show (-1:ℝ) < 0 by norm_num)
  obtain ⟨hi₂,hb₂⟩ := above_mass ht (show (-2:ℝ) < -1 by norm_num)
  let w := fun r ↦ below R⁻¹ 0 r + above R⁻¹ (-2) r
  have hw : Integrable w := hi₁.fun_add hi₂
  have hm : (∫ r, w r) = 2 := by
    unfold w
    rw [integral_add hi₁ hi₂,hb₁,hb₂]
    norm_num
  have hn (r : ℝ) : 0 ≤ w r := add_nonneg (below_nonneg ht _) (above_nonneg ht _)
  have hb (r : ℝ) (h : 0 < r) : r * kernelEnvelope R r ≤ R*w r := by
    rcases lt_or_ge r R⁻¹ with hl|hl
    · have he : below R⁻¹ 0 r = R := by
        rw [below,indicator_of_mem (show r ∈ Ioo 0 R⁻¹ from ⟨h,hl⟩)]
        simp
      have hq : kernelEnvelope R r ≤ R^3 :=
        div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
      calc
        _ ≤ R⁻¹*R^3 := mul_le_mul hl.le hq (by unfold kernelEnvelope; positivity) ht.le
        _ = R*below R⁻¹ 0 r := by rw [he]; field_simp
        _ ≤ R*w r := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (above_nonneg ht _)) hr.le
    · have he : above R⁻¹ (-2) r = (r^2)⁻¹ / R := by
        rw [above,indicator_of_mem (mem_Ici.mpr hl),Real.rpow_neg h.le,
          show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg ht.le,Real.rpow_one,inv_inv]
        norm_num
      calc
        _ ≤ r * (R^3 / (R*r)^3) := by
          apply mul_le_mul_of_nonneg_left _ h.le
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 3)
        _ = R*above R⁻¹ (-2) r := by rw [he]; field_simp
        _ ≤ R*w r := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (below_nonneg ht _)) hr.le
  obtain ⟨hi,hq⟩ := plane_polar_bound (g:=kernelEnvelope R)
    (by unfold kernelEnvelope; fun_prop) (fun r h ↦ by unfold kernelEnvelope; positivity)
    (hw.const_mul R) (fun r ↦ mul_nonneg hr.le (hn r)) hb
  rw [integral_const_mul,hm] at hq
  exact ⟨hi,hq.trans_eq (by ring)⟩

def massCost (A : ℝ) := (1+2*polarFactor)*A

theorem massCost_nonneg {A : ℝ} (ha : 0 ≤ A) : 0 ≤ massCost A := by
  have := polar_nonneg
  unfold massCost
  positivity

theorem centered_probe {g : Scalar} {x : Plane} {R A : ℝ} (hr : 0 < R) (ha : 0 ≤ A)
    (hc : Continuous g) (hen : ∀ y, |g y| ≤ A*kernelEnvelope R ‖x-y‖) :
    Integrable g ∧ (∫ y, |g y|) ≤ massCost A*R ∧
    Real.sqrt (testRiesz g) ≤ probeCost (massCost A)*R^((3:ℝ)/2) := by
  obtain ⟨hi,hq⟩ := envelope_mass hr
  have hm := (hi.comp_sub_right x).const_mul A
  have he (y : Plane) : |g y| ≤ A*kernelEnvelope R ‖y-x‖ := by
    rw [norm_sub_rev]; exact hen y
  have hg : Integrable g := hm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall (fun y ↦ by rw [Real.norm_eq_abs]; exact he y))
  have h₁ : (∫ y, |g y|) ≤ massCost A*R := by
    refine (integral_mono hg.abs hm he).trans ?_
    rw [integral_const_mul,integral_sub_right_eq_self (μ:=volume)
      (fun z : Plane ↦ kernelEnvelope R ‖z‖) x]
    exact (mul_le_mul_of_nonneg_left hq ha).trans (by
      unfold massCost
      nlinarith only [mul_nonneg ha hr.le])
  have hSup (y : Plane) : |g y| ≤ massCost A * R^3 := by
    refine (hen y).trans ?_
    have hq' : kernelEnvelope R ‖x-y‖ ≤ R^3 :=
      div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    have hp := polar_nonneg
    have hm' : A ≤ massCost A := le_mul_of_one_le_left ha
      (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul hm' hq' (by unfold kernelEnvelope; positivity) (massCost_nonneg ha)
  exact ⟨hg,h₁,(probe_riesz hr (massCost_nonneg ha) hc hg h₁ hSup).2⟩

/-- Pointwise Fourier kernel and spatial cutoff. The factor multiplying
K includes the normalization of the Riesz inverse and χ/(2ω). -/
structure MultiplierProbe (D A : ℝ) where
  K : ℝ → Scalar
  W : Scalar
  cont : ∀ R : ℝ, 1 ≤ R → Continuous (K R)
  weight : Continuous W
  supp : tsupport W ⊆ ball (0:Plane) D
  decay : ∀ R : ℝ, 1 ≤ R → ∀ z, |K R z| ≤ A*kernelEnvelope R ‖z‖
  bound : ∀ y, |W y| ≤ A

def MultiplierProbe.test {D A : ℝ} (p : MultiplierProbe D A) (R : ℝ) (x y : Plane) :=
  p.K R (x-y)*p.W y

theorem MultiplierProbe.control {D A R : ℝ} (p : MultiplierProbe D A)
    (hr : 1 ≤ R) (x : Plane) :
    Continuous (p.test R x) ∧ HasCompactSupport (p.test R x) ∧
    tsupport (p.test R x) ⊆ ball (0:Plane) D ∧
    (∫ y, |p.test R x y|) ≤ massCost (A^2)*R ∧
    Real.sqrt (testRiesz (p.test R x)) ≤ probeCost (massCost (A^2))*R^((3:ℝ)/2) := by
  have hc : Continuous (p.test R x) :=
    ((p.cont R hr).comp (continuous_const.sub continuous_id)).mul p.weight
  have hs : tsupport (p.test R x) ⊆ ball (0:Plane) D := by
    refine (closure_mono ?_).trans p.supp
    intro y hy he
    exact hy (by simp [test,he])
  have hk := (isCompact_closedBall (0:Plane) D).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  have hr' := zero_lt_one.trans_le hr
  have ha := (abs_nonneg _).trans (p.bound x)
  have he (y : Plane) : |p.test R x y| ≤ A^2*kernelEnvelope R ‖x-y‖ := by
    rw [test,abs_mul]
    refine (mul_le_mul (p.decay R hr (x-y)) (p.bound y) (abs_nonneg _)
      (by unfold kernelEnvelope; positivity)).trans_eq ?_
    ring
  exact ⟨hc,hk,hs,(centered_probe hr' (sq_nonneg A) hc he).2⟩

#print axioms envelope_mass
#print axioms MultiplierProbe.control
end Helmholtz.Simple.Upper
end

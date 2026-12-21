import CompactHankel
import HourDBand
import HourDLocal

/-! Recover the uniform exterior expansion from the already used free
Green function and one-dimensional outgoing Hankel profile. -/
noncomputable section
namespace Helmholtz.HourD.Exterior
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
open Helmholtz.Data (Plane)
open Helmholtz.Acoustic (direction unit_direction demodulated expansion)
open Helmholtz.Direct.Comparison (freeKernel freeField residual)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.WaveWindow.Control (homogeneous_difference)
open Helmholtz.Paper.SmoothRows (rawForced)

def disc := closedBall (0:Plane) 1

theorem volume_rate {k : ℝ} (hk : 0 < k) {H : Radial.Profile} {F : ℝ → ℂ}
    (hp : HankelProfile 1 (H 0) F) {S : Plane → ℂ}
    (hs : Continuous S) (hz : ∀ y, 1 < ‖y‖ → S y = 0) :
    ∃ p, expansion k (freeField H k S) p := by
  obtain ⟨C,hC,hest⟩ := compact_bound hk hp.1
  let W := fun (θ s : ℝ) (y : Plane) => amplitude k F (coordinates s (direction θ) y) * S y
  have hy {y} (h : y ∈ disc) : ‖y‖ ≤ 1 := by simpa [disc] using h
  have hi (θ s : ℝ) (hs' : s ∈ Icc (0:ℝ) (1/4)) : IntegrableOn (W θ s) disc := by
    have hw : ContinuousOn (W θ s) disc := by
      apply ContinuousOn.mul _ hs.continuousOn
      apply (regular hk hp.1).continuousOn.comp
      · unfold coordinates
        fun_prop
      exact fun y h => mem_box hs' (unit_direction θ) (hy h)
    exact hw.integrableOn_compact (isCompact_closedBall _ _)
  have hn : IntegrableOn (fun y => ‖S y‖) disc :=
    hs.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨fun θ => ∫ y in disc, W θ 0 y,
    C * (∫ y in disc, ‖S y‖),mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _),?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ)] with r hr θ
  have hr' : 0 < r := by linarith
  have hr₁ : r⁻¹ ∈ Icc (0:ℝ) (1/4) := ⟨by positivity,by rw [inv_eq_one_div]; gcongr⟩
  have he : demodulated k (freeField H k S) θ r = ∫ y in disc, W θ r⁻¹ y := by
    unfold demodulated freeField
    rw [← integral_const_mul]
    have hz' (y : Plane) (h : y ∉ disc) :
        (Real.sqrt r : ℂ) * Complex.exp (-Complex.I * k * r) *
          (freeKernel H k (r • direction θ) y * S y) = 0 := by
      rw [hz y (by simpa [disc] using h),mul_zero,mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y h
    change (Real.sqrt r : ℂ) * Complex.exp (-Complex.I * k * r) *
      (freeKernel H k (r • direction θ) y * S y) = W θ r⁻¹ y
    rw [← mul_assoc,free_identity hk hp (unit_direction θ) (hy h) hr]
    <;> rfl
  rw [he,← integral_sub (hi θ _ hr₁) (hi θ 0 ⟨le_rfl,by norm_num⟩)]
  calc
    _ ≤ ∫ y in disc, C*r⁻¹ * ‖S y‖ := by
      apply norm_integral_le_of_norm_le (hn.const_mul _)
      filter_upwards [ae_restrict_mem (show MeasurableSet disc from measurableSet_closedBall)]
        with y h
      obtain ⟨_,h₁,h₂⟩ := mem_box hr₁ (unit_direction θ) (hy h)
      unfold W
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (hest _ hr₁ _ h₁ _ h₂) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

theorem exterior {H : Radial.Profile} (c : ClassicalFacts H)
    (profile : ∃ F, HankelProfile 1 (H 0) F) : ExteriorExpansion := by
  obtain ⟨F,hF⟩ := profile
  intro k hk v hv hout he
  let S : Plane → ℂ := -residual 1 k v
  have hs : Continuous S := (residual_continuous continuous_const hv).neg
  have hz (x : Plane) (hx : 1 < ‖x‖) : S x = 0 := by
    simp only [S,Pi.neg_apply,Helmholtz.Direct.Comparison.residual,Pi.one_apply,Complex.ofReal_one,mul_one,laplace_eq hv,
      he x hx,neg_zero]
  have hc : HasCompactSupport S := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1)
    exact fun x h => hz x (by simpa using h)
  obtain ⟨hr,hw,ho⟩ := c.green k hk S (hs.memLp_of_hasCompactSupport hc) hc
  have h : rawForced k 1 v S := classical_forced hv (by intro x; simp [S])
  have eq : v = freeField H k S := by
    apply sub_eq_zero.mp
    exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ hk _
      (hv.continuous.sub hr) (homogeneous_difference h hw (ae_of_all _ (fun _ => rfl)))
      ((sommerfeld_radiates hv ((outgoing_eq hv k).mp hout)).sub ho)
  rw [eq]
  exact volume_rate hk hF hs hz

#print axioms volume_rate
#print axioms exterior
end Helmholtz.HourD.Exterior
end

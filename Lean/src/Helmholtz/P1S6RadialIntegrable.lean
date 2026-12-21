import Helmholtz.P1S6RadialInverse
import Mathlib.MeasureTheory.Group.Prod

/-! Lemma 6.3, lines 2513–2555. Class C. Local integrability of the singular kernel is a consequence of the distribution identity applied to one test which is constant on a large ball. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow InnerProductSpace Laplacian Filter
variable {t : ℝ} {B : ℂ → ℂ}

theorem disk_difference {g : ℂ → ℂ} (hg : Integrable g) :
    Integrable (fun p : Disk × Disk => g (-(coordinates p.1)+coordinates p.2)) (area.prod area) := by
  let μ := Measure.map coordinates area
  have hs : Integrable (fun p : ℂ × ℂ => g (-p.1+p.2)) (μ.prod volume) :=
    (measurePreserving_prod_neg_add μ volume).integrable_comp_of_integrable (hg.comp_snd μ)
  have hm : μ ≤ volume := by rw [show μ = _ from coord_area]; exact Measure.restrict_le_self
  have hi := hs.mono_measure (Measure.prod_mono (le_refl μ) hm)
  have hp := coordinates.continuous.measurable
  unfold μ at hi
  rw [Measure.map_prod_map area area hp hp] at hi
  exact hi.comp_measurable (hp.prodMap hp)

theorem unit_envelope (hb : Fundamental B) (R : ℝ) :
    ∃ g : ℂ → ℂ, Integrable g ∧ ∀ y, ‖y‖ ≤ R → g y = B (‖y‖:ℂ) := by
  let r := 1+|R|
  have hr : 0 < r := by unfold r; positivity
  let χ : ContDiffBump (0:ℂ) := ⟨r,r+1,hr,by linarith⟩
  let φ := fun y => (χ y : ℂ)
  have hs : HasCompactSupport φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hx := hb φ (Complex.ofRealCLM.contDiff.comp χ.contDiff) hs
  have hz : φ 0 = 1 := by
    unfold φ
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le), Complex.ofReal_one]
  rw [hz] at hx
  refine ⟨fun y => -(B (‖y‖:ℂ) * kinetic 1 φ y),Integrable.neg ?_,fun y hy => ?_⟩
  · by_contra hn
    exact one_ne_zero (hx.symm.trans (integral_undef hn))
  · have hl : y ∈ Metric.ball (0:ℂ) χ.rIn := by
      rw [Metric.mem_ball,dist_zero_right]
      change ‖y‖ < 1 + |R|
      linarith [le_abs_self R]
    have he : φ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hl] with x hx'
      simp [φ,hx']
    have hd := (laplacian_congr_nhds he).eq_of_nhds
    rw [laplacian_const, Pi.zero_apply] at hd
    dsimp only
    rw [kinetic,hd,he.eq_of_nhds]
    simp

theorem radial_integrable_full (hb : Fundamental B) (ht : 0 < t) :
    Integrable (Function.uncurry (radial coordinates t B)) (area.prod area) := by
  obtain ⟨g,hg,he⟩ := unit_envelope hb (8/t)
  have hi := disk_difference (hg.comp_smul (inv_ne_zero ht.ne'))
  refine (hi.smul (t^2:ℝ)⁻¹).congr (ae_of_all _ fun p => ?_)
  have hp (x : Disk) : ‖coordinates x‖ ≤ 4 := by
    change ‖x.val‖ ≤ 4
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  have hz : ‖t⁻¹ • (-(coordinates p.1)+coordinates p.2)‖ ≤ 8/t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),add_comm,← sub_eq_add_neg,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (by linarith [hp p.1,hp p.2])) (inv_pos.mpr ht).le
  change (t^2:ℝ)⁻¹ • g _ = (t^2:ℝ)⁻¹ • B ((‖coordinates p.1-coordinates p.2‖:ℂ)/(t:ℂ))
  rw [he _ hz,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
    add_comm (-(coordinates p.1)),← sub_eq_add_neg,norm_sub_rev,
    Complex.ofReal_mul,Complex.ofReal_inv,div_eq_inv_mul]

#print axioms disk_difference
#print axioms unit_envelope
#print axioms radial_integrable_full
end Helmholtz.Instability.P1HS


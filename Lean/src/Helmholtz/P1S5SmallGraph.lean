import Helmholtz.P1S5HOne
import Helmholtz.P1S5Dyadic
import Helmholtz.P1S5Move

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
A common support and a small Lipschitz bound give a small H¹
coordinate. No differentiability of the averaged profile is assumed.
-/
noncomputable section
namespace Helmholtz.P1S5Window
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Gain MeasureTheory Metric
set_option maxHeartbeats 1200000

variable {R ε : ℝ} {v : Contrast} {f : Plane → ℝ}

theorem box_bound (hR : 0 < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Contrast, Inside R v → ∀ ε : ℝ, 0 ≤ ε →
      (∀ᵐ x ∂volume, |v x| ≤ ε) → ‖v‖ ≤ C*ε := by
  let χ : ContDiffBump (0:Plane) := ⟨R,R+1,hR,by linarith⟩
  have hm : MemLp (⇑χ) 2 volume := χ.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport
  let w : Contrast := hm.toLp _
  refine ⟨‖w‖+1,by linarith [norm_nonneg w],?_⟩
  intro v hv ε hε he
  refine le_trans (b:=‖ε • w‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [hv,he,Lp.coeFn_smul ε w,hm.coeFn_toLp] with x hx hy hz hw
    rcases le_or_gt R ‖x‖ with h|h
    · rw [hx h,norm_zero]
      exact norm_nonneg _
    rw [hz,Pi.smul_apply,smul_eq_mul,show w x = χ x from hw,χ.one_of_mem_closedBall
      (by simpa [χ,mem_closedBall] using h.le),mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hε]
    exact hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hε]
  linarith

def Confined (R : ℝ) (f : Plane → ℝ) : Prop := ∀ x, R ≤ ‖x‖ → f x = 0

theorem Confined.inside (hs : Confined R f) (he : ⇑v =ᵐ[volume] f) : Inside R v := by
  filter_upwards [he] with x hx
  intro h
  rw [hx,hs x h]

theorem Confined.sub {g : Plane → ℝ} (hs : Confined R f) (ht : Confined R g) :
    Confined R (f-g) := by
  intro x hx
  rw [Pi.sub_apply,hs _ hx,ht _ hx,sub_zero]

theorem Confined.lp (hs : Confined R f) (hf : Continuous f) :
    ∃ v : Contrast, ⇑v =ᵐ[volume] f := by
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Plane) R) (by
      intro x hx
      by_contra hn
      exact hx (hs x (not_le.mp (by simpa [mem_closedBall] using hn : ¬ ‖x‖ ≤ R)).le))
  have hm : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hc
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem small_graph (hR : 0 < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Plane → ℝ) (v : Contrast) (ε : ℝ),
      Confined R f → ⇑v =ᵐ[volume] f → 0 ≤ ε → Small f ε →
      ∃ g : State, HOneCoordinate v g ∧ ‖g‖ ≤ C*ε := by
  obtain ⟨C,hC,hb⟩ := box_bound (by linarith : 0 < R+1)
  refine ⟨2*C,by linarith,?_⟩
  intro f v ε hs he hε hf
  have hv := hs.inside he
  rw [mul_assoc]
  refine derivative_graph hv.integrable (hb v (hv.mono (by linarith)) ε hε ?_) ?_
  · filter_upwards [he] with x hx
    rw [hx]
    exact hf.1 _
  intro j t ht ht'
  let w : Contrast := t⁻¹ • inc j t v
  have hw : Inside (R+1) w := by
    filter_upwards [(hv.inc j t).mono (show R+|t| ≤ R+1 by
      rw [abs_of_pos ht]; linarith),Lp.coeFn_smul t⁻¹ (inc j t v)] with x hx hy
    intro h
    change (t⁻¹ • inc j t v) x = _
    rw [hy,Pi.smul_apply,hx h,smul_zero]
  have hw' : ∀ᵐ x ∂volume, w x = t⁻¹ * (v (x+t • direction j)-v x) := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (inc j t v),Lp.coeFn_sub (shifted j t v) v,
      shifted_ae j t v] with x hx hy hz
    change (t⁻¹ • inc j t v) x = _
    rw [hx,Pi.smul_apply,smul_eq_mul,inc,hy,Pi.sub_apply,hz]
  refine ⟨w,hw.integrable,hb w hw ε hε ?_,hw'⟩
  have hp := (measurePreserving_add_right (volume : Measure Plane) (t • direction j)).quasiMeasurePreserving
  filter_upwards [hw',he,hp.ae he] with x hx hy hz
  rw [hx,hy,hz,abs_mul,abs_inv,abs_of_pos ht]
  exact (inv_mul_le_iff₀ ht).mpr (by rw [mul_comm]; exact hf.2 j x t ht)

#print axioms box_bound
#print axioms Confined.inside
#print axioms Confined.sub
#print axioms Confined.lp
#print axioms small_graph
end Helmholtz.P1S5Window
end

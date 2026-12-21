import P1S5CanonicalSlice
import P1S5ProlongLaw

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
Push a normalized canonical ray back to the observation disk.
Minimality follows by pulling back each physical competitor.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

open Helmholtz.Concentration.BTwo.Ge
variable {B R e δ β : ℝ} {l : ℕ} {n : Medium} {u : Helmholtz.Data.Medium}
  {z w : Plane}

variable {x p : Trajectory} {g : Multiplier} {M : MetricFamily} {t : ℝ}

theorem push_law (hr : Differentiable ℝ n) (hR : 0 < R) {y v a : Plane}
    (hl : opticalLaw (familyAt (pullMetric R n) 0) y v a) :
    opticalLaw n (R • y) (R • v) (R • a) := by
  intro u
  have h := hl u
  rw [pull_gradient hr,pull_gradient hr] at h
  simp only [familyAt,pullMetric] at h
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
    map_smul,smul_eq_mul,real_inner_smul_left]
  linear_combination R * h

theorem physical_segment (hn : closeTwo n e) (he : e ≤ 1/2)
    (hb : 1 ≤ B) (hz : ‖z‖ = B) (hw : ‖w‖ = B)
    (hr : RayFamily 2 (pullMetric (3*B) n) ((3*B)⁻¹ • z) ((3*B)⁻¹ • w) x p g)
    (hc : WindowC 3 (pullMetric (3*B) n)) :
    ∃ q : SegmentRay n B, q.x 0 = z ∧ q.x 1 = w ∧
      ∀ γ, Admissible B z w γ → q.len ≤ length n γ := by
  let R := 3*B
  have hR : 0 < R := by unfold R; linarith
  let M := pullMetric R n
  let X : Arc := fun s => x s 0
  let V : Arc := fun s => velocityRay p g s 0
  have h₀ : (R • X) 0 = z := by
    change R • x 0 0 = z
    rw [(hr.2.2.2.1 0 zero_window).1]
    exact smul_inv_smul₀ hR.ne' _
  have h₁ : (R • X) 1 = w := by
    change R • x 1 0 = w
    rw [(hr.2.2.2.1 0 zero_window).2]
    exact smul_inv_smul₀ hR.ne' _
  have hm : ∀ y, 0 < M y 0 := fun y =>
    lt_of_lt_of_le (by norm_num) (hn.range he (R • y)).1
  have hd : ContDiff ℝ 2 (familyAt M 0) := hn.1.comp (dilation R).contDiff
  refine ⟨⟨R • X,R • V,R • deriv V,R * travel M (R⁻¹ • z) (R⁻¹ • w) 0,
      ?_,?_,?_,?_,by rw [h₀,hz],by rw [h₁,hw]⟩,h₀,h₁,fun _ h => pull_lower hb h n⟩
  · intro s hs
    exact (slice_position hr hs).const_smul R
  · intro s hs
    have h := slice_regular (hr.2.1.velocity hr.2.2.1) hs
    exact (h.diff (by decide)).hasDerivAt.const_smul R
  · intro s hs
    exact push_law (hn.1.differentiable (by norm_num)) hR (slice_law hr hc hm hd hs)
  intro s hs
  have h := slice_speed hr (scale_disk hb hz.le) (scale_disk hb hw.le) hm hs
  change Real.sqrt (M (x s 0) 0) * ‖R • velocityRay p g s 0‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_left_comm]
  exact congrArg (R * ·) h

theorem constant_segment (n : Medium) (hz : ‖z‖ = B) :
    ∃ q : SegmentRay n B, q.x 0 = z ∧ q.x 1 = z ∧
      ∀ γ, Admissible B z z γ → q.len ≤ length n γ := by
  refine ⟨⟨fun _ => z,fun _ => 0,fun _ => 0,0,fun _ _ => hasDerivAt_const _ _,
    fun _ _ => hasDerivAt_const _ _,?_,?_,hz,hz⟩,rfl,rfl,?_⟩
  · intro t _ u
    simp
  · intro t _
    simp
  intro γ _
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem minimal_extension (hn : closeTwo n e) (he : e ≤ 1/2)
    (hf : flatHalf n) (hb : 1 ≤ B)
    (q : SegmentRay n B) (h₀ : q.x 0 = z) (h₁ : q.x 1 = w)
    (hq : ∀ γ, Admissible B z w γ → q.len ≤ length n γ) :
    ∃ r : Minimizer n B, r.x 0 = z ∧ r.x 1 = w := by
  let r := q.extend hn he hf hb
  have hr₀ : r.x 0 = z :=
    (prolong_inside q.x q.v (show (0:ℝ) ∈ seg from ⟨le_rfl,zero_le_one⟩)).trans h₀
  have hr₁ : r.x 1 = w :=
    (prolong_inside q.x q.v (show (1:ℝ) ∈ seg from ⟨zero_le_one,le_rfl⟩)).trans h₁
  have hz : ‖z‖ = B := h₀ ▸ q.first
  have hw : ‖w‖ = B := h₁ ▸ q.last
  have hp := r.disk_path hn he hf (B:=B) (by rw [hr₀,hz]) (by rw [hr₁,hw])
  have hr : distance B (r.x 0) (r.x 1) n = r.len := by
    apply le_antisymm ((competitor hp n).trans_eq r.optical_length)
    unfold distance
    apply le_csInf
    · exact ⟨_,r.x,hp,rfl⟩
    rintro L ⟨γ,hγ,rfl⟩
    rw [hr₀,hr₁] at hγ
    exact hq _ hγ
  have ht : Admissible B z w (fun t => z + t • (w-z)) := by
    refine ⟨by fun_prop,by simp,by simp,?_⟩
    intro t ht
    have heq : z + t • (w-z) = (1-t) • z + t • w := by
      rw [smul_sub,sub_smul,one_smul]
      abel
    dsimp
    rw [heq]
    exact convex_closedBall 0 B (mem_closedBall_zero_iff.mpr hz.le) (mem_closedBall_zero_iff.mpr hw.le)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hl : r.len ≤ 4*B := by
    refine ((hq _ ht).trans (segment_length hn he z w)).trans ?_
    linarith [norm_sub_le w z]
  exact ⟨⟨r,by rw [hr₀,hz],by rw [hr₁,hw],hr,hl⟩,hr₀,hr₁⟩

#print axioms push_law
#print axioms physical_segment
#print axioms constant_segment
#print axioms minimal_extension
end Helmholtz.Concentration.P1S5Geometry
end

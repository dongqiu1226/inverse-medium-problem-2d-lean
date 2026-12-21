import WFA2Physical
import WFA2BuildVolume
import WFA2Compact

/-!
Lemma 2.2, construction of the free cut. The operator is built on the
full-plane L² space from the actual Hankel kernel. A row estimate controls
its norm at a fixed positive k. The k² weighting is removed only after
the two cutoffs are in place.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball onBall ball_ae volumeFactor ball_norm)
open Helmholtz.Optimality.AngularParity.Disk.Wide (diskMass)
namespace Helmholtz.HourD

variable {H : Profile} {k S : ℝ}

theorem free_image_eq (H : Profile) (k S : ℝ) (f : Space) (x : Plane) :
    freeImage H S k f x = (k:ℂ)^2 * freeField H k (ballSource S f) x := by
  rw [freeImage,volDisk,← integral_indicator (show MeasurableSet (ball S) from
    Metric.isOpen_ball.measurableSet),freeField,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ ball S <;> simp [freqKernel,ballSource,hy,mul_assoc]

theorem row_estimate (h : Nicholson H) (d : Relations H) (hS : 0 < S) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Plane) (f : Space),
      Integrable (fun y => freqKernel H k (x,y)*f y) (volDisk S) ∧
      ‖freeImage H S k f x‖ ≤ C*‖f‖ := by
  let A := k^4 * ‖H 0 0‖^2
  let B := k^3/4
  let D := (∫ _y, A ∂volDisk S) + B*(S*diskMass)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro x f
  have hm : Measurable (fun y => freqKernel H k (x,y)) :=
    (freqKernel_meas d hk).comp (measurable_const.prodMk measurable_id)
  have hi := row_square h d hS hk x
  obtain ⟨hj,he⟩ := disk_apply hm hi f
  obtain ⟨hi',hs⟩ := scaled_singular hS x
  have hD : (∫ y, ‖freqKernel H k (x,y)‖^2 ∂volDisk S) ≤ D := by
    calc
      _ ≤ ∫ y, A + B*‖x-y‖⁻¹ ∂volDisk S :=
        integral_mono hi ((integrable_const A).add (hi'.const_mul B))
          (fun y => freqKernel_bound h hk le_rfl (x,y))
      _ ≤ D := by
        rw [integral_add (integrable_const A) (hi'.const_mul B),integral_const_mul B]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hb)
  have hn : 0 ≤ D := (integral_nonneg (fun _ => sq_nonneg _)).trans hD
  refine ⟨hj,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,Real.sq_sqrt hn]
  exact he.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))

theorem weighted_cut (h : Nicholson H) (d : Relations H) (hg : FreeGreen H)
    (hk : 0 < k) (hS : 3/2 < S) :
    ∃ T : Resolvent, ∀ f : Space,
      (fun x => T f x) =ᵐ[volume] (ball S).indicator (freeImage H S k f) := by
  obtain ⟨C,hC,hrow⟩ := row_estimate h d (show 0 < S by linarith) hk
  have hc (f : Space) : Continuous (freeImage H S k f) := by
    simp_rw [show freeImage H S k f = fun x =>
      (k:ℂ)^2 * freeField H k (ballSource S f) x from funext (free_image_eq H k S f)]
    exact continuous_const.mul (free_outgoing hg hk hS f).continuousU
  let U := fun f : Space => onBall S (freeImage H S k f) (hc f)
  have hu (f : Space) : (fun x => U f x) =ᵐ[volume] (ball S).indicator (freeImage H S k f) :=
    ball_ae _ _ _
  have ha (f g : Space) (x : Plane) :
      freeImage H S k (f+g) x = freeImage H S k f x + freeImage H S k g x := by
    rw [freeImage,freeImage,freeImage,← integral_add (hrow x f).1 (hrow x g).1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := ball S) (Lp.coeFn_add f g)] with y hy
    rw [hy,Pi.add_apply,mul_add]
  have hs (c : ℂ) (f : Space) (x : Plane) :
      freeImage H S k (c • f) x = c * freeImage H S k f x := by
    rw [freeImage,freeImage,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := ball S) (Lp.coeFn_smul c f)] with y hy
    rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  let T : Space →ₗ[ℂ] Space :=
    { toFun := U
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hu (f+g),hu f,hu g,Lp.coeFn_add (U f) (U g)] with x h₁ h₂ h₃ h₄
        rw [h₄,Pi.add_apply,h₁,h₂,h₃]
        by_cases hx : x ∈ ball S <;> simp [hx,ha]
      map_smul' := by
        intro c f
        change U (c • f) = c • U f
        apply Lp.ext
        filter_upwards [hu (c • f),hu f,Lp.coeFn_smul c (U f)] with x h₁ h₂ h₃
        rw [h₃,Pi.smul_apply,h₁,h₂,smul_eq_mul]
        by_cases hx : x ∈ ball S <;> simp [hx,hs] }
  have hb (f : Space) : ‖T f‖ ≤ C*volumeFactor S*‖f‖ := by
    rw [mul_right_comm]
    exact ball_norm (hc f) (mul_nonneg hC (norm_nonneg f)) (fun x _ => (hrow x f).2)
  exact ⟨T.mkContinuous _ hb,hu⟩

theorem canonical_free (h : Nicholson H) (d : Relations H) (hg : FreeGreen H)
    (hk : 0 < k) (hS : 3/2 < S) : ∃ G : Resolvent, Canonical G 1 k S := by
  obtain ⟨T,hT⟩ := weighted_cut h d hg hk hS
  let z := (k:ℂ)^2
  have hz : z ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hk.ne')
  refine ⟨z⁻¹ • T,?_⟩
  intro f
  refine ⟨_,_,free_outgoing hg hk hS f,ae_of_all _ (fun _ => rfl),?_⟩
  change ∀ᵐ x : Plane, (z⁻¹ • T f : Space) x = _
  filter_upwards [Lp.coeFn_smul z⁻¹ (T f),hT f] with x hx hy
  rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  by_cases he : x ∈ ball S
  · rw [indicator_of_mem he,indicator_of_mem he,free_image_eq]
    exact inv_mul_cancel_left₀ hz _
  simp [he]

#print axioms canonical_free
end Helmholtz.HourD
end

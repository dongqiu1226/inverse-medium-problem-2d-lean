import HourDCanonical
import HourDWeak

/-!
Continuity with respect to incidence at one frequency. Extend a residual
supported on the unit disk by zero and use a larger observation disk.
The sup bound comes from the closed graph theorem for the representatives
of the already constructed cut resolvent.
-/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Radial Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)
namespace Helmholtz.HourD

variable {H : Profile} {n : Medium} {k S : ℝ} {G : Resolvent}

theorem pointwise_cut (hg : Canonical G n k S) (hS : 0 < S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Space) (u : Field), Continuous u →
    (∀ᵐ x : Plane, G f x = (ball S).indicator u x) →
    ∀ x ∈ ball S, ‖u x‖ ≤ C*‖f‖ := by
  obtain ⟨V,hV⟩ := WFA2.bounded_representatives (G := G) hS (by
    intro f
    obtain ⟨u,F,hu,_,he⟩ := hg f
    exact ⟨u,hu.continuousU,he⟩)
  refine ⟨‖V‖,norm_nonneg V,?_⟩
  intro f u hc hu
  let M := ‖V‖*‖f‖
  have ha : (fun x => ‖u x‖) =ᵐ[volume.restrict (ball S)] (fun x => min ‖u x‖ M) := by
    apply (ae_restrict_iff' (show MeasurableSet (ball S) from measurableSet_ball)).mpr
    filter_upwards [hu,hV f] with x hx hv h
    apply (min_eq_left _).symm
    rw [indicator_of_mem h] at hx
    rw [← hx,hv h]
    exact ((V f).norm_coe_le_norm _).trans (V.le_opNorm f)
  have he := Measure.eqOn_open_of_ae_eq ha Metric.isOpen_ball hc.norm.continuousOn
    (hc.norm.min continuous_const).continuousOn
  intro x hx
  exact (he hx).trans_le (min_le_right _ _)

theorem residual_continuous (hn : Continuous n) {v : Field} (hv : ContDiff ℝ 2 v) :
    Continuous (residual n k v) := by
  have he : residual n k v = fun x =>
      dx 0 (dx 0 v) x + dx 1 (dx 1 v) x + (k:ℂ)^2 * n x * v x := by
    funext x
    rw [Helmholtz.Direct.Comparison.residual,laplace_dx hv]
  rw [he]
  exact ((dx_twice_cont 0 hv).add (dx_twice_cont 1 hv)).add
    ((continuous_const.mul (Complex.continuous_ofReal.comp hn)).mul hv.continuous)

theorem direct_local (h : Nicholson H) (d : Relations H) (hg : FreeGreen H)
    (hd : HomogeneousUnique) : DirectLocal := by
  intro m hm t ht R hR
  let S := R+2
  have hS : 3/2 < S := by unfold S; linarith
  obtain ⟨T,hT,_⟩ := canonical_exists h d hg hd hm.1 hm.2.1
    (fun x hx => hm.2.2 x (by linarith)) ht hS
  obtain ⟨C,hC,hbound⟩ := pointwise_cut hT (show 0 < S by linarith)
  have hvol : 0 ≤ volumeFactor S := norm_nonneg _
  refine ⟨C*volumeFactor S+1,by positivity,?_⟩
  intro v hv hr he B hB hb x hx
  let F : Field := -residual m t v
  have hc : Continuous F := (residual_continuous hm.1.continuous hv).neg
  let f := onBall S F hc
  have hz (y : Plane) (hy : 1 < ‖y‖) : F y = 0 := by simp [F,he y hy]
  have hu : OutgoingDisk m v F t S := by
    refine ⟨ht,hS,hm.1,hm.2.1,fun y hy => hm.2.2 y (by linarith),hv.continuous,
      ?_,?_,classical_forced hv ?_,sommerfeld_radiates hv hr⟩
    · have hh : F = (ball S).indicator F := by
        funext y
        by_cases hy : y ∈ ball S
        · exact (indicator_of_mem hy _).symm
        rw [indicator_of_notMem hy]
        exact hz y (by have := le_of_not_gt (mt mem_ball.mpr hy); linarith)
      rw [hh]
      exact WaveWindow.FirstWave.CommonDisk.local_mem hc S
    · exact (disk_support hz).trans (Metric.closedBall_subset_closedBall (by linarith))
    · intro y
      simp [F]
  have hf : ∀ᵐ y : Plane, F y = (ball S).indicator (fun z => f z) y := by
    filter_upwards [ball_ae S F hc] with y hy
    by_cases h' : y ∈ ball S
    · rw [indicator_of_mem h'] at hy ⊢
      exact hy.symm
    rw [indicator_of_notMem h']
    exact hz y (by have := le_of_not_gt (mt mem_ball.mpr h'); linarith)
  have hnorm : ‖f‖ ≤ B * volumeFactor S := by
    apply ball_norm hc hB.le
    intro y _
    rcases le_or_gt ‖y‖ 1 with hy|hy
    · simpa [F] using hb y hy
    rw [hz y hy,norm_zero]
    exact hB.le
  have hx' : x ∈ ball S := mem_ball.mpr (by unfold S; linarith)
  apply (hbound f v hv.continuous (same_solution (disk_unique hd) hT hu hf) x hx').trans
  apply (mul_le_mul_of_nonneg_left hnorm hC).trans
  nlinarith

#print axioms pointwise_cut
#print axioms direct_local
end Helmholtz.HourD
end

import CnSobolevWeights

/-!
Proposition 3.3. The local algebra and extension inputs refer to arbitrary
disks and arbitrary H² functions with no medium or frequency. Establish
the applicability of both results for a common pair of actual fields.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


def DiskAlgebra : Prop :=
  ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 < B ∧ ∀ (u v : Field) (M N : ℝ),
    Htwo r u M → Htwo r v N → Htwo r (u*v) (B*M*N)

def CompactExtension : Prop :=
  ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 < D ∧ ∀ (u : Field) (M : ℝ), Htwo r u M →
    ∃ f : Field, Continuous f ∧ HasCompactSupport f ∧
      (∀ x, ‖x‖ < r → f x = u x) ∧ Sobolev 2 f (D*M)

variable {r R M N : ℝ} {u v : Field} {n m : Medium}

theorem disk_shrink (h : r ≤ R) (hu : Continuous u) : diskNorm r u ≤ diskNorm R u := by
  rw [disk_extension r hu,disk_extension R hu]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ball_ae r u hu,ball_ae R u hu] with x hx hy
  rw [hx,hy]
  by_cases hh : x ∈ ball r
  · rw [Set.indicator_of_mem hh,Set.indicator_of_mem (mem_ball.mpr
      ((mem_ball.mp hh).trans_le h))]
  · rw [Set.indicator_of_notMem hh,norm_zero]
    exact norm_nonneg _

theorem Htwo.nonneg (h : Htwo r u M) : 0 ≤ M := by
  obtain ⟨_,D,_,he⟩ := h.first
  exact (add_nonneg (add_nonneg (disk_nonneg _ _) (norm_nonneg _)) (norm_nonneg _)).trans he

theorem Htwo.restrict (h : Htwo R u M) (hr : r ≤ R) : Htwo r u M := by
  have ht (φ) (hφ : Here r φ) : Here R φ :=
    ⟨hφ.1,hφ.2.1,hφ.2.2.trans (Metric.ball_subset_ball hr)⟩
  obtain ⟨hc,D,Q,hd,hq,he⟩ := h
  refine ⟨hc,D,Q,fun i φ hφ ↦ hd i φ (ht φ hφ),fun i j φ hφ ↦ hq i j φ (ht φ hφ),?_⟩
  unfold jetNorm at he ⊢
  linarith only [he,disk_shrink hr hc]

theorem dual_pairing (hp : PlanePlancherel) (ha : DiskAlgebra) (he : CompactExtension)
    (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : Medium, OriginalMedium n → OriginalMedium m →
    ∀ (u v : Field) (M N : ℝ), Htwo r u M → Htwo r v N →
      ‖pair n m u v‖ ≤ C*M*N*negative n m := by
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨B,hB,hb⟩ := ha _ hr₀
  obtain ⟨D,hD,hd⟩ := he _ hr₀
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro n m hn hm u v M N hu hv
  obtain ⟨f,hf,hs,h₀,h₁⟩ := hd _ _ (hb _ _ _ _ hu hv)
  have h₂ : pair n m u v = ∫ x, f x*contrast n m x := by
    rw [spatial_plane hn hm]
    apply integral_congr_ae
    filter_upwards with x
    rcases lt_or_ge ‖x‖ 1 with hx|hx
    · rw [h₀ x (hx.trans hr),Pi.mul_apply,contrast,contrastWeight]
      ring
    · simp [contrast,contrastWeight,hn.edge hx,hm.edge hx]
  have h₃ := hu.nonneg
  have h₄ := hv.nonneg
  rw [h₂]
  exact (dual_bound hp hn hm hf hs (by positivity) h₁).trans_eq (by ring)

#print axioms disk_shrink
#print axioms Htwo.nonneg
#print axioms Htwo.restrict
#print axioms dual_pairing

end Helmholtz.Direct.Comparison
end

import ChartReduction21
import MultiplierIdeal21

/-! Time may be sampled differently at every frequency. Unitarity
preserves all two-sided degree estimates with the original constants. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000

open Helmholtz.Optimality.AngularParity

theorem wave_inverse (H : HarmonicBasis ν) (t : ℝ) (x : Waves ν) :
    H.wave (-t) (H.wave t x) = x := by
  have eq : (H.wave (-t)).comp (H.wave t) = ContinuousLinearMap.id ℂ (Waves ν) := by
    apply H.spectral.resolution.extend
    intro j y hy
    rw [comp_apply,H.wave_degree t j y hy,map_smul,H.wave_degree (-t) j y hy,smul_smul]
    simp [HarmonicBasis.multiplier,← turn_add,turn_zero,neg_mul]
  exact DFunLike.congr_fun eq x

theorem wave_norm (H : HarmonicBasis ν) (t : ℝ) (x : Waves ν) :
    ‖H.wave t x‖ = ‖x‖ := by
  have h (s : ℝ) (y : Waves ν) : ‖H.wave s y‖ ≤ ‖y‖ :=
    ((H.wave s).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (wave_contraction H s))
  exact le_antisymm (h t x) ((congrArg norm (wave_inverse H t x)).symm.trans_le (h _ _))

theorem wave_pair (H : HarmonicBasis ν) (t : ℝ) (x y : Waves ν) :
    inner ℂ (H.wave (-t) x) y = inner ℂ x (H.wave t y) := by
  let U : Waves ν →ₗᵢ[ℂ] Waves ν := ⟨(H.wave t).toLinearMap,wave_norm H t⟩
  have hh : inner ℂ (H.wave t (H.wave (-t) x)) (H.wave t y) =
      inner ℂ (H.wave (-t) x) y := U.inner_map_map _ _
  rw [show H.wave t (H.wave (-t) x) = x by simpa using wave_inverse H (-t) x] at hh
  exact hh.symm

theorem wave_preserves (H : HarmonicBasis ν) {T : ℝ} (σ : ℕ → Icc 0 T)
    (hq : SmoothingError H.chart k Q) : SmoothingError H.chart k (transported H.chart σ Q) := by
  constructor
  · intro r
    obtain ⟨C,hC⟩ := hq.1 r
    refine ⟨C,?_⟩
    filter_upwards [hC] with n hn
    apply le_trans _ hn
    unfold transported
    refine (opNorm_comp_le _ _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (wave_contraction H _) (norm_nonneg _))
    rw [one_mul]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
      (wave_contraction H _) (norm_nonneg _)).trans_eq (mul_one _))
  intro l r
  obtain ⟨C,hC⟩ := hq.2 l r
  refine ⟨C,?_⟩
  intro n i j x hx y hy
  let t := (σ n).val
  have keep (a : ℕ) (z : Waves ν) (hz : z ∈ H.chart.D a) : H.wave t z ∈ H.chart.D a := by
    rw [H.wave_degree t a z hz]
    exact (H.chart.D a).smul_mem _ hz
  have he := hC n i j _ (keep i x hx) _ (keep j y hy)
  rw [wave_norm,wave_norm] at he
  have hw : inner ℂ (transported H.chart σ Q n x) y = inner ℂ (Q n (H.wave t x)) (H.wave t y) :=
    wave_pair H t _ _
  rwa [hw]

#print axioms wave_preserves
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

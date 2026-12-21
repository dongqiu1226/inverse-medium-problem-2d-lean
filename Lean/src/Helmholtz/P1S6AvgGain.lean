import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Helmholtz.P1S6AvgWeight

/-! Lemma 6.3, lines 2513–2555. Class C. A normalized complement gains one power of h in every symbol seminorm. Only the derivative of one order higher is used. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Cutoff
open MeasureTheory Filter
open scoped Topology

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}

variable {w : E × E → ℝ} {φ : E → ℝ} {f : ℕ → E × E → F}

theorem avg_df (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ) (i : ℕ) (t : ℝ) :
    fderiv ℝ (avg μ φ t (f i)) = avg μ φ t (fderiv ℝ (f i)) :=
  funext fun x => (avg_derivative ha hw.range hφ.integrable i t x).fderiv

theorem avg_smooth (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ) (i : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (avg μ φ t (f i)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr
      (fun x => (avg_derivative ha hw.range hφ.integrable i t x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,avg_df ha hw hφ]
    exact ⟨fun x => (avg_derivative ha hw.range hφ.integrable i t x).differentiableAt,
      by simp,ih (derivative ha)⟩

theorem delta_df (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ) (i : ℕ) (t : ℝ) :
    fderiv ℝ (delta μ φ t (f i)) = delta μ φ t (fderiv ℝ (f i)) := by
  funext x
  rw [delta,fderiv_sub ((contDiff_infty_iff_fderiv.mp (ha.1 i)).1 x)
    (avg_derivative ha hw.range hφ.integrable i t x).differentiableAt,
    avg_df ha hw hφ]
  rfl

variable [CompleteSpace F]

theorem delta_bound (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ)
    {t T : ℝ} (ht : 0 < t) (ht' : t ≤ T) (i : ℕ) (x : E × E)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ u, ‖fderiv ℝ (f i) u‖ ≤ D*w u) :
    ‖delta μ φ t (f i) x‖ ≤ (∫ y, mass φ T y ∂μ) * (D*w x*t) := by
  obtain ⟨C,hc⟩ := global_bound ha hw.range
  have he : delta μ φ t (f i) x =
      ∫ y, φ y • (f i x - f i (x-shift t y)) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (hφ.integrable.smul_const _)
      (avg_integrable hφ.integrable (ha.1 i).continuous (hc i) t x),
      integral_smul_const,hφ.unit,one_smul]
    rfl
  rw [he,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hφ.moment T).mul_const _)
  refine ae_of_all _ fun y => ?_
  rw [norm_smul]
  have hg := (contDiff_infty_iff_fderiv.mp (ha.1 i)).1
  refine (mul_le_mul_of_nonneg_left (gain_local hw hg hd h ht ht' x y)
    (norm_nonneg _)).trans_eq ?_
  unfold mass
  ring


#print axioms avg_df
#print axioms avg_smooth
#print axioms delta_df
#print axioms delta_bound
end Cutoff
end Helmholtz.Instability.P1Flow


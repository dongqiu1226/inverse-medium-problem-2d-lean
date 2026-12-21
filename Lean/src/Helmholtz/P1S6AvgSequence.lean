import Helmholtz.P1S6AvgGain

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform gain on every derivative order. The gain holds on a full bounded sequence h_i, independently of its rate of convergence to zero. -/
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
    {t : ℕ → ℝ} {T : ℝ} [CompleteSpace F]

theorem delta_jet (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ T) (n : ℕ) :
    ∃ C, ∀ i x, ‖iteratedFDeriv ℝ n (delta μ φ (t i) (f i)) x‖ ≤ C*w x*t i := by
  induction n generalizing F with
  | zero =>
    obtain ⟨D,hD,h⟩ := (derivative ha).upto (fun x => (hw.range x).1) 0
    refine ⟨(∫ y, mass φ T y ∂μ)*D,fun i x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have he (u) : ‖fderiv ℝ (f i) u‖ ≤ D*w u := by
      simpa only [norm_iteratedFDeriv_zero] using h i u 0 le_rfl
    exact (delta_bound ha hw hφ (ht i) (ht' i) i x hD he).trans_eq (by ring)
  | succ n ih =>
    obtain ⟨C,h⟩ := ih (derivative ha)
    refine ⟨C,fun i x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,delta_df ha hw hφ]
    exact h i x

theorem delta_normalized (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ T) :
    BoundedJets w (fun i => (t i)⁻¹ • delta μ φ (t i) (f i)) := by
  have hs (i : ℕ) : ContDiff ℝ ∞ (delta μ φ (t i) (f i)) :=
    (ha.1 i).sub (avg_smooth ha hw hφ i (t i))
  refine ⟨fun i => (hs i).const_smul (t i)⁻¹,fun n => ?_⟩
  obtain ⟨C,h⟩ := delta_jet ha hw hφ ht ht' n
  refine ⟨C,fun i x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (hs i) n).contDiffAt,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (ht i)).le,inv_mul_le_iff₀ (ht i),mul_comm (t i)]
  exact h i x

theorem delta_bounded (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ T) :
    BoundedJets w (fun i => delta μ φ (t i) (f i)) := by
  have hs := (delta_normalized ha hw hφ ht ht').scale
    (c:=t) (D:=T) (fun i => by rw [Real.norm_of_nonneg (ht i).le];exact ht' i)
  have he : (fun i => t i • (t i)⁻¹ • delta μ φ (t i) (f i)) =
      fun i => delta μ φ (t i) (f i) := by
    funext i
    rw [smul_inv_smul₀ (ht i).ne']
  rwa [he] at hs

theorem avg_bounded (ha : BoundedJets w f) (hw : Good w) (hφ : Density μ φ)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ T) :
    BoundedJets w (fun i => avg μ φ (t i) (f i)) := by
  have hs := (delta_bounded ha hw hφ ht ht').scale (c:=fun _ => -1) (fun _ => le_rfl)
  have he : (fun i x => f i x + ((-1:ℝ) • delta μ φ (t i) (f i)) x) =
      fun i => avg μ φ (t i) (f i) := by
    funext i x
    simp only [Pi.smul_apply,delta,Pi.sub_apply,neg_one_smul]
    abel
  rw [← he]
  exact ha.add hs


#print axioms delta_jet
#print axioms delta_normalized
#print axioms delta_bounded
#print axioms avg_bounded
end Cutoff
end Helmholtz.Instability.P1Flow


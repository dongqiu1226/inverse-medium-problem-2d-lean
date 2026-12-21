import WaveIdeal21
import GraphCriterion21
import PackedNorm21

/-! Egorov is needed only for an exact compact test. The support in
the trajectory hypothesis is its microsupport, which can be strictly
smaller than the compact set used for the symbol estimates. -/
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


def TestEgorov (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ T : ℝ, 0 < T → ∀ φ s L, Supported M D φ s L →
  ∀ W V : Set PhasePt, IsCompact W → W ⊆ V → IsOpen V → V ⊆ phaseOpen M D →
  (∀ x ∈ V, ContDiffAt ℝ ∞ (chartEnergy f) x) →
  ∀ Y : PhasePt → ℝ → PhasePt,
    (∀ x ∈ (calculus A p S k).support (packed A p k φ s),
      Backwards (chartEnergy f) T W x (Y x)) →
    ∀ σ : ℕ → Icc 0 T, ∃ ψ t K, Supported M D ψ t K ∧ K ⊆ V ∧
      SemiclassicalResidual S k (transported S σ (packed A p k φ s) - packed A p k ψ t)

theorem smoothing_reverse (h : SmoothingError S k (Q-B)) : SmoothingError S k (B-Q) := by
  have hh := smoothing_sub (smoothing_sub h h) h
  simpa using hh

theorem same_micro (h : SmoothingError S k (Q-B)) :
    (calculus A p S k).support Q = (calculus A p S k).support B := by
  exact congrArg (fun U : Set PhasePt => Uᶜ)
    (Subset.antisymm (transfer_germ h 0) (transfer_germ (smoothing_reverse h) 0))

theorem wave_on_tests (H : HarmonicBasis ν) (hk : ∀ n, 1 ≤ k n)
    (act : TestEgorov A p H.chart k) : CompactEgorov A p H.chart k := by
  intro T ht Q hq _ W V hw hv ho hd he Y hY σ
  obtain ⟨_,s,φ,L,hs,hr⟩ := hq
  rw [same_micro hr] at hY
  obtain ⟨ψ,t,K,hh,hK,hE⟩ := act T ht φ s L hs W V hw hv ho hd he Y hY σ
  refine ⟨ψ,t,K,hh,hK,?_⟩
  have hwave := wave_preserves H σ hr
  have eq : transported H.chart σ (Q - packed A p k φ s) =
      transported H.chart σ Q - transported H.chart σ (packed A p k φ s) := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp only [transported,Pi.sub_apply,sub_apply,comp_apply,map_sub]
  rw [eq] at hwave
  apply smoothing_to_residual H.spectral.resolution hk
  simpa only [sub_add_sub_cancel] using smoothing_add hwave
    (residual_to_smoothing H.spectral.resolution hk hE)

theorem egorov_criterion (H : HarmonicBasis ν) (hA : ZeroEstimate A)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0)) :
    CompactEgorov A p H.chart k ↔ TestEgorov A p H.chart k := by
  refine ⟨?_,wave_on_tests H hk⟩
  intro h T ht φ s L hs
  have ha : (calculus A p H.chart k).admissible (packed A p k φ s) :=
    packed_test hA (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz hs
  exact h T ht _ ha (live_compact ha)

#print axioms egorov_criterion
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

import FlowTube21
import CompactAction21

/-! Use a compact phase tube for the whole time interval. Only a
symbol modulo a semiclassical smoothing error is needed from Egorov.
The local product rule is used on a finite cover with a common index. -/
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


def OrdinaryComposition (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ Q B, (calculus A p S k).admissible Q → (calculus A p S k).admissible B →
    IsCompact ((calculus A p S k).support Q) →
    IdentityCover A p S k Q B →
    SemiclassicalResidual S k (restricted Q B)

theorem local_error (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (h : OrdinaryComposition A p S k) : LocalRemainder A p S k := by
  intro Q B hq hb hg
  exact residual_to_smoothing d hk (h Q B hq hb (live_compact hq) (finite_core hq hg))

def CompactEgorov (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  let Ψ := calculus A p S k
  ∀ T : ℝ, 0 < T → ∀ Q, Ψ.admissible Q → IsCompact (Ψ.support Q) →
  ∀ W V : Set PhasePt, IsCompact W → W ⊆ V → IsOpen V → V ⊆ phaseOpen M D →
  (∀ x ∈ V, ContDiffAt ℝ ∞ (chartEnergy f) x) →
  ∀ Y : PhasePt → ℝ → PhasePt,
    (∀ x ∈ Ψ.support Q, Backwards (chartEnergy f) T W x (Y x)) →
    ∀ σ : ℕ → Icc 0 T, ∃ φ s K, Supported M D φ s K ∧ K ⊆ V ∧
      SemiclassicalResidual S k (transported S σ Q - packed A p k φ s)

theorem wave_contraction (H : HarmonicBasis ν) (t : ℝ) : ‖H.chart.U t‖ ≤ 1 := by
  have bound (n j : ℕ) : ‖HarmonicBasis.multiplier t j‖ ≤ 1 :=
    HarmonicBasis.multiplier_bound t j
  exact sampled_norm (B:=fun _ => H.chart.U t) H.spectral.resolution bound
    (fun _ j x hx => H.wave_degree t j x hx) 0

theorem transport_moderate (H : HarmonicBasis ν) {T : ℝ} (σ : ℕ → Icc 0 T)
    (hq : Moderate (scale k) Q) : Moderate (scale k) (transported H.chart σ Q) := by
  obtain ⟨l,C,hC,h⟩ := hq
  refine ⟨l,C,hC,?_⟩
  filter_upwards [h] with n hn
  apply le_trans _ hn
  unfold transported
  refine (opNorm_comp_le _ _).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (wave_contraction H _) (norm_nonneg _))
  rw [one_mul]
  exact (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
    (wave_contraction H _) (norm_nonneg _)).trans_eq (mul_one _))

theorem compact_transport (H : HarmonicBasis ν) (hk : ∀ n, 1 ≤ k n)
    (dep : SmoothDependence) (h : CompactEgorov A p H.chart k) :
    HamiltonTransport H.chart (chartEnergy f) (phaseOpen M D) (calculus A p H.chart k) := by
  intro T ht Q hq V ho hv arcs σ
  obtain ⟨Y,W,hw,hwv,sol⟩ := compact_trace dep hq ht hv arcs
  obtain ⟨φ,s,K,hs,hsV,hr⟩ := h T ht Q hq (live_compact hq) W V hw hwv ho hv
    (fun x hx => energy_smooth p x (hv hx)) Y sol σ
  have he := residual_to_smoothing H.spectral.resolution hk hr
  exact ⟨⟨transport_moderate H σ hq.1,s,φ,K,hs,he⟩,
    (carrier A p H.chart k hs he).trans hsV⟩

#print axioms local_error
#print axioms compact_transport
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

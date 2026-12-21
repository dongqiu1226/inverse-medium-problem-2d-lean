import SphereDegree21
import CutTail21
import DiskPacket21
import WaveMetric21
import SpectralRule21
import ChartOutput21
import ChartLocal21

/-! The chart, degree spaces, scale, and quantizer stay fixed throughout.
The Hamiltonian used in transport is obtained from the chart metric. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
open DiskClass
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp}
set_option maxHeartbeats 3200000

def HamiltonTransport {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : SphereChart E) (g : PhasePt → ℝ) (U : Set PhasePt) (Ψ : MicrolocalClass E) :=
  ∀ T : ℝ, 0 < T → ∀ Q, Ψ.admissible Q → ∀ V, IsOpen V → V ⊆ U →
    (∀ x ∈ Ψ.support Q, HamiltonArc g T x V) →
      ∀ σ : ℕ → Icc 0 T, Ψ.admissible (transported S σ Q) ∧ Ψ.support (transported S σ Q) ⊆ V

def LocalRemainder (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ Q B, (calculus A p S k).admissible Q → (calculus A p S k).admissible B →
    (∀ x ∈ phaseOpen M D, x ∈ Germ A p S k Q 0 ∨ x ∈ Germ A p S k B 1) →
      SmoothingError S k (restricted Q B)

theorem concrete_rules (H : HarmonicBasis ν) (p : Transfer ν M a D f)
    (bg : M.Background) (hk : ∀ n, 1 ≤ k n) (ha : StrictAnti (scale k))
    (hz : Tendsto (scale k) atTop (𝓝 0)) (hA : ZeroEstimate A)
    (hw : DiskWavefront A) (packets : EuclideanPackets A)
    (mult : ParametricMultiplier H.chart k (chartEnergy f) (calculus A p H.chart k))
    (off : LocalRemainder A p H.chart k)

    (wave : HamiltonTransport H.chart (chartEnergy f) (phaseOpen M D) (calculus A p H.chart k)) :
    let Ψ := calculus A p H.chart k
    ChartSymbols M D k Ψ ∧ FunctionalSymbol H.chart M a k Ψ ∧
      ResolventProduct H.chart Ψ ∧ SeparatedDerivative H.chart k Ψ ∧
      SpatialTail f k Ψ ∧ OutputCut p k Ψ ∧ SupportProducts H.chart k Ψ ∧
      Conjugation H.chart M a D Ψ := by
  let Ψ := calculus A p H.chart k
  have ht (n) : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have sym := symbols A p H.chart k hA ht hz (packet_transfer p ht hz packets)
  have inside := confined A p H.chart k
  have err (Q B) (hq : Ψ.admissible Q) (hb : Ψ.admissible B)
      (hs : Ψ.support Q ⊆ Ψ.core B) : SmoothingError H.chart k (restricted Q B) := by
    apply off Q B hq hb
    intro x _
    exact or_iff_not_imp_left.mpr (fun hx => hs hx)
  refine ⟨sym,?_,mult.inverse hk,separated_from_degree H.spectral.resolution hk
    (fun Q B hq hb hs => degree_decay_of_smoothing H hk (err Q B hq hb hs)),
    gap_of_products A p H.chart k hA ht hz sym err,output_cut p H.chart ht ha hz hw,⟨?_,fun Q B hq hb hs => (err Q B hq hb hs).1⟩,
    conjugation_of_wave_time inside ?_⟩
  · intro χ hc hs _ C hC Q hq
    have hm := mult.fixed hc hs hC hq
    refine ⟨hm.1,?_⟩
    intro x hx he
    have hd : x.1 ∈ D := (inside Q hq (sym.inside Q hq hx)).1
    apply hm.2.2 x hx
    have hn : ∀ᶠ y : PhasePt in 𝓝 x, y.1 ∈ D :=
      continuous_fst.continuousAt.eventually (p.round.region.mem_nhds hd)
    filter_upwards [he,hn] with y hy hy'
    rwa [chart_energy bg p.round hy']
  · exact fun _ hc hs _ _ hC _ hq => (mult.fixed hc hs hC hq).2.1
  intro T hT Q hq V ho hv arcs
  exact wave T hT Q hq V ho hv (fun x hx => physical_arc bg p.round hv (arcs x hx))

#print axioms concrete_rules
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end

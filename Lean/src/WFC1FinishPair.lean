import WFC1FinishPairUnion

/-! §6.2. Recover the detector on a compact observation patch from
the low-pass Weyl kernel. The estimate on the lost component is in
the actual L² norm before applying the bilinear readout. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip

variable {r p : ℕ} {h : LensData r p} {F : ℝ → DiskOp} {A : Op ℂ LocalOp}
    {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ}
    {N k : ℕ → ℝ} {u v : ℕ → Waves area} {U : Set ℂ} {ψ φ : C(ℂ,ℝ)}

set_option maxHeartbeats 1500000 in
theorem rapid_pair_local (o : Optics F A lee B) (W : WeylLocal A) (P : PairingTheory A)
    (d : Mesh N k) (hu : Quasimode (medium h) (channelSet h) (scale k) u)
    (hv : Moderate (scale k) v)
    (hh : ∀ y ∈ WF A (scale k) u, y.1 ∈ channelSet h → ‖y.2‖ ≤ 1)
    (ho : IsOpen U) (hs : U ⊆ channelSet h)
    (hψ : ContDiff ℝ ∞ ψ) (hc : tsupport ψ ⊆ channelSet h) (he : ∀ z ∈ U, ψ z = 1)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ U)
    (hw : UniformRapid (scale k) freqBall (fun n => cross ψ φ (scale k n) (u n) (v n))) :
    Negligible (scale k) (fun n => bilinear (spatial φ (u n)) (v n)) := by
  let a := fun n => spatial ψ (u n)
  let w := applySymbol A (scale k) flatBand a
  have hsmall : tsupport ψ ⊆ Metric.closedBall (0:ℂ) 2 := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [compact_axis h (hc hz)]
  have ha : Quasimode (medium h) U (scale k) a :=
    local_cut o d (hu.restrict hs) ho hψ hsmall he
  have hsame (n : ℕ) : ∀ᵐ x ∂area, coordinates x ∈ U → u n x = a n x := by
    filter_upwards [pointwise_ae area (value ψ) (u n)] with x hx
    intro hU
    rw [show a n x = _ from hx]
    simp [value,he _ hU]
  have hr : Negligible (scale k) (fun n => spatial φ (a n - w n)) := by
    refine lowpass o W d ha ho ((closure_mono hs).trans (channel_compact h)) ?_ φ hφ hk ht
    intro y hy hz
    have hd : ‖y.1‖ < 4 := by linarith [compact_axis h (hs hz)]
    exact hh y (wavefront_cut d.pos d.anti d.zero o.loc hu.1 ha.1 ho hsame hd hz hy) (hs hz)
  have hb : Negligible (scale k) (fun n => bilinear (spatial φ (a n - w n)) (v n)) := by
    apply rapid_product d.pos hv hr
    intro n
    rw [mul_comm]
    exact bilinear_bound _ _
  have hf : Negligible (scale k) (fun n => bilinear (w n) (spatial φ (v n))) := by
    have hh (n : ℕ) := flat_pair P (d.pos n) ψ φ (u n) (v n)
    simp only [w,applySymbol,a,hh]
    exact cross_integral d.pos hw
  have heq (n : ℕ) : bilinear (spatial φ (u n)) (v n) =
      bilinear (spatial φ (a n-w n)) (v n) + bilinear (w n) (spatial φ (v n)) := by
    rw [← move_spatial,← pair_add_left,← map_add,sub_add_cancel]
    exact congrArg (fun f => bilinear f (v n)) (spatial_eq ht (hsame n))
  simp_rw [heq]
  exact hb.add hf

#print axioms rapid_pair_local
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end

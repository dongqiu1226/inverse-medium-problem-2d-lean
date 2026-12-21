import GeStationaryOriented

/-!
Lemma 5.7, lines 1905–1910. Classification C.
The lower estimate for the weighted leading quadratic form is
derived by applying Santaló to a single capped L² multiplier and
the actual ray representation.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R c : ℝ} {F : Optics} {v : Contrast}
  {n : Medium} {u : Rays} {τ : ExitTimes} {b : ℝ}
  {Q : Entry} {P : Center} {S : Set Medium} {J : Medium → Contrast → InData b}

theorem weighted_identity (hr : 1 < R) (h : Geometry F R c)
    (hn : n ∈ S) (hrep : RayRepresentation S b u τ J)
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    (hl : PolarLaw n u τ Q P (spreading F))
    (hw : Matches F c n u τ Q P) (hv : Supported v)
    (hi : finiteForm R (model F false false) v v)
    {g : InData b} (hg : ∀ᵐ q ∂incomingMeasure b, g q = weight c q*J n v q) :
    inner ℝ (J n v) g =
      32*π*Stationary.pairing (interior R) (model F false false) v v := by
  rw [adjoint_ray hn hrep hs hv g,physical_form hr hv hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [oriented_row hr h hn hrep hq hp hl hw hv hg] with x hx
  rw [hx]
  ring

theorem weighted_lower (hr : 1 < R) (h : Geometry F R c)
    (hn : n ∈ S) (hrep : RayRepresentation S b u τ J)
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    (hl : PolarLaw n u τ Q P (spreading F))
    (he : EntranceLaw n b u) (ho : Oriented F n b u τ Q P) (hv : Supported v)
    (hi : finiteForm R (model F false false) v v) :
    ‖J n v‖^2 ≤ 32*π*Stationary.pairing (interior R) (model F false false) v v := by
  obtain ⟨g,hg,hv'⟩ := weighted_datum h.1 h.2.1 (J n v)
  exact hv'.trans_eq (weighted_identity hr h hn hrep hq hp hs hl
    (entry_weight he hq ho c) hv hi hg)

#print axioms weighted_identity
#print axioms weighted_lower
end Helmholtz.Paper.Stationary.Polar
end

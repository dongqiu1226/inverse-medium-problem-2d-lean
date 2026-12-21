import WFC2Physical
import WFC3OffCone
import WFC1Zone

/-! TeX 2224–2249 and 2312–2332. The same real-coordinate lens and
oscillating copies as in the sample construction supply the complex
channel, support, gap threshold and both ordered families of labels. -/
noncomputable section
open Set Helmholtz.Data
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Model Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

theorem disk_inner (e : Plane) (z : ℂ) : inner ℝ (chart e) z = inner ℝ e (chart.symm z) := by
  rw [← chart.inner_map_map e (chart.symm z),chart.apply_symm_apply]

theorem disk_deriv (L : Model Plane) (z : ℂ) (e : Plane) :
    fderiv ℝ (diskModel L).r z (chart e) = fderiv ℝ L.r (chart.symm z) e := by
  have hd := ((L.sr.differentiable (by simp) (chart.symm z)).hasFDerivAt.comp z
    chart.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (L.r ∘ chart.symm) z (chart e) = _
  rw [hd]
  change fderiv ℝ L.r (chart.symm z) (chart.symm (chart e)) = _
  rw [chart.symm_apply_apply]

theorem disk_channel {L : Model Plane} {e d : Plane} {a b w c : ℝ}
    (hs : L.Channel e d a b w c) :
    (diskModel L).Channel (chart e) (chart d) a b w c := by
  refine ⟨(chart.norm_map _).trans hs.unit,hs.aperture,?_,?_,?_,?_⟩
  · intro z
    rw [disk_deriv]
    exact hs.small _
  · intro z hz
    rw [disk_deriv]
    apply hs.flat
    simpa only [InStrip,disk_inner] using hz
  · intro z he hd
    rw [disk_inner] at he hd
    exact hs.edge _ he hd
  · intro z hz
    have ht : chart.symm z ∈ tsupport L.χ :=
      tsupport_comp_subset_preimage L.χ chart.symm.continuous hz
    rw [InStrip,disk_inner,disk_inner]
    exact hs.patches _ ht

variable {r p : ℕ} (h : LensData r p)

theorem disk_axis (z : ℂ) : inner ℝ (chart (axis 0)) z = chart.symm z 0 := by
  rw [disk_inner,axis_coord]

theorem disk_frequency (z : ℂ) : (diskModel h.model).ℓ z = z.im := rfl

theorem disk_margin :
    (diskModel h.model).Background ∧
    (∀ z, (diskModel h.model).r z ≠ 0 → ‖z‖ ≤ 1/2) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧
      (diskModel h.model).Channel (chart (axis 0)) (chart (axis 1)) (-(1/4)) (1/4)
        (width h.w p/2) (1-4*δ) ∧
      ∀ z ∈ tsupport (diskModel h.model).χ, 1-δ/2 ≤ 1 + (diskModel h.model).r z ∧
        ∀ ξ η : ℝ, |ξ| ≤ 1-δ → ξ^2+η^2 = 1 + (diskModel h.model).r z →
          Real.sqrt δ ≤ |η| := by
  obtain ⟨δ,hδ,hu,hs,ho⟩ := h.offcone
  refine ⟨transfer_background h.background_ok,transfer_support ?_,δ,hδ,hu,disk_channel hs,?_⟩
  · intro z hz
    have hd := h.lens_inside (subset_tsupport h.model.r hz)
    rw [Metric.mem_ball,dist_zero_right] at hd
    exact hd.le
  · intro z hz
    exact ho (chart.symm z) (tsupport_comp_subset_preimage h.model.χ chart.symm.continuous hz)

def disk_pieces := pieces r h.W chart (diskModel h.model) h.W_pos rfl

theorem disk_sum (N : ℝ) (z : ℂ) :
    (diskModel h.model).Q N z =
      ∑ i ∈ Finset.range (2^r), (disk_pieces h i).Q N z :=
  pieces_sum r h.W chart (diskModel h.model) h.W_pos rfl N z

theorem disk_separated (i j : ℕ) (hj : j < i) :
    ReversedPair (chart (axis 0)) 1 (disk_pieces h i) (disk_pieces h j) ∧
    ReversedPair (chart (axis 0)) (-1) (disk_pieces h j) (disk_pieces h i) :=
  pieces_order r h.W chart (diskModel h.model) h.W_pos rfl disk_axis i j hj

#print axioms disk_inner
#print axioms disk_deriv
#print axioms disk_channel
#print axioms disk_axis
#print axioms disk_frequency
#print axioms disk_margin
#print axioms disk_sum
#print axioms disk_separated
end Helmholtz.Instability.P1HS.Cone.WFC1

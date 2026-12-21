import GeStationaryOriginal

/-!
Lemma 5.7, lines 1856–1861. Classification C.
The test pairing is a genuine integral of the geometric normal
kernel 2/j against g and v. Bounded v is only required for this
part. The Riesz integral is over the whole plane.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def normalApply (F : Optics) (v : Contrast) (x : Plane) :=
  ∫ z : Plane, (2/F.jacobi (x,z))*v z

def testRiesz (g : Scalar) :=
  ∫ q : PairX, |g q.1*g q.2|/‖q.1-q.2‖ ∂(volume : Measure Plane).prod volume

variable {F : Optics} {R c M : ℝ} {g : Scalar} {v : Contrast}

theorem riesz_whole (hs : tsupport g ⊆ ball (0:Plane) R) : riesz R g = testRiesz g := by
  have hz (x : Plane) (hx : x ∉ ball (0:Plane) R) : g x = 0 := by
    by_contra hh
    exact hx (hs (subset_closure (show x ∈ Function.support g from hh)))
  unfold riesz interior testRiesz
  rw [Measure.prod_restrict,← integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards with q
  by_cases he : q ∈ ball (0:Plane) R ×ˢ ball (0:Plane) R
  · rw [indicator_of_mem he]
    rfl
  rw [indicator_of_notMem he]
  by_cases hx : q.1 ∈ ball (0:Plane) R
  · have hy : q.2 ∉ ball (0:Plane) R := fun hy ↦ he ⟨hx,hy⟩
    simp [hz _ hy]
  simp [hz _ hx]

theorem normal_finite (hr : 1 < R) (h : Geometry F R c)
    (hv : ∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M)
    (hg : Continuous g) (hs : HasCompactSupport g) :
    finiteForm R (normalKernel F) g v := by
  obtain ⟨B,hB,hsch⟩ := stationary_schur hr
  have hc := h.1
  have hm : Measurable (normalKernel F) := measurable_const.div h.2.2.1
  have he : dominated R (normalKernel F) (fun q ↦ (2/c)*Schur.err 1 (gapRadius q)) := by
    intro q hx hz hn
    have hq : Distinct R q := ⟨hx,hz,hn⟩
    have hj := (h.2.2.2.2 q hq).1
    have hu := mul_pos hc hq.gap
    have hp := hu.trans_le hj
    rw [normalKernel,abs_of_pos (div_pos (by norm_num) hp)]
    refine (div_le_div_of_nonneg_left (by norm_num) hu hj).trans ?_
    rw [← div_div,div_eq_mul_inv (2/c)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Schur.err,one_mul]
    split_ifs
    · have hg' := hq.gap
      exact le_add_of_nonneg_left (by unfold Schur.loss; positivity)
    exact le_add_of_nonneg_left zero_le_one
  exact ((hsch 1 le_rfl (2/c) (by positivity) _ hm he).2 g v M hg hs hv).1

#print axioms riesz_whole
#print axioms normal_finite
end Helmholtz.Paper.Stationary.Polar
end

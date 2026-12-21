import HourBOutbound

/-! The actual free resolvent acting on the cutoff commutator equals
the two-term oscillatory integral. No integral-representation assumption
is needed for the outer error. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Helmholtz.Direct.Comparison (freeField freeKernel)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 3000000

variable {s : Survey} {a : Settings s} {d : Transport} {p : Beam} {χ η : ScalarField}
    {H : Profile} {k t : ℝ} {x : Plane} {n : Medium}

def twoTerms (p : Beam) (d : Transport) (x : Plane) (k : ℝ) (f : Amplitude) : Amplitude :=
  fun z ↦ (Real.sqrt k:ℂ) * oscillatory p x k (asComplex p.a) f z +
    oscillatory p x k (asComplex (p.smoothed d k)) (rotated f) z / (Real.sqrt k:ℂ)

theorem Annulus.factors (h : Annulus a d p χ H k t) (hχ : ReceiverCut χ a.L)
    (hx : ‖x‖ ≤ a.L) :
    let f := shellFactor χ H k x
    jetBound p.Y a.d.region 3 a.d.D f ∧ jetBound p.Y a.d.region 2 a.d.D (rotated f) ∧
      HasCompactSupport f ∧ HasCompactSupport (rotated f) ∧
      tsupport f ⊆ a.d.region ∧ tsupport (rotated f) ⊆ a.d.region := by
  let f := shellFactor χ H k x
  have hs : tsupport f ⊆ active χ := factor_support χ H k x
  have hr : tsupport (rotated f) ⊆ active χ := (rotated_support f).trans hs
  have hf := h.hankel x hx
  exact ⟨hf,rotate_jet a.d.ho (hf.restrict (by decide : 2 ≤ 3)) (fun _ _ ↦ rfl),
    hχ.active_compact.of_isClosed_subset (isClosed_tsupport _) hs,
    hχ.active_compact.of_isClosed_subset (isClosed_tsupport _) hr,
    hs.trans h.support,hr.trans h.support⟩

theorem Annulus.integrate (h : Annulus a d p χ H k t)
    (hχ : ReceiverCut χ a.L) (hk : 0 < k) (hx : ‖x‖ ≤ a.L) :
    let f := shellFactor χ H k x
    IntegrableOn (twoTerms p d x k f) a.d.region ∧
      (∫ z in a.d.region, twoTerms p d x k f z) =
        outerIntegral a.d.region k (totalPhase p x) (asComplex p.a)
          (asComplex (p.smoothed d k)) f (rotated f) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.factors hχ hx
  have hφ := h.phi hx
  have hu := shell_integrable (k:=k) a.d.ho h₅ h₃ hφ h.lead h₁
  have hv := shell_integrable (k:=k) a.d.ho h₆ h₄ hφ (h.secondary hk) h₂
  have h₀ := hu.const_mul (Real.sqrt k:ℂ)
  have h₁' := hv.div_const (Real.sqrt k:ℂ)
  refine ⟨h₀.add h₁',?_⟩
  unfold twoTerms
  rw [integral_add h₀ h₁',integral_const_mul,integral_div] <;> rfl

theorem Annulus.transfer (h : Annulus a d p χ H k t) (hr : Relations H) (ht : TwoOrders H)
    (hχ : ReceiverCut χ a.L) (hg : Gluing d p n χ η k (pole s t))
    (hk : 0 < k) (hx : ‖x‖ ≤ a.L) :
    freeField H k (outerTerm χ (stitched d p η H (pole s t) k)) x =
      ∫ z in a.d.region, twoTerms p d x k (shellFactor χ H k x) z := by
  let v := stitched d p η H (pole s t) k
  let G := freeKernel H k x
  have hv : ContDiffOn ℝ 1 v a.d.region := by
    intro z hz
    have h₁ := (mul_pos (by norm_num : (0:ℝ) < 2) d.hr).trans (h.separated z hz)
    have he := norm_sub_pos_iff.mp h₁
    exact ((hg.regular hk (hankel_away hr ht) z he).here.of_le (by norm_num)).contDiffWithinAt
  have hG : ContDiffOn ℝ 1 G a.d.region := by
    intro z hz
    exact ((kernel_smooth hr hk (h.off hx hz)).here.of_le (by norm_num)).contDiffWithinAt
  have he : (fun z ↦ -(v z * outerTerm χ G z)) =ᵐ[volume.restrict a.d.region]
      twoTerms p d x k (shellFactor χ H k x) := by
    filter_upwards [ae_restrict_mem a.d.ho.measurableSet] with z hz
    have h₁ : v z = p.field d k z := (hg.far (h.separated z hz) H).eq_of_nhds
    rw [h₁]
    exact split_integrand hk p d χ H x z
  exact (transfer_commutator cartesian_divergence hχ a.d.ho h.support hG hv
    ((h.integrate hχ hk hx).1.congr he.symm)).trans (integral_congr_ae he)

theorem Annulus.representation (h : Annulus a d p χ H k t)
    (hr : Relations H) (ht : TwoOrders H) (hχ : ReceiverCut χ a.L)
    (hg : Gluing d p n χ η k (pole s t)) (hk : 0 < k) :
    OuterRepresentation a d p χ η H k t := by
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.factors hχ hx
  refine ⟨p.Y,invSpeed p x,totalPhase p x,asComplex p.a,asComplex (p.smoothed d k),
    shellFactor χ H k x,rotated (shellFactor χ H k x),h.weight hx,h.phi hx,
    fun z hz ↦ (h.ray z hz).normalized hx (h.exterior z hz),
    h.reciprocal x hx,h.divergence x hx,h.lead,h.secondary hk,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  exact (h.transfer hr ht hχ hg hk hx).trans (h.integrate hχ hk hx).2

#print axioms Annulus.integrate
#print axioms Annulus.transfer
#print axioms Annulus.representation
end Helmholtz.Simple.Upper.Defect
end

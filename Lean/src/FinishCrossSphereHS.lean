import Helmholtz.P1HSIdeal
import Helmholtz.P1Arc
import Helmholtz.P1AngularJets
import WFC2Slab

/-! main.tex 2281–2304 and 2489–2517, class C.
A basis in this file is used to evaluate the Hilbert–Schmidt norm, never
to choose a frequency window or a bound.  The sum is certified by HasSum
on each occurrence.  In particular a divergent column sum cannot supply
a spurious zero from the totalized definition of tsum. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set Helmholtz.Scattering
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone.Manuscript
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 2200000

variable {ι κ : Type} (a : HilbertBasis ι ℂ (Waves arc))
    (c : HilbertBasis κ ℂ (Waves arc))

def hsSize (T : Act (Waves arc)) : ℝ := Real.sqrt (∑' j, ‖T (c j)‖^2)

/-- The physical angular operator has a unique lift in every orthonormal
basis and the norm of each such lift agrees with the original one. -/
theorem transfer_energy {T : Act (Waves arc)} {v : Columns ι (Waves arc)}
    (hv : includeHS a v = T) :
    HasSum (fun j => ‖T (c j)‖^2) (‖v‖^2) ∧ hsSize c T = ‖v‖ ∧
    ∃! u : Columns κ (Waves arc), includeHS c u = T ∧ ‖u‖ = ‖v‖ := by
  have h := columns_energy a v
  rw [hv] at h
  have h' := hs_adjoint c c (T†) (hs_adjoint a c T h)
  rw [adjoint_adjoint] at h'
  refine ⟨h',?_,?_⟩
  · rw [hsSize,h'.tsum_eq,Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨u,hu,hs⟩ := lift c h'
  have he : ‖u‖ = ‖v‖ := le_antisymm
    (le_of_sq_le_sq hs.le (norm_nonneg _)) (le_of_sq_le_sq hs.ge (norm_nonneg _))
  exact ⟨u,⟨hu,he⟩,fun w hw => faithful c (hw.1.trans hu.symm)⟩

/-- A second independently constructed lift, in particular a derivative
of the physical kernel or generator, has exactly the same energy. -/
theorem identify_size {T : Act (Waves arc)} {v : Columns ι (Waves arc)}
    {u : Columns κ (Waves arc)} (hv : includeHS a v = T) (hu : includeHS c u = T) :
    HasSum (fun j => ‖T (c j)‖^2) (‖u‖^2) ∧ hsSize c T = ‖u‖ ∧ ‖u‖ = ‖v‖ := by
  obtain ⟨h,he,hw⟩ := transfer_energy a c hv
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := hw
  have hnorm : ‖u‖ = ‖v‖ := (congrArg norm (faithful c (hu.trans hw.symm))).trans hw'
  rw [hnorm]
  exact ⟨h,he,rfl⟩

variable (M : Model ℂ) (F : ℝ → DiskOp) (N k : ℝ)

def angleDisplacement : ℝ → Columns κ (Waves arc) :=
  letI : Countable κ := basis_countable c
  matrixHS c M N k (F k)

/-- The HS derivative on the left is taken in the Banach space of
square-summable columns.  The right hand side differentiates S in
operator norm.  The identity term disappears only for positive orders. -/
theorem displacement_jet (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ (F k))
    (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u))
    (b : ℝ) (hb : b ∈ opened N) (d : ℕ) (hd' : 1 ≤ d) :
    let X := angleDisplacement c M F N k
    let S := commonScatter M F N k
    ContDiffAt ℝ d X b ∧ ContDiffAt ℝ d S b ∧
    includeHS c (iteratedDeriv d X b) = iteratedDeriv d S b := by
  letI : Countable κ := basis_countable c
  let X := matrixHS c M N k (F k)
  let S := commonScatter M F N k
  have hx : ContDiffAt ℝ d X b :=
    (matrixHS_smooth c M N k (F k) hk hd hv d).contDiffAt ((opened_open N).mem_nhds hb)
  have he : S = fun t => 1 + includeHS c (X t) := by
    funext t
    dsimp only [X,S,commonScatter]
    rw [matrixHS_eq,add_comm,sub_add_cancel]
  refine ⟨hx,?_,?_⟩
  · change ContDiffAt ℝ d S b
    rw [he]
    exact contDiffAt_const.add ((includeHS (Y:=Waves arc) c).contDiff.contDiffAt.comp b hx)
  · change includeHS c (iteratedDeriv d X b) = iteratedDeriv d S b
    rw [he,iteratedDeriv_const_add (show 0 < d from hd')]
    exact (differentiate (includeHS c) hx).symm

/-- Smoothness of the logarithmic derivative on the larger *open*
amplitude slab.  This gives genuine two-sided jets at both ends of
the closed slab used in the estimate. -/
theorem generator_jet {B : ℂ → ℂ} (hk : 1 ≤ k) (hj : Normalized B)
    (hu : Fundamental B) (hf : Represents area (F k) (radial coordinates k⁻¹ B))
    (hd : GPSDirect k⁻¹ (F k)) (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u))
    (b : ℝ) (hb : b ∈ opened N) (m : ℕ) :
    let S := commonScatter M F N k
    let G := commonGenerator c M F N k
    let D := (fun t => star (S t)) * deriv S
    ContDiffAt ℝ m G b ∧ ContDiffAt ℝ m D b ∧
      ContDiffAt ℝ m (fieldGenerator M F N k) b ∧
      includeHS c (iteratedDeriv m G b) = iteratedDeriv m D b ∧
      includeHS c (iteratedDeriv m G b) = iteratedDeriv m (fieldGenerator M F N k) b := by
  let S := commonScatter M F N k
  let G := commonGenerator c M F N k
  let D := (fun t => star (S t)) * deriv S
  obtain ⟨f,hs⟩ := canonical c M N (inv_pos.mpr (zero_lt_one.trans_le hk))
    (inv_le_one_of_one_le₀ hk) hj hu hf hd hv
  have ho := (opened_open N).mem_nhds hb
  have he : G =ᶠ[𝓝 b] f := common_eq c M F (N:=N) (k:=k) (f:=f)
    (fun t ht => (hs t ht).2.2.2.1) hb
  have hc : ContDiffAt ℝ m G b :=
    ((jets_smooth (f:=f) (opened_open N)
      (fun t ht => (hs t ht).2.2.2.2) m).contDiffAt ho).congr_of_eventuallyEq he
  have hG : ContDiffAt ℝ m (fun t => includeHS c (G t)) b :=
    (includeHS (Y:=Waves arc) c).contDiff.contDiffAt.comp b hc
  have hD : D =ᶠ[𝓝 b] fun t => includeHS c (G t) := by
    filter_upwards [ho,he] with t ht he'
    rw [he']
    exact (hs t ht).2.2.2.1.symm
  have hP : fieldGenerator M F N k =ᶠ[𝓝 b] fun t => includeHS c (G t) := by
    filter_upwards [ho] with t ht
    simpa only [iteratedDeriv_zero,G] using
      (field_jets c M F N k hk hj hu hf hd hv t ht 0).2.symm
  exact ⟨hc,hG.congr_of_eventuallyEq hD,hG.congr_of_eventuallyEq hP,
    field_jets c M F N k hk hj hu hf hd hv b hb m⟩

#print axioms hsSize
#print axioms transfer_energy
#print axioms identify_size
#print axioms angleDisplacement
#print axioms displacement_jet
#print axioms generator_jet
end Helmholtz.Instability.P1HS.Cone.Manuscript
end

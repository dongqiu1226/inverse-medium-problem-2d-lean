import InxPhysical
import CnCut

/-!
TeX 437 and 1444–1456. Compress the full-space estimate to B₁ by
the isometric zero extension and the contractive restriction. All
maps are defined on L² equivalence classes.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.AngularHS

abbrev WholeSpace := Helmholtz.Direct.Cut.Space
abbrev WholeMap := Helmholtz.Direct.Cut.Resolvent

theorem field_norm_sq {ν : Measure Plane} (x : Field ν) :
    ‖x‖^2 = ∫ t, ‖x t‖^2 ∂ν := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp
    (Lp.memLp x)
  have he : ((∫ t, ‖x t‖^2 ∂ν : ℝ) : ℂ) = ∫ t, ((‖x t‖^2 : ℝ) : ℂ) ∂ν := by
    first
    | exact (Complex.ofRealCLM.integral_comp_comm hi).symm
    | exact Complex.ofRealCLM.integral_comp_comm hi
  apply Complex.ofReal_injective
  rw [he,norm_sq_as_inner,MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ (norm_sq_as_inner (x t)).symm)

theorem restrict_mem (x : WholeSpace) : MemLp (fun z ↦ x z) 2 unitDisk :=
  (Lp.memLp x).mono_measure Measure.restrict_le_self

def restricted (x : WholeSpace) : Bulk := (restrict_mem x).toLp _

theorem restricted_value (x : WholeSpace) :
    ∀ᵐ z ∂unitDisk, restricted x z = x z := (restrict_mem x).coeFn_toLp

theorem restricted_norm (x : WholeSpace) : ‖restricted x‖ ≤ ‖x‖ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp
    (Lp.memLp x)
  have h : ‖restricted x‖^2 ≤ ‖x‖^2 := by
    rw [field_norm_sq,field_norm_sq]
    calc
      _ = ∫ z, ‖x z‖^2 ∂unitDisk := by
        refine integral_congr_ae ?_
        filter_upwards [restricted_value x] with z hz
        rw [hz]
      _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ sq_nonneg _)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h

def restrictLinear : WholeSpace →ₗ[ℂ] Bulk where
  toFun := restricted
  map_add' := by
    intro x y
    apply Lp.ext
    have hh : ∀ᵐ z ∂unitDisk, (x+y) z = x z + y z :=
      ae_restrict_of_ae (Lp.coeFn_add x y)
    filter_upwards [restricted_value (x+y),restricted_value x,restricted_value y,
      Lp.coeFn_add (restricted x) (restricted y),hh] with z h₀ hx hy hs ha
    rw [h₀,hs,Pi.add_apply,hx,hy,ha]
  map_smul' := by
    intro c x
    apply Lp.ext
    have hh : ∀ᵐ z ∂unitDisk, (c • x) z = c • x z :=
      ae_restrict_of_ae (Lp.coeFn_smul c x)
    filter_upwards [restricted_value (c • x),restricted_value x,
      Lp.coeFn_smul c (restricted x),hh] with z h₀ hx hs ha
    change restricted (c • x) z = (c • restricted x) z
    rw [h₀,hs,Pi.smul_apply,hx,ha]

def restrictB : WholeSpace →L[ℂ] Bulk :=
  restrictLinear.mkContinuous 1 (fun x ↦ by
    rw [one_mul]
    exact restricted_norm x)

theorem extend_mem (x : Bulk) :
    MemLp (ballOne.indicator (fun z ↦ x z)) 2 (volume : Measure Plane) :=
  (memLp_indicator_iff_restrict ball_meas).mpr (Lp.memLp x)

def extended (x : Bulk) : WholeSpace := (extend_mem x).toLp _

theorem extended_value (x : Bulk) :
    ∀ᵐ z : Plane, extended x z = ballOne.indicator (fun t ↦ x t) z :=
  (extend_mem x).coeFn_toLp

theorem extended_norm (x : Bulk) : ‖extended x‖ = ‖x‖ := by
  have h : ‖extended x‖^2 = ‖x‖^2 := by
    rw [field_norm_sq,field_norm_sq]
    change _ = ∫ z in ballOne, ‖x z‖^2
    rw [← integral_indicator ball_meas]
    refine integral_congr_ae ?_
    filter_upwards [extended_value x] with z hz
    by_cases h : z ∈ ballOne
    · simp [hz,h]
    · simp [hz,h]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem on_disk {p : Plane → Prop} (h : ∀ᵐ z ∂unitDisk, p z) :
    ∀ᵐ z : Plane, z ∈ ballOne → p z := (ae_restrict_iff' ball_meas).mp h

def extendLinear : Bulk →ₗ[ℂ] WholeSpace where
  toFun := extended
  map_add' := by
    intro x y
    apply Lp.ext
    filter_upwards [extended_value (x+y),extended_value x,extended_value y,
      Lp.coeFn_add (extended x) (extended y),on_disk (Lp.coeFn_add x y)] with z h₀ hx hy hs ha
    rw [h₀,hs,Pi.add_apply,hx,hy]
    by_cases h : z ∈ ballOne
    · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h]
      exact ha h
    · simp [h]
  map_smul' := by
    intro c x
    apply Lp.ext
    filter_upwards [extended_value (c • x),extended_value x,Lp.coeFn_smul c (extended x),
      on_disk (Lp.coeFn_smul c x)] with z h₀ hx hs ha
    change extended (c • x) z = (c • extended x) z
    rw [h₀,hs,Pi.smul_apply,hx]
    by_cases h : z ∈ ballOne
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact ha h
    · simp [h]

def extendB : Bulk →L[ℂ] WholeSpace :=
  extendLinear.mkContinuous 1 (fun x ↦ by
    rw [one_mul]
    exact (extended_norm x).le)

theorem restrict_extend (x : Bulk) : restrictB (extendB x) = x := by
  apply Lp.ext
  have he : ∀ᵐ z ∂unitDisk,
      extended x z = ballOne.indicator (fun t ↦ x t) z := ae_restrict_of_ae (extended_value x)
  filter_upwards [he,ae_restrict_mem ball_meas,restricted_value (extended x)] with z hz hm hr
  change restricted (extended x) z = x z
  rw [hr,hz,indicator_of_mem hm]

def compress (R : WholeMap) : MapB := restrictB.comp (R.comp extendB)

theorem compress_contract (R : WholeMap) : ‖compress R‖ ≤ ‖R‖ := by
  refine (compress R).opNorm_le_bound (norm_nonneg _) ?_
  intro x
  exact (restricted_norm (R (extended x))).trans
    ((R.le_opNorm (extended x)).trans_eq (by rw [extended_norm]))

theorem compress_value (R : WholeMap) (x : Bulk) :
    ∀ᵐ z ∂unitDisk, compress R x z = R (extended x) z :=
  restricted_value (R (extended x))

/-- The aperture cutoffs in TeX 437 must both equal 1 on B₁. We ask only
for the free outgoing Green representation on B₁ for a source supported
there. In particular this is not a statement that an uncut outgoing
solution lies in global L². The only claim outside the disk concerns f. -/
def LocalGreenRepresentation (H : Profile) (k : ℝ) (n : Plane → ℝ) (R : WholeMap) : Prop :=
  ∀ f : WholeSpace, (∀ᵐ y : Plane, y ∉ ballOne → f y = 0) →
    ∀ᵐ z ∂unitDisk,
      (k:ℂ)^2 * R f z =
        ∫ y, green H k ‖z-y‖ * (f y + (k:ℂ)^2 * (material n y * R f y)) ∂unitDisk

theorem local_outgoing {H : Profile} {k : ℝ} {n : Plane → ℝ} {R : WholeMap}
    (h : LocalGreenRepresentation H k n R) : OutgoingVolume H k n (compress R) := by
  intro x
  have hs : ∀ᵐ y : Plane, y ∉ ballOne → extended x y = 0 := by
    filter_upwards [extended_value x] with y hy hmem
    rw [hy,indicator_of_notMem hmem]
  have hx : ∀ᵐ y ∂unitDisk, extended x y = x y := by
    have hx' : ∀ᵐ y ∂unitDisk,
        extended x y = ballOne.indicator (fun t ↦ x t) y := ae_restrict_of_ae (extended_value x)
    filter_upwards [hx',ae_restrict_mem ball_meas] with y hy hmem
    rw [hy,indicator_of_mem hmem]
  filter_upwards [h _ hs,compress_value R x] with z hz hr
  rw [hr,hz]
  refine integral_congr_ae ?_
  filter_upwards [hx,compress_value R x] with y hy hR
  rw [hy,hR]

theorem family_compress {A : Set Helmholtz.Direct.Cut.Medium}
    {R : Helmholtz.Direct.Cut.Medium → ℝ → WholeMap} {k₀ C₀ : ℝ}
    (hb : Helmholtz.Direct.Cut.ResolventBound A R k₀ C₀) :
    ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → ‖compress (R n k)‖ ≤ C₀/k :=
  fun n hn k hk ↦ (compress_contract _).trans (hb n hn k hk)

#print axioms field_norm_sq
#print axioms restrict_mem
#print axioms restricted_value
#print axioms restricted_norm
#print axioms extend_mem
#print axioms extended_value
#print axioms extended_norm
#print axioms on_disk
#print axioms restrict_extend
#print axioms compress_contract
#print axioms compress_value
#print axioms local_outgoing
#print axioms family_compress

end Helmholtz.Optimality.AngularParity.Disk.Wide
end

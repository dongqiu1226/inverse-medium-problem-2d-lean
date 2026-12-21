import InxRegional
import InxCompress

/-!
TeX 437–460 and 2573. Compression to a ball of arbitrary radius
commutes with testing a full-space solution supported in the ball.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
open Helmholtz.Concentration Helmholtz.Radial

def room (S : ℝ) : Set Plane := Metric.ball 0 S
def region (S : ℝ) : Measure Plane := volume.restrict (room S)

theorem room_meas (S : ℝ) : MeasurableSet (room S) := measurableSet_ball

instance finiteRegion (S : ℝ) : IsFiniteMeasure (region S) where
  measure_univ_lt_top := by
    rw [region,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall _ _).measure_lt_top

variable (S : ℝ)

theorem room_ae : ∀ᵐ z ∂region S, ‖z‖ ≤ S := by
  filter_upwards [ae_restrict_mem (room_meas S)] with z hz
  simpa only [dist_zero_right] using (Metric.mem_ball.mp hz).le

theorem restrict_mem (x : WholeSpace) : MemLp (fun z ↦ x z) 2 (region S) :=
  (Lp.memLp x).mono_measure Measure.restrict_le_self

def restricted (x : WholeSpace) : (Field (region S)) := (restrict_mem S x).toLp _

theorem restricted_value (x : WholeSpace) :
    ∀ᵐ z ∂(region S), restricted S x z = x z := (restrict_mem S x).coeFn_toLp

theorem restricted_norm (x : WholeSpace) : ‖restricted S x‖ ≤ ‖x‖ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp
    (Lp.memLp x)
  have h : ‖restricted S x‖^2 ≤ ‖x‖^2 := by
    rw [field_norm_sq,field_norm_sq]
    calc
      _ = ∫ z, ‖x z‖^2 ∂(region S) := by
        refine integral_congr_ae ?_
        filter_upwards [restricted_value S x] with z hz
        rw [hz]
      _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ sq_nonneg _)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h

def restrictLinear : WholeSpace →ₗ[ℂ] (Field (region S)) where
  toFun := restricted S
  map_add' := by
    intro x y
    apply Lp.ext
    have hh : ∀ᵐ z ∂(region S), (x+y) z = x z + y z :=
      ae_restrict_of_ae (Lp.coeFn_add x y)
    filter_upwards [restricted_value S (x+y),restricted_value S x,restricted_value S y,
      Lp.coeFn_add (restricted S x) (restricted S y),hh] with z h₀ hx hy hs ha
    rw [h₀,hs,Pi.add_apply,hx,hy,ha]
  map_smul' := by
    intro c x
    apply Lp.ext
    have hh : ∀ᵐ z ∂(region S), (c • x) z = c • x z :=
      ae_restrict_of_ae (Lp.coeFn_smul c x)
    filter_upwards [restricted_value S (c • x),restricted_value S x,
      Lp.coeFn_smul c (restricted S x),hh] with z h₀ hx hs ha
    change restricted S (c • x) z = (c • restricted S x) z
    rw [h₀,hs,Pi.smul_apply,hx,ha]

def restrictB : WholeSpace →L[ℂ] (Field (region S)) :=
  (restrictLinear S).mkContinuous 1 (fun x ↦ by
    rw [one_mul]
    exact restricted_norm S x)

theorem extend_mem (x : (Field (region S))) :
    MemLp ((room S).indicator (fun z ↦ x z)) 2 (volume : Measure Plane) :=
  (memLp_indicator_iff_restrict (room_meas S)).mpr (Lp.memLp x)

def extended (x : (Field (region S))) : WholeSpace := (extend_mem S x).toLp _

theorem extended_value (x : (Field (region S))) :
    ∀ᵐ z : Plane, extended S x z = (room S).indicator (fun t ↦ x t) z :=
  (extend_mem S x).coeFn_toLp

theorem extended_norm (x : (Field (region S))) : ‖extended S x‖ = ‖x‖ := by
  have h : ‖extended S x‖^2 = ‖x‖^2 := by
    rw [field_norm_sq,field_norm_sq]
    change _ = ∫ z in (room S), ‖x z‖^2
    rw [← integral_indicator (room_meas S)]
    refine integral_congr_ae ?_
    filter_upwards [extended_value S x] with z hz
    by_cases h : z ∈ (room S)
    · simp [hz,h]
    · simp [hz,h]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem on_disk {p : Plane → Prop} (h : ∀ᵐ z ∂(region S), p z) :
    ∀ᵐ z : Plane, z ∈ (room S) → p z := (ae_restrict_iff' (room_meas S)).mp h

def extendLinear : (Field (region S)) →ₗ[ℂ] WholeSpace where
  toFun := extended S
  map_add' := by
    intro x y
    apply Lp.ext
    filter_upwards [extended_value S (x+y),extended_value S x,extended_value S y,
      Lp.coeFn_add (extended S x) (extended S y),on_disk S (Lp.coeFn_add x y)] with z h₀ hx hy hs ha
    rw [h₀,hs,Pi.add_apply,hx,hy]
    by_cases h : z ∈ (room S)
    · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h]
      exact ha h
    · simp [h]
  map_smul' := by
    intro c x
    apply Lp.ext
    filter_upwards [extended_value S (c • x),extended_value S x,Lp.coeFn_smul c (extended S x),
      on_disk S (Lp.coeFn_smul c x)] with z h₀ hx hs ha
    change extended S (c • x) z = (c • extended S x) z
    rw [h₀,hs,Pi.smul_apply,hx]
    by_cases h : z ∈ (room S)
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact ha h
    · simp [h]

def extendB : (Field (region S)) →L[ℂ] WholeSpace :=
  (extendLinear S).mkContinuous 1 (fun x ↦ by
    rw [one_mul]
    exact (extended_norm S x).le)


def compression (G : WholeMap) : EndField (region S) :=
  (restrictB S).comp (G.comp (extendB S))

theorem room_pair (x y : WholeSpace)
    (hy : ∀ᵐ z : Plane, z ∉ room S → y z = 0) :
    inner ℂ x y = inner ℂ (restricted S x) (restricted S y) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  change _ = ∫ z in room S, inner ℂ (restricted S x z) (restricted S y z)
  rw [← integral_indicator (room_meas S)]
  refine integral_congr_ae ?_
  filter_upwards [on_disk S (restricted_value S x),on_disk S (restricted_value S y),hy]
    with z hx hz h
  by_cases hm : z ∈ room S
  · rw [indicator_of_mem hm,hx hm,hz hm]
  · rw [indicator_of_notMem hm,h hm,inner_zero_right]

theorem room_free {H : Profile} {k : ℝ} {G : WholeMap}
    (h : ∀ x : WholeSpace, ∀ᵐ z ∂region S,
      (k:ℂ)^2 * G x z = ∫ y, green H k ‖z-y‖ * x y ∂region S) :
    FreeGreen H k (compression S G) := by
  intro u
  filter_upwards [h (extended S u),restricted_value S (G (extended S u))]
    with z hz hu
  change (k:ℂ)^2 * restricted S (G (extended S u)) z = _
  rw [hu,hz]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (extended_value S u),ae_restrict_mem (room_meas S)]
    with y hy he
  rw [hy,indicator_of_mem he]

theorem room_resolvent {H : Profile} {k : ℝ} (hk : 0 < k) {G : WholeMap}
    (h : ∀ x : WholeSpace, ∀ᵐ z ∂region S,
      (k:ℂ)^2 * G x z = ∫ y, green H k ‖z-y‖ * x y ∂region S)
    (x : WholeSpace) :
    restricted S (G x) = compression S G (restricted S x) := by
  apply Lp.ext
  filter_upwards [restricted_value S (G x),h x,room_free S h (restricted S x)]
    with z hz hu hv
  rw [hz]
  apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0))
  rw [hu,hv]
  refine integral_congr_ae ?_
  filter_upwards [restricted_value S x] with y hy
  rw [hy]

#print axioms room_meas
#print axioms room_ae
#print axioms restrict_mem
#print axioms restricted_value
#print axioms restricted_norm
#print axioms extend_mem
#print axioms extended_value
#print axioms extended_norm
#print axioms on_disk
#print axioms room_pair
#print axioms room_free
#print axioms room_resolvent

end Helmholtz.Optimality.AngularParity.Disk.Wide.Regional
end

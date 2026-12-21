import HourAObservation
import HourATurn

/-!
The comparison of actual data in Proposition 4.1. The far field is
pulled back along the first antipodal direction. ScatteringPhysical.coeff
uses arc length. The two-angle tensor carries the factor (2π)⁻¹.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter Metric Set
open Helmholtz.Radial.Circle (CircleL2 ν)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (TwoAngles tensorVector tensor_values tensorFunction angularPair interaction rowControl
   boundedRow controlled_product)
open Helmholtz.ScatteringPhysical
open Helmholtz.Acoustic (represents coefficient_unique)
open scoped ComplexConjugate Real

local instance finiteCircle : IsFiniteMeasure ν :=
  ⟨by rw [ν,Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

abbrev WaveFamily := ℝ → Plane → ℂ
def ObservedRows (k : ℝ) (v w : WaveFamily) (r s : RowFamily) : Prop :=
  (∀ a : Plane, ‖a‖ < 1 → ∀ᵐ θ ∂ν, r a θ = conj (field k v θ a)) ∧
    (∀ a : Plane, ‖a‖ < 1 → ∀ᵐ θ ∂ν, s a θ = conj (field k w θ a))

def productWave (k : ℝ) (v w : WaveFamily) (p : Plane × ℝ × ℝ) :=
  field k v p.2.1 p.1 * field k w p.2.2 p.1

def volumeData (F : Data.Forward) (x y : Data.Medium) (k : ℝ) (r s : RowFamily) : Prop :=
  ∃ (v w : WaveFamily) (G : Plane → Plane → ℂ),
    (∀ a b, G a b = G b a) ∧
    VolumeSolution k x v G ∧ VolumeSolution k y w G ∧ KernelFinite k x y v w G ∧
    represents k v (F x k) ∧ represents k w (F y k) ∧
    Continuous (productWave k v w) ∧ ObservedRows k v w r s

variable {k D : ℝ} {x y : Data.Medium} {F : Data.Forward}
    {r s : RowFamily} {v w : WaveFamily} {G : Plane → Plane → ℂ}

theorem far_pair_ae (sym : ∀ a b, G a b = G b a)
    (hv : VolumeSolution k x v G) (hw : VolumeSolution k y w G)
    (hf : KernelFinite k x y v w G) (hx : represents k v (F x k))
    (hy : represents k w (F y k)) :
    ∀ᵐ z ∂ν.prod ν, (F x k - F y k) z =
      coeff k * productKernel k v w (mediumDifference x y) z := by
  obtain ⟨p,hp,ep⟩ := hx
  obtain ⟨q,hq,eq⟩ := hy
  rw [← Helmholtz.WFA2.pair_arc]
  filter_upwards [ep,eq,Lp.coeFn_sub (F x k) (F y k)] with z hz hz' hs
  rw [hs,Pi.sub_apply,← hz,← hz']
  exact congrFun (coefficient_unique (subtract_expansions (hp z.2) (hq z.2))
    (difference_from_volume sym hv hw hf z.2)) z.1

theorem full_product (k : ℝ) (v w : WaveFamily) (x y : Data.Medium) (z : ℝ × ℝ) :
    productKernel k v w (mediumDifference x y) (z.1-π,z.2) =
      ∫ a, mediumDifference x y a * productWave k v w (a,z) := by
  unfold productKernel
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [productWave,integrand,sub_add_cancel,mul_assoc]
  · intro a ha
    simp only [mem_ball,dist_zero_right,not_lt] at ha
    simp [integrand,mediumDifference,x.exterior a ha,y.exterior a ha]

def testWave (k : ℝ) (v w : WaveFamily) (x y : Data.Medium) (Z : TwoAngles)
    (p : Plane × ℝ × ℝ) : ℂ :=
  conj (Z p.2) * conj (mediumDifference x y p.1 * productWave k v w p)

theorem testWave_integrable (hc : Continuous (productWave k v w)) (x y : Data.Medium)
    (Z : TwoAngles) :
    Integrable (testWave k v w x y Z) ((volume : Measure Plane).prod (ν.prod ν)) := by
  let J := Icc (0:ℝ) (2*π)
  have hJ : ∀ᵐ z ∂ν.prod ν, z ∈ J ×ˢ J := by
    rw [ν,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    exact ⟨Ioc_subset_Icc_self hz.1,Ioc_subset_Icc_self hz.2⟩
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Plane) 1).prod
    (show IsCompact (J ×ˢ J) from isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      hc.continuousOn
  have hz : Integrable (Z : ℝ × ℝ → ℂ) (ν.prod ν) := (Lp.memLp Z).integrable (by norm_num)
  have hm : Continuous (mediumDifference x y) := Complex.ofRealCLM.continuous.comp
    (x.cont.sub y.cont)
  have he : Measurable (testWave k v w x y Z) :=
    (Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp ((hm.measurable.comp measurable_fst).mul hc.measurable))
  refine (((difference_integrable x y).norm.mul_prod hz.norm).mul_const C).mono'
    he.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hJ] with p hp
  change ‖testWave k v w x y Z p‖ ≤ ‖mediumDifference x y p.1‖*‖Z p.2‖*C
  rw [testWave,norm_mul,Complex.norm_conj,Complex.norm_conj,norm_mul]
  rcases le_total 1 ‖p.1‖ with h|h
  · simp [mediumDifference,x.exterior _ h,y.exterior _ h]
  rw [← mul_assoc,mul_comm ‖Z p.2‖]
  exact mul_le_mul_of_nonneg_left (hC p ⟨by simpa using h,hp⟩) (by positivity)

theorem tested_wave_at (obs : ObservedRows k v w r s) (x y : Data.Medium)
    (Z : TwoAngles) (a : Plane) :
    (∫ z, testWave k v w x y Z (a,z) ∂ν.prod ν) =
      inner ℂ Z (mediumDifference x y a • tensorVector (r a) (s a)) := by
  rw [inner_smul_right,L2.inner_def,← integral_const_mul]
  rcases lt_or_ge ‖a‖ 1 with ha|ha
  · apply integral_congr_ae
    filter_upwards [tensor_values (r a) (s a),Measure.quasiMeasurePreserving_fst.ae (obs.1 a ha),
      Measure.quasiMeasurePreserving_snd.ae (obs.2 a ha)] with z hz hr hs
    change conj (Z z) * conj (mediumDifference x y a *
      (field k v z.1 a * field k w z.2 a)) =
      mediumDifference x y a * (tensorVector (r a) (s a) z * conj (Z z))
    have hd : conj (mediumDifference x y a) = mediumDifference x y a := Complex.conj_ofReal _
    change r a z.1 = conj (field k v z.1 a) at hr
    change s a z.2 = conj (field k w z.2 a) at hs
    rw [hz,tensorFunction,hr,hs,map_mul,map_mul,hd]
    ring
  · simp [testWave,mediumDifference,x.exterior _ ha,y.exterior _ ha]

theorem interaction_test (obs : ObservedRows k v w r s) (hc : Continuous (productWave k v w))
    (hr : rowControl r D) (hs : boundedRow s) (x y : Data.Medium) (Z : TwoAngles) :
    (∫ z, conj (Z z) * conj (productKernel k v w (mediumDifference x y) (z.1-π,z.2)) ∂ν.prod ν) =
      (turn:ℂ) * inner ℂ Z (interaction r s (contrast x y)) := by
  have hi := testWave_integrable hc x y Z
  have ht := ((innerSL ℂ Z).restrictScalars ℝ).integral_comp_comm
    (controlled_product hr hs (contrast x y))
  symm at ht
  change inner ℂ Z (interaction r s (contrast x y)) =
    ∫ a, inner ℂ Z (contrast x y a • angularPair (r a) (s a)) at ht
  calc
    _ = ∫ z, ∫ a, testWave k v w x y Z (a,z) ∂volume ∂ν.prod ν := by
      apply integral_congr_ae
      filter_upwards with z
      rw [full_product,← integral_conj,← integral_const_mul]
      rfl
    _ = ∫ a, ∫ z, testWave k v w x y Z (a,z) ∂ν.prod ν := (integral_integral_swap (f := fun a z => testWave k v w x y Z (a,z)) hi).symm
    _ = _ := by
      rw [ht,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [difference_ae x y] with a ha
      rw [tested_wave_at obs,ha,inner_smul_right,angularPair,inner_smul_right,inner_smul_right]
      change _ = (turn:ℂ) * (contrast x y a * ((turn:ℂ)⁻¹ *
        inner ℂ Z (tensorVector (r a) (s a))))
      have hn : (turn:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr turn_pos.ne'
      field_simp <;> ring

theorem volume_vector (hr : rowControl r D) (hs : boundedRow s)
    (data : volumeData F x y k r s) :
    star (Lp.compMeasurePreserving turnPair pair_preserving (F x k - F y k)) =
      (conj (coeff k) * (turn:ℂ)) • interaction r s (contrast x y) := by
  obtain ⟨v,w,G,sym,hv,hw,hf,hx,hy,hc,obs⟩ := data
  have he := far_pair_ae sym hv hw hf hx hy
  have hp := opposite_preserving.prod (MeasurePreserving.id ν)
  let U : TwoAngles := Lp.compMeasurePreserving turnPair pair_preserving (F x k-F y k)
  have hu : ∀ᵐ z ∂ν.prod ν, U z = coeff k * productKernel k v w (mediumDifference x y) (z.1-π,z.2) := by
    filter_upwards [hp.quasiMeasurePreserving.ae he,Lp.coeFn_compMeasurePreserving (F x k-F y k) pair_preserving] with z hz hz'
    rw [← turn_bilinear sym hv hw hf z]
    exact hz'.trans hz
  have hi (Z : TwoAngles) : inner ℂ Z (star U) =
      inner ℂ Z ((conj (coeff k)*(turn:ℂ)) • interaction r s (contrast x y)) := by
    rw [inner_smul_right,mul_assoc,← interaction_test obs hc hr hs,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu,Lp.coeFn_star U] with z hz hz'
    change (star U) z * conj (Z z) = _
    change (star U) z = conj (U z) at hz'
    rw [hz',hz]
    change conj (coeff k * productKernel k v w (mediumDifference x y) (z.1-π,z.2)) * conj (Z z) = _
    rw [map_mul]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,hi,sub_self]

theorem volume_error (hk : 0 ≤ k) (hr : rowControl r D) (hs : boundedRow s)
    (data : volumeData F x y k r s) :
    k^(3/2:ℝ) * ‖interaction r s (contrast x y)‖ =
      Real.sqrt (2/π) * Data.mismatch F x y k := by
  have he := congrArg norm (volume_vector hr hs data)
  have hn (u : TwoAngles) : ‖star u‖ = ‖u‖ := by
    have ha : ∀ᵐ z ∂ν.prod ν, ‖(star u) z‖ = ‖u z‖ := by
      filter_upwards [Lp.coeFn_star u] with z hz
      change (star u) z = conj (u z) at hz
      rw [hz,Complex.norm_conj]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (ha.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (ha.mono fun _ h => h.ge))
  rw [hn,Lp.norm_compMeasurePreserving,norm_smul,norm_mul,Complex.norm_conj,
    Complex.norm_of_nonneg turn_pos.le] at he
  unfold Data.mismatch
  rw [he]
  have hp := Real.pi_pos
  have ht := turn_pos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,coeff_sq hk,
    ← Real.rpow_mul_natCast hk]
  norm_num
  unfold turn
  field_simp <;> ring

end Helmholtz.Nontrapping.ShellGain
end

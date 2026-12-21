import Helmholtz.P1S4Circle

/-! Lemma 4.4, C. Smoothness, speed and exact energy equality
in the relative-angle chart. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.ShortSymbol
namespace Helmholtz.P1S4Circle

def chart (r a : ℝ) := good r a ∩ Ioc (-Real.pi) Real.pi

def speed (ζ : Plane) (r θ : ℝ) := ‖ζ‖ * |r| / ‖circleMap 1 r θ‖^2

theorem compact_good (r a : ℝ) : IsCompact (good r a) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_circleMap _ _).norm)

theorem measurable_chart (r a : ℝ) : MeasurableSet (chart r a) :=
  (compact_good r a).measurableSet.inter measurableSet_Ioc

theorem injective {ζ : Plane} {r a : ℝ} (hz : ζ ≠ 0) (hr : 0 < r) :
    InjOn (param ζ r) (chart r a) := by
  intro x hx y hy h
  have hζ : coord ζ ≠ 0 := by simpa using hz
  have he := coord.symm.injective h
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_right_inj' hζ,inv_inj] at he
  apply eq_of_circleMap_eq hr.ne' _ he
  rw [abs_lt]
  have h₁ := hx.2
  have h₂ := hy.2
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem speed_formula (ζ : Plane) (r θ : ℝ) (hu : circleMap 1 r θ ≠ 0) :
    ∃ p : Plane, HasStrictDerivAt (param ζ r) p θ ∧ speed ζ r θ = ‖p‖ := by
  have hd := (hasDerivAt_const θ (coord ζ)).fun_div (hasDerivAt_circleMap 1 r θ) hu
  have hp := coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hd
  have hc : ContDiffAt ℝ 1 (param ζ r) θ := by
    unfold param
    have hmap : ContDiffAt ℝ 1 (circleMap 1 r) θ :=
      (contDiff_circleMap _ _).contDiffAt
    have hdiv : ContDiffAt ℝ 1 (fun u => coord ζ / circleMap 1 r u) θ := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.mul (hmap.inv hu)
    exact (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt).comp θ hdiv
  refine ⟨_,hc.hasStrictDerivAt' hp one_ne_zero,?_⟩
  change speed ζ r θ = ‖coord.symm
    ((0 * circleMap 1 r θ - coord ζ * (circleMap 0 r θ * Complex.I)) / circleMap 1 r θ ^ 2)‖
  rw [speed,LinearIsometryEquiv.norm_map,norm_div,zero_mul,zero_sub,norm_neg,
    norm_mul,LinearIsometryEquiv.norm_map,norm_mul,norm_circleMap_zero,Complex.norm_I,
    mul_one,norm_pow]

theorem on_level {m n : Plane → ℝ} {x ζ : Plane} {a θ : ℝ}
    (hm : 0 < m x) (hn : 0 < n x) (ha : 0 < a)
    (hθ : θ ∈ good (Real.sqrt (n x / m x)) a) :
    param ζ (Real.sqrt (n x / m x)) θ ∈ common m n x ζ := by
  let r := Real.sqrt (n x / m x)
  let ξ := param ζ r θ
  have hu : circleMap 1 r θ ≠ 0 := norm_pos_iff.mp (ha.trans_le hθ.2)
  have he : coord (ζ - ξ) = circleMap 0 r θ * coord ξ := by
    rw [map_sub]
    have hq : coord ζ = circleMap 1 r θ * coord ξ := by
      rw [show coord ξ = coord ζ / circleMap 1 r θ from
        coord.apply_symm_apply _,mul_div_cancel₀ _ hu]
    have hd : circleMap 1 r θ = 1 + circleMap 0 r θ := by simp [circleMap]
    rw [hq,hd,add_mul,one_mul,add_sub_cancel_left]
  have hnorm := congrArg norm he
  rw [LinearIsometryEquiv.norm_map,norm_mul,norm_circleMap_zero,
    LinearIsometryEquiv.norm_map] at hnorm
  change ‖ξ‖^2 / m x = ‖ζ-ξ‖^2 / n x
  rw [hnorm,mul_pow,sq_abs,show r^2 = n x / m x from Real.sq_sqrt (by positivity)]
  field_simp

#print axioms compact_good
#print axioms measurable_chart
#print axioms injective
#print axioms speed_formula
#print axioms on_level
end Helmholtz.P1S4Circle
end

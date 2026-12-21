import Helmholtz.ShortSymbol

/-! Lemma 4.4, C. A common-energy level segment is a Lipschitz
image in the relative angle between the two momenta. The argument
uses the same chart at equal and unequal wave speeds. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open scoped NNReal ENNReal
namespace Helmholtz.P1S4Circle

def coord : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def param (ζ : Plane) (r θ : ℝ) : Plane :=
  coord.symm (coord ζ / circleMap 1 r θ)

def good (r a : ℝ) : Set ℝ :=
  Icc (-Real.pi) Real.pi ∩ {θ | a ≤ ‖circleMap 1 r θ‖}

def constant (ζ : Plane) (r a : ℝ) : ℝ≥0 :=
  ⟨‖ζ‖ * |r| / a^2, by positivity⟩

theorem lip {ζ : Plane} {r a : ℝ} (ha : 0 < a) :
    LipschitzOnWith (constant ζ r a) (param ζ r) (good r a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' := ha.trans_le hx.2
  have hy' := ha.trans_le hy.2
  have hid : coord ζ / circleMap 1 r x - coord ζ / circleMap 1 r y =
      coord ζ * (circleMap 1 r y - circleMap 1 r x) / (circleMap 1 r x * circleMap 1 r y) := by
    have hu := norm_pos_iff.mp hx'
    have hv := norm_pos_iff.mp hy'
    field_simp
  have hd := (lipschitzWith_circleMap 1 r).dist_le_mul y x
  rw [dist_eq_norm,dist_comm y x,Real.coe_nnabs] at hd
  rw [dist_eq_norm,param,param,← map_sub,LinearIsometryEquiv.norm_map,hid,
    norm_div,norm_mul,norm_mul,LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖ζ‖ * (|r| * dist x y) / (a*a) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
        (by positivity) (mul_le_mul hx.2 hy.2 ha.le hx'.le)
    _ = (constant ζ r a : ℝ) * dist x y := by
      change _ = ‖ζ‖ * |r| / a^2 * dist x y
      ring

theorem length {ζ : Plane} {r a : ℝ} (ha : 0 < a) :
    Measure.hausdorffMeasure 1 (param ζ r '' good r a) ≤
      (constant ζ r a : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi) := by
  have h := (lip (ζ := ζ) (r := r) ha).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at h
  apply h.trans
  gcongr
  have h' := measure_mono (μ := (volume : Measure ℝ))
    (show good r a ⊆ Icc (-Real.pi) Real.pi from inter_subset_left)
  rwa [Real.volume_Icc,sub_neg_eq_add,← two_mul] at h'

theorem ratio {m n : Plane → ℝ} {x ζ ξ : Plane}
    (hm : 0 < m x) (hn : 0 < n x) (he : ξ ∈ common m n x ζ)
    (hξ : 0 < ‖ξ‖) :
    ‖coord (ζ-ξ) / coord ξ‖ = Real.sqrt (n x / m x) := by
  rw [norm_div,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),div_pow,div_eq_div_iff (by positivity) hm.ne']
  exact ((div_eq_div_iff hm.ne' hn.ne').mp
    (show ‖ξ‖^2 / m x = ‖ζ-ξ‖^2 / n x from he)).symm.trans (mul_comm _ _)

theorem image_strict {m n : Plane → ℝ} {x ζ ξ : Plane} {R b : ℝ}
    (hm : 0 < m x) (hn : 0 < n x) (he : ξ ∈ common m n x ζ)
    (hξ : 0 < ‖ξ‖) (hR : ‖ξ‖ ≤ R) (hb : 0 < b) (hz : b ≤ ‖ζ‖) :
    ξ ∈ param ζ (Real.sqrt (n x / m x)) ''
      (good (Real.sqrt (n x / m x)) (b / R) ∩ Ioc (-Real.pi) Real.pi) := by
  let w := coord (ζ-ξ) / coord ξ
  let θ := Complex.arg w
  let r := Real.sqrt (n x / m x)
  have hp := hξ.trans_le hR
  have hd : circleMap 1 r θ * coord ξ = coord ζ := by
    have hr : ‖w‖ = r := ratio hm hn he hξ
    have hu : coord ξ ≠ 0 := norm_pos_iff.mp (by rwa [LinearIsometryEquiv.norm_map])
    rw [circleMap,← hr,Complex.norm_mul_exp_arg_mul_I,add_mul,one_mul]
    change coord ξ + coord (ζ-ξ) / coord ξ * coord ξ = coord ζ
    rw [div_mul_cancel₀ _ hu,← map_add,add_sub_cancel]
  have hl : b / R ≤ ‖circleMap 1 r θ‖ := by
    apply (div_le_iff₀ hp).mpr
    have h := congrArg norm hd
    rw [norm_mul,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at h
    exact hz.trans (h.symm.le.trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))
  have hu := norm_pos_iff.mp ((div_pos hb hp).trans_le hl)
  refine ⟨θ,⟨⟨⟨(Complex.neg_pi_lt_arg w).le,Complex.arg_le_pi w⟩,hl⟩,
    Complex.neg_pi_lt_arg w,Complex.arg_le_pi w⟩,?_⟩
  rw [param,← hd,mul_div_cancel_left₀ _ hu,LinearIsometryEquiv.symm_apply_apply]

theorem image {m n : Plane → ℝ} {x ζ ξ : Plane} {R b : ℝ}
    (hm : 0 < m x) (hn : 0 < n x) (he : ξ ∈ common m n x ζ)
    (hξ : 0 < ‖ξ‖) (hR : ‖ξ‖ ≤ R) (hb : 0 < b) (hz : b ≤ ‖ζ‖) :
    ξ ∈ param ζ (Real.sqrt (n x / m x)) '' good (Real.sqrt (n x / m x)) (b / R) := by
  exact image_mono inter_subset_left (image_strict hm hn he hξ hR hb hz)

#print axioms lip
#print axioms length
#print axioms ratio
#print axioms image_strict
#print axioms image
end Helmholtz.P1S4Circle
end

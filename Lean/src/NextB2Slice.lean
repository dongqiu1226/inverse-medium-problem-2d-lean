import NextB2Scale

/-! Estimate at a single real scale for the localized remainder.
The functions used in strong_one and strong_two are different
parts of the same density, and both are integrable. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar
open MeasureTheory Filter
set_option maxHeartbeats 2100000

variable {A : P1S5Kernel.Matrix} {C R B t : ℝ} {u v : Contrast}

theorem square_freq_le (h : Square (fun ξ => ‖freq v ξ‖) B) : ‖v‖ ≤ B := by
  apply le_of_sq_le_sq _ h.pos
  rw [← freq_norm v,energy]
  exact h.bound

theorem square_down_le (h : Square (fun ξ => ‖down v ξ‖) B) : ‖down v‖ ≤ B := by
  apply le_of_sq_le_sq _ h.pos
  rw [energy]
  exact h.bound

theorem heat_split_bounds (hv : Integrable (⇑v) volume) (ht : t ≠ 0)
    (h : Square (slice 0 v t) B) :
    ∃ u : Contrast, Integrable (⇑u) volume ∧ Integrable (⇑(v-u)) volume ∧
      ‖u‖ ≤ 5*base t*B ∧ ‖down (v-u)‖ ≤ 2*B := by
  obtain ⟨u,hu,hh,he⟩ := split_heat hv ht
  refine ⟨u,hu,hh,square_freq_le ?_,square_down_le ?_⟩
  · refine (h.scale (show 0 ≤ 5*base t from mul_nonneg
      (by norm_num) (base_pos _).le)).transfer (fun _ => norm_nonneg _)
      (Lp.stronglyMeasurable _).measurable.norm ?_
    filter_upwards [he] with ξ hx
    rw [hx.1,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      slice,graph,pow_zero,one_mul,← mul_div_assoc,le_div_iff₀ (denom_pos _ _)]
    exact (show ‖freq v ξ‖*Real.exp (-ratioHeat t ξ)*denom t ξ =
      ‖freq v ξ‖*(Real.exp (-ratioHeat t ξ)*denom t ξ) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (heat_low ht ξ) (norm_nonneg _)).trans_eq (mul_comm _ _))
  · refine (h.scale (by norm_num : (0:ℝ) ≤ 2)).transfer (fun _ => norm_nonneg _)
      (Lp.stronglyMeasurable _).measurable.norm ?_
    filter_upwards [he,down_ae (v-u)] with ξ hx hd
    have hp : 0 ≤ 1-Real.exp (-ratioHeat t ξ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold ratioHeat;positivity)))
    rw [hd,divide,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weightE_pos ξ).le),
      hx.2,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,slice,graph,pow_zero,
      one_mul,← mul_div_assoc,le_div_iff₀ (denom_pos _ _),mul_assoc,
      inv_mul_le_iff₀ (weightE_pos ξ)]
    exact (by simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (heat_high ht ξ) (norm_nonneg (freq v ξ)))

theorem split_slice (v u : Contrast) (t : ℝ) :
    ∀ᵐ ξ ∂volume, slice 2 v t ξ ≤ (base t)⁻¹*graph 2 u ξ + graph 1 (v-u) ξ := by
  filter_upwards [Lp.coeFn_sub (freq v) (freq u)] with ξ hx
  have h : ‖freq v ξ‖ ≤ ‖freq u ξ‖ + ‖freq (v-u) ξ‖ := by
    rw [P1S5Gain.freq_minus,hx,Pi.sub_apply,add_comm]
    exact norm_le_norm_sub_add _ _
  have hw := weightE_pos ξ
  have hb := base_pos t
  have hd := denom_pos t ξ
  unfold slice graph
  rw [pow_one]
  calc
    _ ≤ (weight ξ)^2*(‖freq u ξ‖+‖freq (v-u) ξ‖)/denom t ξ := by gcongr
    _ = (denom t ξ)⁻¹*((weight ξ)^2*‖freq u ξ‖) +
        (weight ξ/denom t ξ)*(weight ξ*‖freq (v-u) ξ‖) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (inv_anti₀ hb (denom_base t ξ)) (by positivity))
      (mul_le_of_le_one_left (by positivity)
        ((div_le_one hd).mpr (denom_weight t ξ)))

theorem slice_schur (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Integrable (⇑v) volume) (ht : t ≠ 0) (h : Square (slice 0 v t) B) :
    Square (slice 2 (ha.bound.act v) t) ((23*M (cover C R))*B) := by
  obtain ⟨u,hu,hd,hl,hh⟩ := heat_split_bounds hv ht h
  have hb := base_pos t
  have hm := ha.bound.mass
  have h₁ := ((strong_two ha he hu).scale (inv_nonneg.mpr hb.le)).enlarge
    (show (base t)⁻¹*(3*(M (cover C R)*‖u‖)) ≤ 15*M (cover C R)*B from calc
      _ ≤ (base t)⁻¹*(3*(M (cover C R)*(5*base t*B))) := by gcongr
      _ = _ := by field_simp <;> ring)
  have h₂ := (strong_one ha hd).enlarge
    (show 4*(M (cover C R)*‖down (v-u)‖) ≤ 8*M (cover C R)*B from calc
      _ ≤ 4*(M (cover C R)*(2*B)) := by gcongr
      _ = _ := by ring)
  have hs := h₁.add h₂
  rw [show 15*M (cover C R)*B+8*M (cover C R)*B = 23*M (cover C R)*B by ring] at hs
  refine hs.transfer (slice_nonneg _ _ _) (slice_meas _ _ _) ?_
  rw [act_sub]
  exact split_slice _ _ _

theorem square_of_integral {f : Majorant} (hf : Measurable f) (hp : ∀ ξ, 0 ≤ f ξ)
    (hi : Integrable (fun ξ => f ξ^2)) :
    Square f (Real.sqrt (∫ ξ, f ξ^2)) :=
  ⟨hp,hf,hi,Real.sqrt_nonneg _,(Real.sq_sqrt
    (integral_nonneg (fun _ => sq_nonneg _))).symm.le⟩

theorem slice_bound (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Integrable (⇑v) volume) (ht : t ≠ 0) :
    (∫ ξ, slice 2 (ha.bound.act v) t ξ^2) ≤
      (23*M (cover C R))^2*(∫ ξ, slice 0 v t ξ^2) := by
  have h := square_of_integral (slice_meas 0 v t) (slice_nonneg 0 v t)
    (slice_int (graph_zero v) t)
  refine (slice_schur ha he hv ht h).bound.trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

end Helmholtz.Simple.Upper.HalfOrder
end

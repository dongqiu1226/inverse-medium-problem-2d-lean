import CnPartial

/-!
Appendix A, formula (trace). A nonnegative continuous majorant depending only on the first coordinate suffices for all measurable graphs as well as curves traversed at nonconstant speed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

variable {v : ℝ → ℝ → ℂ} {ε : ℝ}

theorem Rapid.row (h : Rapid v) (x : ℝ) : Continuous (v x) ∧ Integrable (v x) := by
  obtain ⟨C,hC,hv⟩ := h.bound
  have hc : Continuous (v x) := h.1.comp (continuous_const.prodMk continuous_id)
  refine ⟨hc,(decay_integrable.const_mul (C*decay x)).mono' hc.aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun η => (hv x η).1

theorem Rapid.col (h : Rapid v) (η : ℝ) :
    Continuous (fun x => v x η) ∧ Integrable (fun x => v x η) ∧
      Integrable (fun x => ‖v x η‖^2) := by
  obtain ⟨C,hC,hv⟩ := h.bound
  have hc : Continuous (fun x => v x η) := h.1.comp (continuous_id.prodMk continuous_const)
  have hi := (decay_integrable.const_mul C).mul_const (decay η)
  have hn : Integrable (fun x => v x η) :=
    hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => (hv x η).1)
  refine ⟨hc,hn,(hn.norm.const_mul C).mono' (hc.norm.pow 2).aestronglyMeasurable ?_⟩
  filter_upwards with x
  have h₁ := mul_le_of_le_one_right hC.le (decay_le x)
  have h₂ := mul_le_of_le_one_right (mul_nonneg hC.le (decay_pos x).le) (decay_le η)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right ((hv x η).1.trans (h₂.trans h₁)) (norm_nonneg _)

theorem Rapid.density_cont (h : Rapid v) (ε : ℝ) :
    Continuous (Function.uncurry (density v ε)) := by
  exact (show Continuous (fun p : ℝ × ℝ => weight ε p.2) by unfold weight; fun_prop).mul
    (h.1.norm.pow 2)

theorem Rapid.envelope_cont (h : Rapid v) (hε : 0 < ε) (he : ε ≤ 1) :
    Continuous (envelope v ε) := by
  obtain ⟨C,hC,hv⟩ := h.bound
  have hc := h.density_cont ε
  have hrow (x : ℝ) : Continuous (density v ε x) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hcol (η : ℝ) : Continuous (fun x => density v ε x η) :=
    hc.comp (continuous_id.prodMk continuous_const)
  refine continuous_of_dominated (F := density v ε)
    (fun x => (hrow x).aestronglyMeasurable) ?_ (decay_integrable.const_mul (2*C^2))
    (Eventually.of_forall hcol)
  intro x
  filter_upwards with η
  exact ((hv x η).2 _ hε he).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (decay_le x)) (decay_pos η).le)

theorem Rapid.density_row (h : Rapid v) (hε : 0 < ε) (he : ε ≤ 1) (x : ℝ) :
    Integrable (density v ε x) := by
  obtain ⟨C,hC,hv⟩ := h.bound
  have hc : Continuous (density v ε x) :=
    (h.density_cont ε).comp (continuous_const.prodMk continuous_id)
  exact (decay_integrable.const_mul (2*C^2*decay x)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun η => (hv x η).2 _ hε he)

theorem envelope_nn (v : ℝ → ℝ → ℂ) (hε : 0 < ε) (x : ℝ) : 0 ≤ envelope v ε x :=
  integral_nonneg (fun η => mul_nonneg (weight_pos hε η).le (sq_nonneg _))

theorem Rapid.envelope_int (h : Rapid v) (hε : 0 < ε) (he : ε ≤ 1) :
    Integrable (envelope v ε) := by
  obtain ⟨C,hC,hv⟩ := h.bound
  have hi := (decay_integrable.const_mul (2*C^2)).mul_const (∫ η, decay η)
  refine hi.mono' (h.envelope_cont hε he).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖∫ η, density v ε x η‖ ≤ (2*C^2 * decay x)*(∫ η, decay η)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (decay_integrable.const_mul (2*C^2*decay x))
    (Eventually.of_forall fun η => (hv x η).2 _ hε he)

theorem Rapid.density_int (h : Rapid v) (hε : 0 < ε) (he : ε ≤ 1) :
    Integrable (Function.uncurry (density v ε)) (volume.prod volume) := by
  refine (integrable_prod_iff (h.density_cont ε).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (h.density_row hε he),?_⟩
  have hn (x η : ℝ) : ‖density v ε x η‖ = density v ε x η :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg
      (mul_nonneg (weight_pos hε η).le (sq_nonneg _)))
  change Integrable (fun x => ∫ η, ‖density v ε x η‖)
  simp_rw [hn]
  exact h.envelope_int hε he

theorem pointwise {f : Fn} {O : Frame} (hi : Inversion) (hf : test f)
    (h : Rapid (vertical O f)) (hε : 0 < ε) (he : ε ≤ 1/2)
    (x y : ℝ) :
    (f (point O x y))^2 ≤ 4*(-Real.log ε)*envelope (vertical O f) ε x := by
  let v := vertical O f x
  obtain ⟨hc,ht⟩ := h.row x
  obtain ⟨h₁,h₂⟩ := slice_reg hf O x
  have hv : |f (point O x y)| ≤ ∫ η, ‖v η‖ := by
    have he' : ‖slice O f x y‖ = |f (point O x y)| := by simp [slice]
    rw [← he',hi _ h₁ h₂ ht y]
    apply (norm_integral_le_integral_norm _).trans_eq
    simp only [norm_mul,char_norm,one_mul,v,vertical]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans
    (vertical_cauchy hε he hc.norm ht.norm (fun η => norm_nonneg _)
      (h.density_row hε (by linarith) x))

theorem envelope_mass {f : Fn} {O : Frame} (hP : Plancherel)
    (h : Rapid (vertical O f)) (hε : 0 < ε) (he : ε ≤ 1) :
    (∫ x, envelope (vertical O f) ε x) =
      ∫ η, weight ε η * ∫ ξ, ‖total O f ξ η‖^2 := by
  unfold envelope
  rw [integral_integral_swap (f := density (vertical O f) ε) (h.density_int hε he)]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  obtain ⟨hc,hi,hq⟩ := h.col η
  have ha := (hP _ hc hi hq).2
  unfold density total
  simp only [integral_const_mul,ha]

#print axioms Rapid.row
#print axioms Rapid.col
#print axioms Rapid.density_cont
#print axioms Rapid.envelope_cont
#print axioms Rapid.density_row
#print axioms envelope_nn
#print axioms Rapid.envelope_int
#print axioms Rapid.density_int
#print axioms pointwise
#print axioms envelope_mass

end Helmholtz.Concentration.Shortening.Rounding.Trace
end

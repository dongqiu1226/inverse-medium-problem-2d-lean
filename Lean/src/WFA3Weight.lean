import Helmholtz.P1Path

/-! Lemma 4.7, lines 1155–1165. The two spectral densities
each supply (2πh)⁻¹ and the adjoint of J₊ supplies −i/h.
The second coordinate in the time vector is the positive causal
time. The two factors of χ(E) are included in the spectral legs. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.P1Path
open scoped Real
namespace Helmholtz.WFA3

abbrev Sample := ℝ × Times

def slab (a b T : ℝ) : Set Sample :=
  Icc a b ×ˢ Icc (fun _ => -T) (fun _ => T)

def causal (a b T : ℝ) : Set Sample :=
  slab a b T ∩ {u | 0 < u.2 1}

theorem compact_slab (a b T : ℝ) : IsCompact (slab a b T) :=
  isCompact_Icc.prod isCompact_Icc

theorem measurable_causal (a b T : ℝ) : MeasurableSet (causal a b T) :=
  (compact_slab a b T).measurableSet.inter
    (measurableSet_lt measurable_const ((measurable_pi_apply 1).comp measurable_snd))

theorem finite_causal (a b T : ℝ) :
    IsFiniteMeasure ((volume : Measure Sample).restrict (causal a b T)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono inter_subset_left) (compact_slab a b T).measure_lt_top

def amplitude (ω : ℝ → ℝ) (u : Sample) : ℂ :=
  Complex.I * u.1 / (2 * (π : ℂ))^2 *
    ω (u.2 0) * ω (u.2 1) * ω (u.2 2)

def weight (ω : ℝ → ℝ) (h : ℝ) (u : Sample) : ℂ :=
  amplitude ω u * (h:ℂ)⁻¹ *
    Complex.exp (((u.2 0 - u.2 1 + u.2 2) * u.1 / h : ℝ) * Complex.I)

theorem normalize (E h : ℂ) (hh : h ≠ 0) :
    -E*h^2*((2*(π:ℂ)*h)⁻¹)^2*(-Complex.I/h) =
      Complex.I*E/(2*(π:ℂ))^2*h⁻¹ := by
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp


theorem amplitude_cont {ω : ℝ → ℝ} (hω : Continuous ω) : Continuous (amplitude ω) := by
  unfold amplitude
  fun_prop

theorem weight_cont {ω : ℝ → ℝ} (hω : Continuous ω) (h : ℝ) :
    Continuous (weight ω h) := by
  have ha := amplitude_cont hω
  unfold weight
  fun_prop

theorem weight_bound {ω : ℝ → ℝ} (hω : Continuous ω) (a b T : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u ∈ causal a b T,
      ‖weight ω h u‖ ≤ A * (h^2)⁻¹ := by
  obtain ⟨C,hC⟩ := (compact_slab a b T).exists_bound_of_continuousOn
    (amplitude_cont hω).continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro h hh hu u hx
  rw [weight,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hh.le]
  exact mul_le_mul ((hC _ hx.1).trans (le_abs_self _))
    (one_div_le_one_div_of_le (by positivity : 0 < h^2)
      (show h^2 ≤ h by rw [sq]; exact mul_le_of_le_one_right hh.le hu) |> fun hle => by simpa only [one_div] using hle)
    (by positivity) (abs_nonneg _)

#print axioms compact_slab
#print axioms measurable_causal
#print axioms finite_causal
#print axioms normalize
#print axioms amplitude_cont
#print axioms weight_cont
#print axioms weight_bound
end Helmholtz.WFA3
end

import WFC3BandNorm
import WFC0Half

/-! An explicit smooth radial symbol for the comparison window.
At h = 3/(2N), the entire shell is in its unit plateau. -/
noncomputable section
open Filter Set MeasureTheory Helmholtz.Data Helmholtz.Critical.WFC0
open scoped Real FourierTransform ContDiff
namespace Helmholtz.Instability.Strip.Band

def symbol (x : Plane) : ℝ :=
  Real.smoothTransition (2*‖x‖^2-1) * Real.smoothTransition (5-‖x‖^2)

def cutoff (h : ℝ) (ξ : Plane) : ℝ := symbol (h • ((2*π:ℝ) • ξ))

theorem symbol_smooth : ContDiff ℝ ∞ symbol :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem symbol_support : tsupport symbol ⊆ {x : Plane | 1/2 < ‖x‖ ∧ ‖x‖ < 4} := by
  have h : tsupport symbol ⊆ {x : Plane | ‖x‖^2 ∈ Icc (1/2:ℝ) 5} := by
    refine closure_minimal ?_ (isClosed_Icc.preimage (continuous_norm.pow 2))
    intro x hx
    constructor
    · by_contra! he
      exact hx (by rw [symbol,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
    · by_contra! he
      exact hx (by rw [symbol, Real.smoothTransition.zero_of_nonpos
        (show 5 - ‖x‖^2 ≤ 0 by linarith),mul_zero])
  intro x hx
  obtain ⟨ha,hb⟩ := h hx
  constructor <;> nlinarith [norm_nonneg x]

theorem symbol_bounded (x : Plane) : |symbol x| ≤ 1 := by
  unfold symbol
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem symbol_one {x : Plane} (h : ‖x‖ ∈ Icc (1:ℝ) 2) : symbol x = 1 := by
  rw [symbol,Real.smoothTransition.one_of_one_le (by nlinarith [h.1]),
    Real.smoothTransition.one_of_one_le (by nlinarith [h.1,h.2]),one_mul]

theorem plateau {N : ℝ} (hn : 0 < N) {ξ : Plane} (h : ξ ∈ shell N) :
    cutoff (3/(2*N)) ξ = 1 := by
  have ha : 2 * (N/(2*π))/3 ≤ ‖ξ‖ := le_of_not_gt fun he => h (Or.inl he)
  have hb : ‖ξ‖ ≤ 4 * (N/(2*π))/3 := le_of_not_gt fun he => h (Or.inr he)
  apply symbol_one
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 3/(2*N)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
  constructor
  · refine le_trans (b:=3/(2*N)*(2*π*(2*(N/(2*π))/3))) ?_ ?_
    · exact le_of_eq (by field_simp)
    · gcongr
  · refine le_trans (b:=3/(2*N)*(2*π*(4*(N/(2*π))/3))) ?_ ?_
    · gcongr
    · exact le_of_eq (by field_simp <;> norm_num)

theorem lower {p m : Medium} (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n)
    {N : ℝ} (hn : 0 < N)
    (h : energyError p m ^ 2 / 4 ≤ ∫ ξ in shell N, density p m ξ) :
    energyError p m / 2 ≤ normAt p m (cutoff (3/(2*N))) := by
  let w := cutoff (3/(2*N))
  have hw : Measurable w :=
    (symbol_smooth.continuous.comp
      (show Continuous (fun ξ : Plane => (3/(2*N)) • ((2*π:ℝ) • ξ)) by fun_prop)).measurable
  have hi := (bounded_weight hp hm hw zero_le_one (fun ξ => symbol_bounded _)).1
  have he : (∫ ξ in shell N, density p m ξ) =
      ∫ ξ in shell N, w ξ^2 * density p m ξ := by
    have hs : MeasurableSet (shell N) :=
      ((isOpen_lt continuous_norm continuous_const |>.union
        (isOpen_lt continuous_const continuous_norm)).measurableSet).compl
    apply setIntegral_congr_fun hs
    intro ξ hξ
    simp only [w,plateau hn hξ,one_pow,one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,show (2:ℝ)^2 = 4 by norm_num]
  refine h.trans (he.le.trans ?_)
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))

#print axioms symbol_smooth
#print axioms symbol_support
#print axioms symbol_bounded
#print axioms symbol_one
#print axioms plateau
#print axioms lower
end Helmholtz.Instability.Strip.Band
end

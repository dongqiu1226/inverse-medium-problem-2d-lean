import Helmholtz.P1S6Parseval

/-! Section 6. Complex data, real orthogonal modes and exact mass splitting. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def mass (u : ℝ → ℂ) := ∫ y, ‖u y‖^2
def moment (u : ℝ → ℂ) (e : ℝ → ℝ) := ∫ y, u y * (e y:ℂ)
def portion (u : ℝ → ℂ) (e : ℝ → ℝ) := ‖moment u e‖^2 / pair e e
def tail (q : ℝ) (m : ℕ) (u : ℝ → ℂ) :=
  pair (residual q (Complex.re ∘ u) m) (residual q (Complex.re ∘ u) m) +
  pair (residual q (Complex.im ∘ u) m) (residual q (Complex.im ∘ u) m)

structure Test (u : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u

variable {u : ℝ → ℂ} {e : ℝ → ℝ} {m : ℕ} {q : ℝ}

theorem Test.re (hu : Test u) (q : ℝ) : Strong q (Complex.re ∘ u) :=
  Strong.of_compact q (Complex.reCLM.contDiff.comp hu.smooth) (hu.compact.comp_left rfl)

theorem Test.im (hu : Test u) (q : ℝ) : Strong q (Complex.im ∘ u) :=
  Strong.of_compact q (Complex.imCLM.contDiff.comp hu.smooth) (hu.compact.comp_left rfl)

theorem Test.mass_split (hu : Test u) :
    mass u = pair (Complex.re ∘ u) (Complex.re ∘ u) +
      pair (Complex.im ∘ u) (Complex.im ∘ u) := by
  have hr := (hu.re 0).toDecays
  have hi := (hu.im 0).toDecays
  unfold mass pair
  simp_rw [Complex.sq_norm,Complex.normSq_apply]
  exact integral_add (hr.mul hr).integrable (hi.mul hi).integrable

theorem Test.moment_integrable (hu : Test u) (he : Continuous e) :
    Integrable (fun y => u y * (e y:ℂ)) :=
  (hu.smooth.continuous.mul (Complex.continuous_ofReal.comp he)).integrable_of_hasCompactSupport hu.compact.mul_right

theorem Test.portion_split (hu : Test u) (he : Continuous e) :
    portion u e = (coefficient (Complex.re ∘ u) e)^2 * pair e e +
      (coefficient (Complex.im ∘ u) e)^2 * pair e e := by
  have h := hu.moment_integrable he
  have hr : (moment u e).re = pair (Complex.re ∘ u) e := by
    simpa [moment,pair,Complex.mul_re] using (integral_re h).symm
  have hi : (moment u e).im = pair (Complex.im ∘ u) e := by
    simpa [moment,pair,Complex.mul_im] using (integral_im h).symm
  rw [portion,Complex.sq_norm,Complex.normSq_apply,hr,hi]
  unfold coefficient
  by_cases hp : pair e e = 0
  · simp [hp]
  field_simp

theorem Test.parseval (hu : Test u) (hm : (m:ℝ) ≤ q) :
    mass u = tail q m u + ∑ j ∈ Finset.range m, portion u (mode q j) := by
  have hs : ∀ j, portion u (mode q j) =
      (coefficient (Complex.re ∘ u) (mode q j))^2 * pair (mode q j) (mode q j) +
      (coefficient (Complex.im ∘ u) (mode q j))^2 * pair (mode q j) (mode q j) :=
    fun j => hu.portion_split (ladder_smooth (q-j) j).continuous
  simp_rw [hs,Finset.sum_add_distrib]
  rw [hu.mass_split,(hu.re q).energy hm,(hu.im q).energy hm,tail]
  ring

theorem portion_nonneg (u : ℝ → ℂ) (e : ℝ → ℝ) : 0 ≤ portion u e :=
  div_nonneg (sq_nonneg _) (pair_nonneg _)

theorem tail_nonneg (q : ℝ) (m : ℕ) (u : ℝ → ℂ) : 0 ≤ tail q m u :=
  add_nonneg (pair_nonneg _) (pair_nonneg _)

#print axioms Test.re
#print axioms Test.im
#print axioms Test.mass_split
#print axioms Test.moment_integrable
#print axioms Test.portion_split
#print axioms Test.parseval
#print axioms portion_nonneg
#print axioms tail_nonneg
end Helmholtz.Instability.P1Strip

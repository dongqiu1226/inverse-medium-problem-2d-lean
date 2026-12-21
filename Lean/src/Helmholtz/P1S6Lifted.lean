import Helmholtz.P1S6Hamilton

/-! Lemma 6.3, lines 2513–2555. Class C. Lift the ordinary Hamilton flow to α=N³b, retaining all initial derivatives including b. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {q r : E → ℝ}
    {N C : ℝ} {L n : ℕ} {x : Phase E}

variable {φ : ℝ → Phase E → E × E}

def project : Phase E →L[ℝ] E × E := pos.prod mom

def lifted (N : ℝ) (φ : ℝ → Phase E → E × E) (t : ℝ) (x : Phase E) : Phase E :=
  ((φ t x).1,(φ t x).2,N^3 * par x)

def velocity (J : (E →L[ℝ] ℝ) →L[ℝ] E) (r q : E → ℝ) (b : ℝ) (z : E × E) :=
  ((2:ℝ) • z.2,J (fderiv ℝ r z.1) + b • J (fderiv ℝ q z.1))

theorem project_le : ‖project (E:=E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1,x.2.1)‖ ≤ _
  rw [Prod.norm_def,one_mul]
  exact max_le (norm_fst_le x) ((norm_fst_le x.2).trans (norm_snd_le x))

theorem lifted_smooth (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (N : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (lifted N φ)) := by
  exact hφ.fst.prodMk (hφ.snd.prodMk ((contDiff_const (c:=N^3)).mul
    ((par (E:=E)).contDiff.comp contDiff_snd)))

theorem lifted_initial (init : ∀ y, φ 0 y = project y) (N : ℝ) :
    lifted N φ 0 = liftB N := by
  funext y
  unfold lifted
  rw [init]
  rfl

theorem lifted_parameter (hb : |par x| ≤ (N^3)⁻¹) (hN : 1 ≤ N) (t : ℝ) :
    |par (lifted N φ t x)| ≤ 1 := by
  have hp := pow_pos (zero_lt_one.trans_le hN) 3
  change |N^3 * par x| ≤ 1
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (mul_inv_cancel₀ hp.ne')

theorem lifted_equation (hN : 0 < N)
    (ode : ∀ t y, HasDerivAt (fun s => φ s y) (velocity J r q (par y) (φ t y)) t)
    (t : ℝ) (x : Phase E) :
    HasDerivAt (fun s => lifted N φ s x) (field J r q N (lifted N φ t x)) t := by
  have h := (ode t x).fst.prodMk ((ode t x).snd.prodMk (hasDerivAt_const t (N^3 * par x)))
  have he : field J r q N (lifted N φ t x) =
      ((velocity J r q (par x) (φ t x)).1,(velocity J r q (par x) (φ t x)).2,(0:ℝ)) := by
    let z := φ t x
    change ((2:ℝ) • z.2,(0:E),(0:ℝ)) + ((0:E),J (fderiv ℝ r z.1),(0:ℝ)) +
      (N^3 * par x) • ((N^3)⁻¹ • ((0:E),J (fderiv ℝ q z.1),(0:ℝ))) =
      ((2:ℝ) • z.2,J (fderiv ℝ r z.1) + par x • J (fderiv ℝ q z.1),(0:ℝ))
    rw [smul_smul,mul_comm (N^3),mul_assoc,mul_inv_cancel₀ (pow_pos hN _).ne',mul_one]
    ext <;> simp
  rw [he]
  exact h

#print axioms project
#print axioms lifted
#print axioms velocity
#print axioms project_le
#print axioms lifted_smooth
#print axioms lifted_initial
#print axioms lifted_parameter
#print axioms lifted_equation
end Helmholtz.Instability.P1Flow


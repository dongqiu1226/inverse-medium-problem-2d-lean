import P1S5SourceMass
import P1S5FlightArea

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
A differentiated ray has three scalar coefficients, one multiplying
the test and one for each Cartesian derivative. All estimates
are taken on the physical time interval, including its endpoints.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

variable {b T c : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry}

abbrev RayCoeffs := ℝ × ℝ → ℝ → Fin 3 → ℝ

def jacobiIntegrand (n : Medium) (u : Rays) (A : RayCoeffs) (f : Plane → ℝ)
    (q : ℝ × ℝ) (t : ℝ) :=
  let x := (u n q t).1
  (A q t 0 * f x + A q t 1 * component f 0 x + A q t 2 * component f 1 x) / n.n x

def BoundedCoeffs (A : RayCoeffs) (τ : ExitTimes) (n : Medium) (q : ℝ × ℝ) (M : ℝ) : Prop :=
  ∀ t ∈ Icc 0 (τ n q), A q t 0 ^ 2 + A q t 1 ^ 2 + A q t 2 ^ 2 ≤ M

variable {A : RayCoeffs} {M : ℝ} {q : ℝ × ℝ}

theorem jacobi_sub (hf : TestSource f v) (hg : TestSource g w) :
    jacobiIntegrand n u A (f-g) q =
      jacobiIntegrand n u A f q - jacobiIntegrand n u A g q := by
  funext t
  simp only [jacobiIntegrand,component,Pi.sub_apply,
    fderiv_sub (hf.regular.differentiable (by norm_num) _)
      (hg.regular.differentiable (by norm_num) _),sub_apply]
  ring

theorem jacobi_square (hc : 0 < c) (hn : ∀ x, c ≤ n.n x)
    (ha : BoundedCoeffs A τ n q M) (hm : 0 < M)
    (u : Rays) (f : Plane → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (τ n q)) :
    jacobiIntegrand n u A f q t ^ 2 ≤
      (M / c) * (sourceMass f (u n q t).1 / n.n (u n q t).1) := by
  let x := (u n q t).1
  have h (a b d y z r : ℝ) :
      (a*y+b*z+d*r)^2 ≤ (a^2+b^2+d^2)*(y^2+z^2+r^2) := by
    nlinarith only [sq_nonneg (a*z-b*y),sq_nonneg (a*r-d*y),sq_nonneg (b*r-d*z)]
  have hp := sourceMass_nonnegative f x
  have hh := (h (A q t 0) (A q t 1) (A q t 2) (f x) (component f 0 x)
    (component f 1 x)).trans (mul_le_mul_of_nonneg_right (ha t ht) hp)
  unfold jacobiIntegrand
  dsimp only
  rw [div_pow,div_mul_div_comm]
  exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hm.le hp) (mul_pos hc (n.pos x))
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hn x) (n.pos x).le))

#print axioms jacobi_sub
#print axioms jacobi_square
end Helmholtz.Interfaces.RayForms
end

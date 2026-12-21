import P1S5GradPair
import P1S5SpatialAction

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3102–3112.
Take spatial derivatives of the actual Newton interpolant before
continuing the energy identity from integer orbits. No analyticity
in the spatial point is used.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 300000
open Helmholtz.Concentration.MetricPair

def act (F : Family) (a : GenField) (x : JetField) : JetField :=
  fun y t => F (a y t) (x y t)

variable {z : Plane} {F : Family} {a : GenField} {x : JetField} {D n : ℕ}

theorem orbit_spatial_polynomial (hf : MapsSpatial F) (ha : SData z a D)
    (hx : SJet z x D) (hn : n ≤ D) (v : Plane) (t : ℝ) (r : ℕ) :
    isPolynomial (fun w => gradC (act (orbitN F w r) a x) z v t 0 n) := by
  induction r with
  | zero =>
    have he (w : ℂ) : act (orbitN F w 0) a x = x := by
      funext y θ i
      simp only [act,orbitN,interpolant,Polynomial.eval_C]
    simp only [he]
    exact isPolynomial.const (gradC x z v t 0 n)
  | succ r ih =>
    let q : Field := fun y θ => iterDiff F r (a y θ) (x y θ) (n,0)
    have hq : Spatial z q := hf.difference r ha hx n 0 hn
    have he (w : ℂ) : gradC (act (orbitN F w (r+1)) a x) z v t 0 n =
        gradC (act (orbitN F w r) a x) z v t 0 n +
          (newton (r+1)).eval w * Dx z v q t := by
      let u : Field := fun y θ => orbitN F w r (a y θ) (x y θ) (n,0)
      have hu : Spatial z u := hf.interpolated w r ha hx n 0 hn
      have h : (fun y θ => act (orbitN F w (r+1)) a x y θ (n,0)) =
          fun y θ => u y θ + (newton (r+1)).eval w * q y θ := by
        funext y θ
        simp only [u,q,act,orbitN,iterDiff,interpolant,Polynomial.eval_add,
          Polynomial.eval_mul,Polynomial.eval_C]
      unfold gradC
      rw [h,Dx_add hu (hq.scale _),Dx_scale hq]
      rfl
    simp only [he]
    have hw : isPolynomial (fun w => (newton (r+1)).eval w) := ⟨newton (r+1),fun _ => rfl⟩
    exact ih.add (hw.mul (isPolynomial.const (Dx z v q t)))

theorem half_grad_poly (hf : MapsSpatial F) (ha : SData z a D)
    (hx : SJet z x D) (hn : n ≤ D) (i : Fin 2) (t : ℝ) :
    isPolynomial (fun w => gradients (act (halfIter F w) a x) z t i n) := by
  cases n with
  | zero =>
    simp only [gradients,consC]
    exact isPolynomial.const (direction t i:ℂ)
  | succ n =>
    have he (w : ℂ) : gradients (act (halfIter F w) a x) z t i (n+1) =
        gradC (act (orbitN F w (n+1)) a x) z (basisVec i) t 0 n := by
      unfold gradients consC gradC act halfIter orbit orbitN order
      rfl
    simp only [he]
    exact orbit_spatial_polynomial hf ha hx (n:=n) (by omega) (basisVec i) t (n+1)

theorem half_trace_poly (hf : MapsSpatial F) (ha : SData z a D)
    (hx : SJet z x D) (hn : n ≤ D) (t : ℝ) :
    isPolynomial (fun w => traceC (act (halfIter F w) a x) z t n) := by
  simp only [traceC,prodC]
  apply isPolynomial.sum
  intro i _
  apply isPolynomial.sum
  intro k hk
  have h : k ≤ n := by have := mem_range.mp hk;omega
  exact (half_grad_poly hf ha hx (h.trans hn) i t).mul
    (half_grad_poly hf ha hx ((Nat.sub_le n k).trans hn) i t)

#print axioms orbit_spatial_polynomial
#print axioms half_grad_poly
#print axioms half_trace_poly
end Helmholtz.P1S5Flow
end

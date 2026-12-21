import GeStationaryArc

/-!
Lemma 5.7, lines 1765–1768 and 1880–1889. Classification C.
The arclength Hessian from Lemma 5.6 is evaluated separately at
both orientations. Multiplication by μ cancels one inverse-square
weight. The remaining absolute constant is exactly 1/(32π).
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

def Optics.mu (F : Optics) (q : PairX) (e : Bool) :=
  F.cosine q.1 (F.endpoint q e)

def Endpoint (F : Optics) (q : PairX) (e : Bool) (c : ℝ) :=
  let t := F.endpoint q e
  0 < F.fromBoundary q.1 t ∧ 0 < F.fromBoundary q.2 t ∧
  c ≤ F.mu q e ∧ F.mu q e ≤ 1 ∧ F.cosine q.2 t = F.mu q e ∧
  F.hess q e = (F.mu q e)^2 * F.jacobi q /
    (gapRadius q * F.fromBoundary q.1 t * F.fromBoundary q.2 t)

def Geometry (F : Optics) (R c : ℝ) :=
  0 < c ∧ c ≤ 1 ∧ Measurable F.jacobi ∧ (∀ e, Measurable (fun q ↦ F.mu q e)) ∧
    ∀ q, Distinct R q → c*gapRadius q ≤ F.jacobi q ∧ ∀ e, Endpoint F q e c

def multiplier (σ τ : Bool) (m : ℝ) :=
  if σ then (if τ then m^2 else 1) else (if τ then 1 else (m^2)⁻¹)

def oneSide (F : Optics) (σ τ : Bool) (q : PairX) (e : Bool) :=
  multiplier σ τ (F.mu q e) / (32*π*F.jacobi q)

def model (F : Optics) (σ τ : Bool) (q : PairX) :=
  ∑ e : Bool, oneSide F σ τ q e

variable {F : Optics} {R c k : ℝ} {q : PairX}

theorem base_squared {x : Plane} {t : ℝ} (h : 0 < F.fromBoundary x t) :
    (F.base x t)^2 = (8*π*F.fromBoundary x t)⁻¹ := by
  rw [Optics.base,inv_pow,Real.sq_sqrt (by positivity)]

theorem jacobi_side (h : Geometry F R c) (hq : Distinct R q) (hk : 0 < k)
    (σ τ e : Bool) (χ : ℝ → ℝ) :
    k*F.contribution k q (mainAmplitude F σ τ χ q) e =
      (χ (F.endpoint q e))^2 * oneSide F σ τ q e := by
  obtain ⟨hc,_,_,_,hr⟩ := h
  obtain ⟨hj,he⟩ := hr q hq
  obtain ⟨hx,hz,hμ,_,hm,hh⟩ := he e
  have hp := hc.trans_le hμ
  have hd := hq.gap
  have hJ := (mul_pos hc hd).trans_le hj
  have hmain (x : Plane) (t : ℝ) (a : Bool) :
      F.amplitude a x t = (if a then F.cosine x t else 1)*F.base x t := by
    cases a <;> simp [Optics.amplitude]
  have hx' : F.cosine q.1 (F.endpoint q e) = F.mu q e := rfl
  rw [Optics.contribution,mainAmplitude,hmain,hmain,hx',hm,hh,oneSide]
  simp only [mul_pow,base_squared hx,base_squared hz]
  cases σ <;> cases τ <;> simp [multiplier] <;> field_simp <;> ring

#print axioms base_squared
#print axioms jacobi_side
end Helmholtz.Paper.Stationary
end

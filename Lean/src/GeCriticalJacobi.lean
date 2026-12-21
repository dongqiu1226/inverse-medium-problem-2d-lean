import GeCriticalProjection

/-!
Lemmas 5.2 and 5.6, lines 1478–1479 and 1760–1768. Classification C.
Use the shifted initial conditions on the same ray. In particular
the order of the two interior points is not preassigned.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

open Helmholtz.Simple.FiniteMorse.RealArc

abbrev RFunction := ℝ → ℝ

def ForwardJacobi (K : RFunction) (T d a J : ℝ) :=
  ∃ h h' : RFunction, JacobiOn K h h' T ∧ h d = 0 ∧ h' d = 1 ∧ h a = J

def OrderedJacobi (K : RFunction) (T d a J : ℝ) :=
  0 < J ∧ ForwardJacobi K T (min d a) (max d a) J

variable {K c c' j j' : RFunction} {d a J T : ℝ}

theorem OrderedJacobi.value (h : OrderedJacobi K T d a J)
    (hg : BasisPair K c c' j j' T) (hd : d ∈ Icc (0:ℝ) T) (ha : a ∈ Icc (0:ℝ) T) :
    |c d*j a-j d*c a| = J := by
  obtain ⟨hp,f,f',hf,h₀,h₁,h₂⟩ := h
  rcases le_total d a with he|he
  · rw [min_eq_left he] at h₀ h₁
    rw [max_eq_right he] at h₂
    rw [← hg.translated hf hd ha h₀ h₁,h₂,abs_of_pos hp]
  · rw [min_eq_right he] at h₀ h₁
    rw [max_eq_left he] at h₂
    rw [show c d*j a-j d*c a = -(c a*j d-j a*c d) by ring,abs_neg,
      ← hg.translated hf ha hd h₀ h₁,h₂,abs_of_pos hp]

/-- Symmetry of the forward and backward Dirichlet normalizations. -/
theorem symmetry {f f' g g' : RFunction} (hf : JacobiOn K f f' T)
    (hg : JacobiOn K g g' T) (hd : d ∈ Icc (0:ℝ) T) (ha : a ∈ Icc (0:ℝ) T)
    (h₀ : f d = 0) (h₁ : f' d = 1) (h₂ : g a = 0) (h₃ : g' a = -1) :
    f a = g d := by
  have he := hf.preserve hg ha hd
  simp only [wronskian,h₀,h₁,h₂,h₃] at he
  linarith

def JacobiAlong (F : Optics) (b : ℝ) (V : Directions) (q : PairX) (s : ℝ) :=
  let d := F.travel q.1 s
  let a := F.travel q.2 s
  ∃ T : ℝ, ∃ K c c' j j' : RFunction, BasisPair K c c' j j' T ∧
    d ∈ Icc (0:ℝ) T ∧ a ∈ Icc (0:ℝ) T ∧
    Variation V q.1 b s T d K ∧ Variation V q.2 b s T a K ∧
    0 < j d ∧ 0 < j a ∧ F.fromBoundary q.1 s = j d ∧ F.fromBoundary q.2 s = j a ∧
    OrderedJacobi K T d a (F.jacobi q)

variable {F : Optics} {b R s : ℝ} {n : Index} {V : Directions} {q : PairX}

/-- The actual arclength Hessian of the normalized distance difference. -/
theorem Heading.hessian (h : Heading F b R n V) (hr : 1 < R) (hb : R < b)
    (hq : Distinct R q) (he : V q.1 s = V q.2 s)
    (hj : JacobiAlong F b V q s) :
    |iteratedDeriv 2 (scaled F q) s| =
      F.cosine q.1 s^2 * F.jacobi q /
        (gapRadius q * F.fromBoundary q.1 s * F.fromBoundary q.2 s) := by
  obtain ⟨T,K,c,c',j,j',hg,hd,ha,hv,hw,h₀,h₁,h₂,h₃,ho⟩ := hj
  have hx := h.jacobi_rate hr hb hq.1 hg hv hd h₀
  have hz := h.jacobi_rate hr hb hq.2.1 hg hw ha h₁
  rw [h.projection hr hb hq he,hx,hz,h.same hr hb hq he,h₂,h₃,
    ← ho.value hg hd ha]
  apply normalized_abs hq.gap h₀ h₁
  field_simp
  <;> ring

theorem Heading.endpoint (h : Heading F b R n V) (hr : 1 < R) (hb : R < b)
    (hq : Distinct R q) {e : Bool} {a : ℝ} (ha : a ≤ angleFloor b R)
    (he : V q.1 (F.endpoint q e) = V q.2 (F.endpoint q e))
    (hj : JacobiAlong F b V q (F.endpoint q e)) :
    Endpoint F q e a := by
  have hh := h.hessian hr hb hq he hj
  have hc := (h.cosine hr hb hq.1 (F.endpoint q e)).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₀,h₁,h₂,h₃,_⟩ := hj
  exact ⟨h₀.trans_eq h₂.symm,h₁.trans_eq h₃.symm,ha.trans hc.1,hc.2,
    h.same hr hb hq he,hh⟩

#print axioms OrderedJacobi.value
#print axioms symmetry
#print axioms Heading.hessian
#print axioms Heading.endpoint
end Helmholtz.Paper.Stationary.Critical
end

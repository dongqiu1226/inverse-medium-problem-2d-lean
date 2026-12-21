import GeCriticalSpeed

/-!
Lemma 5.6, lines 1761–1766. Classification C.
Subtract before estimating. In particular the two terms
containing the curvature 1/b cancel exactly.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

variable {F : Optics} {b R s : ℝ} {n : Index} {V : Directions} {q : PairX}

theorem Heading.same (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hq : Distinct R q)
    (he : V q.1 s = V q.2 s) :
    F.cosine q.2 s = F.cosine q.1 s := by
  rw [(h.cosine hr hb hq.1 s).1,(h.cosine hr hb hq.2.1 s).1,he]

theorem Heading.projection (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) (hq : Distinct R q)
    (he : V q.1 s = V q.2 s) :
    iteratedDeriv 2 (scaled F q) s =
      ((angleRate V q.1 s-angleRate V q.2 s)*F.cosine q.1 s)/gapRadius q := by
  have ht : deriv (scaled F q) =
      fun t ↦ (deriv (F.travel q.1) - deriv (F.travel q.2)) t/gapRadius q := by
    ext t
    rw [Pi.sub_apply,(h.rate hr hb hq t).deriv,(h.time hr hb hq.1 t).deriv,
      (h.time hr hb hq.2.1 t).deriv]
    ring
  have hd := ((h.second hr hb hq.1 s).sub (h.second hr hb hq.2.1 s)).div_const
    (gapRadius q)
  rw [iteratedDeriv_succ,iteratedDeriv_one,ht,hd.deriv,h.same hr hb hq he]
  ring

open Helmholtz.Simple.FiniteMorse.RealArc

def Variation (V : Directions) (x : Plane) (b s T d : ℝ) (K : ℝ → ℝ) :=
  ∃ f f' : ℝ → ℝ, JacobiOn K f f' T ∧
    f 0 = inner ℝ (arcTangent b s) (quarter (V x s)) ∧
    f' 0 = angleRate V x s ∧ f d = 0

theorem Heading.jacobi_rate (h : Heading F b R n V)
    (hr : 1 < R) (hb : R < b) {x : Plane} (hx : x ∈ ball (0:Plane) R)
    {K c c' j j' : ℝ → ℝ} {T d : ℝ} (hg : BasisPair K c c' j j' T)
    (hv : Variation V x b s T d K) (hd : d ∈ Icc (0:ℝ) T) (hj : 0 < j d) :
    angleRate V x s = F.cosine x s*c d / j d := by
  obtain ⟨f,f',hf,h₀,h₁,h₂⟩ := hv
  have he := hg.fan hf hd
  rw [h₀,h₁,h₂,transverse,← (h.cosine hr hb hx s).1] at he
  exact (eq_div_iff hj.ne').mpr (by linarith)

#print axioms Heading.same
#print axioms Heading.projection
#print axioms Heading.jacobi_rate
end Helmholtz.Paper.Stationary.Critical
end

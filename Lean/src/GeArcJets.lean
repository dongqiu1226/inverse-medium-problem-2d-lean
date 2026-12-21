import GeArcSextic

/-!
Lemma 5.6, lines 1803 and 1832. Classification C.
The polynomial has value a, slope u and second derivative v at zero.
On both ends it vanishes to first order.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def jet (b a u v : ℝ) : Sextic :=
  ⟨a,u,v/2,-2*u/b^2,-3*a/b^4-v/b^2,u/b^4,2*a/b^6+v/(2*b^4)⟩

variable {b : ℝ}

theorem jet_center (b a u v : ℝ) :
    (jet b a u v).f 0 = a ∧ (jet b a u v).g 0 = u ∧ (jet b a u v).h 0 = v := by
  simp [jet,Sextic.f,Sextic.g,Sextic.h]
  <;> ring

theorem jet_end (hb : 0 < b) (a u v : ℝ) :
    (jet b a u v).f b = 0 ∧ (jet b a u v).g b = 0 ∧
    (jet b a u v).f (-b) = 0 ∧ (jet b a u v).g (-b) = 0 := by
  simp only [jet,Sextic.f,Sextic.g]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem jet_scale (b a u v c : ℝ) :
    (jet b (c*a) (c*u) (c*v)).g = fun x ↦ c*(jet b a u v).g x := by
  funext x
  simp only [jet,Sextic.g]
  ring

theorem Sextic.reg (p : Sextic) (b : ℝ) : Twice p.f p.g p.h (-b) b :=
  ⟨⟨fun x _ ↦ p.deriv_f x,
    fun x _ ↦ (p.deriv_g x).continuousAt.continuousWithinAt⟩,
    fun x _ ↦ p.deriv_g x,
    fun x _ ↦ (p.deriv_h x).continuousAt.continuousWithinAt⟩

def cap (hb : 0 < b) (a u v : ℝ) : Amp b where
  f := (jet b a u v).f
  g := (jet b a u v).g
  h := (jet b a u v).h
  reg := (jet b a u v).reg b
  lo := (jet_end hb a u v).2.2
  hi := ⟨(jet_end hb a u v).1,(jet_end hb a u v).2.1⟩

theorem cap_center (hb : 0 < b) (a u v : ℝ) :
    (cap hb a u v).f 0 = a ∧ (cap hb a u v).g 0 = u ∧ (cap hb a u v).h 0 = v :=
  jet_center b a u v

theorem Sextic.decompose (p : Sextic) (x : ℝ) :
    p.f x = p.f 0 + x*p.d x ∧ p.v x = p.v 0 + x*p.r x := by
  constructor <;> simp only [Sextic.f,Sextic.d,Sextic.v,Sextic.r] <;> ring

theorem Sextic.value (p : Sextic) : p.v 0 = p.h 0 / 2 := by
  simp only [Sextic.h,Sextic.v]
  ring

#print axioms jet_center
#print axioms jet_end
#print axioms jet_scale
#print axioms Sextic.reg
#print axioms cap_center
#print axioms Sextic.decompose
#print axioms Sextic.value
end Helmholtz.Simple.FiniteMorse.RealArc
end

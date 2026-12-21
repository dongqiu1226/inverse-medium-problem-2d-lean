import GeArcFlat

/-!
Lemma 5.6, lines 1787–1842. Classification C.
A real amplitude records two derivatives and vanishing endpoint jets.
Neither a norm estimate nor any integral conclusion is included.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

structure Amp (b : ℝ) where
  f : Scalar
  g : Scalar
  h : Scalar
  reg : Twice f g h (-b) b
  lo : f (-b) = 0 ∧ g (-b) = 0
  hi : f b = 0 ∧ g b = 0

variable {b θ d ρ M κ : ℝ}

def Amp.sub (p q : Amp b) : Amp b where
  f := fun x ↦ p.f x - q.f x
  g := fun x ↦ p.g x - q.g x
  h := fun x ↦ p.h x - q.h x
  reg := ⟨⟨fun x hx ↦ (p.reg.1.1 x hx).sub (q.reg.1.1 x hx),p.reg.1.2.sub q.reg.1.2⟩,
    fun x hx ↦ (p.reg.2.1 x hx).sub (q.reg.2.1 x hx),p.reg.2.2.sub q.reg.2.2⟩
  lo := by simp [p.lo.1,p.lo.2,q.lo.1,q.lo.2]
  hi := by simp [p.hi.1,p.hi.2,q.hi.1,q.hi.2]

def Amp.mul (p : Amp b) (c : ℝ) : Amp b where
  f := fun x ↦ c*p.f x
  g := fun x ↦ c*p.g x
  h := fun x ↦ c*p.h x
  reg := ⟨⟨fun x hx ↦ (p.reg.1.1 x hx).const_mul c,continuousOn_const.mul p.reg.1.2⟩,
    fun x hx ↦ (p.reg.2.1 x hx).const_mul c,continuousOn_const.mul p.reg.2.2⟩
  lo := by simp [p.lo.1,p.lo.2]
  hi := by simp [p.hi.1,p.hi.2]

def Amp.wave (p : Amp b) (κ : ℝ) := osc κ (-b) b p.f

theorem large_both (hd : 0 < d) (hb : 0 ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hr : 0 < ρ) (hρ : d = θ^2*ρ)
    (p : Amp b) (hz : p.f 0 = 0 ∧ p.g 0 = 0)
    (hc : ∀ x ∈ sym b, |p.h x| ≤ M ∧ ρ*|p.h x| ≤ M*|x|)
    (hk : |κ| * d^2 = 1) :
    |κ|^2*d*‖p.wave κ‖ ≤ 36*M*θ := by
  have hl := large_half hd hb hm ht ht₁ hr hρ (reflected p.reg)
    (by simpa [flip,negFlip] using hz) (by simpa [flip,negFlip] using p.lo)
    (fun x hx ↦ by simpa [flip,abs_of_nonneg hx.1] using hc (-x) (part_left hx)) hk
  have hu := large_half hd hb hm ht ht₁ hr hρ (p.reg.mono (part_right hb)) hz p.hi
    (fun x hx ↦ by simpa [abs_of_nonneg hx.1] using hc x (part_right hb hx)) hk
  rw [Amp.wave,oscillation_split hb p.reg.1.cont]
  exact (scale_norm_add (by positivity) hl hu).trans_eq (by ring)

theorem small_both (hd : 0 < d) (hb : 0 ≤ b)
    (hm : 0 ≤ M) (ht : 0 < θ) (ht₁ : θ ≤ 1) (hρ : ρ = θ^3*d)
    (p : Amp b) (hz : p.f 0 = 0 ∧ p.g 0 = 0)
    (hc : ∀ x ∈ sym b, |p.h x| ≤ M ∧ |p.g x| ≤ M*ρ)
    (hk : |κ| * d^2 = 1) :
    |κ|^2*d*‖p.wave κ‖ ≤ 22*M*θ := by
  have hl := small_half hd hb hm ht ht₁ hρ (reflected p.reg)
    (by simpa [flip,negFlip] using hz) (by simpa [flip,negFlip] using p.lo)
    (fun x hx ↦ by simpa [flip,negFlip] using hc (-x) (part_left hx)) hk
  have hu := small_half hd hb hm ht ht₁ hρ (p.reg.mono (part_right hb)) hz p.hi
    (fun x hx ↦ hc x (part_right hb hx)) hk
  rw [Amp.wave,oscillation_split hb p.reg.1.cont]
  exact (scale_norm_add (by positivity) hl hu).trans_eq (by ring)

#print axioms large_both
#print axioms small_both
end Helmholtz.Simple.FiniteMorse.RealArc
end

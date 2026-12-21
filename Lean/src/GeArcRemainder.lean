import GeArcPolynomialBound

/-!
Lemma 5.6, lines 1787–1791, 1803–1805 and 1832–1834. Classification C.
The large-scale radius may exceed one. Its upper bound R is fixed
before the family of phases is specified.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M C R d θ ρ κ : ℝ}

def Strong (p : Amp b) (M ρ : ℝ) :=
  InBox (p.f 0) (p.g 0) (p.h 0) M ∧
  ∀ x ∈ sym b, |p.h x| ≤ M ∧ ρ*|p.h x - p.h 0| ≤ M*|x|

def Weak (p : Amp b) (M ρ : ℝ) :=
  |p.f 0| ≤ M*ρ ∧ ∀ x ∈ sym b, |p.h x| ≤ M ∧ |p.g x| ≤ M*ρ

def price (R M C : ℝ) := M + (1+R)*C

theorem sub_wave (hb : 0 < b) (p q : Amp b) (κ : ℝ) :
    (p.sub q).wave κ = p.wave κ - q.wave κ := by
  have hh : -b ≤ b := by linarith
  unfold Amp.wave osc
  simp only [Amp.sub,Complex.ofReal_sub,mul_sub]
  exact intervalIntegral.integral_sub (arc_mem hh κ p.reg.1.cont) (arc_mem hh κ q.reg.1.cont)

theorem large_cost (hb : 0 < b) (hc : JetBound b M C)
    (hc₀ : 0 ≤ C) (hr : 0 < ρ) (hR : ρ ≤ R)
    {p : Amp b} (hp : Strong p M ρ) (x : ℝ) (hx : x ∈ sym b) :
    let q := p.sub (cap hb (p.f 0) (p.g 0) (p.h 0))
    |q.h x| ≤ price R M C ∧ ρ*|q.h x| ≤ price R M C * |x| := by
  let q := cap hb (p.f 0) (p.g 0) (p.h 0)
  have hh : |q.h x| ≤ C := (hc _ _ _ hp.1 x hx).2.1
  have he := hc.lipschitz hp.1 hb hx
  have hu : M+C ≤ price R M C := by
    unfold price
    nlinarith only [mul_nonneg (hr.le.trans hR) hc₀]
  constructor
  · exact (abs_sub _ _).trans ((add_le_add (hp.2 x hx).1 hh).trans hu)
  have ht : |p.h x - q.h x| ≤ |p.h x - p.h 0| + |q.h x - p.h 0| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub (p.h x - p.h 0) (q.h x - p.h 0)
  refine (mul_le_mul_of_nonneg_left ht hr.le).trans ?_
  rw [mul_add]
  refine (add_le_add (hp.2 x hx).2 (mul_le_mul hR he (abs_nonneg _) (hr.le.trans hR))).trans ?_
  unfold price
  nlinarith only [mul_nonneg hc₀ (abs_nonneg x)]

theorem Weak.box (hb : 0 < b) (hr : 0 < ρ) (hm : 0 ≤ M)
    {p : Amp b} (hp : Weak p M ρ) : InBox (p.f 0) (p.g 0) 0 (M*ρ) :=
  ⟨hp.1,(hp.2 0 ⟨neg_nonpos.mpr hb.le,hb.le⟩).2,by rw [abs_zero]; positivity⟩

theorem Weak.box_one (hb : 0 < b) (hr : 0 < ρ) (hr₁ : ρ ≤ 1) (hm : 0 ≤ M)
    {p : Amp b} (hp : Weak p M ρ) : InBox (p.f 0) (p.g 0) 0 M := by
  have hu := hp.box hb hr hm
  have hh := mul_le_of_le_one_right hm hr₁
  exact ⟨hu.1.trans hh,hu.2.1.trans hh,hu.2.2.trans hh⟩

theorem small_cost (hb : 0 < b) (hc : JetBound b M C)
    (hm : 0 ≤ M) (hr : 0 < ρ) (hr₁ : ρ ≤ 1)
    {p : Amp b} (hp : Weak p M ρ) (x : ℝ) (hx : x ∈ sym b) :
    let q := p.sub (cap hb (p.f 0) (p.g 0) 0)
    |q.h x| ≤ M+C ∧ |q.g x| ≤ (M+C)*ρ :=
  ⟨(abs_sub _ _).trans (add_le_add (hp.2 x hx).1
    (hc _ _ _ (hp.box_one hb hr hr₁ hm) x hx).2.1),
    (abs_sub _ _).trans ((add_le_add (hp.2 x hx).2
      (hc.small hb hr (hp.box hb hr hm) hx)).trans_eq (by ring))⟩

#print axioms sub_wave
#print axioms large_cost
#print axioms Weak.box
#print axioms Weak.box_one
#print axioms small_cost
end Helmholtz.Simple.FiniteMorse.RealArc
end

import HourBArc

/-! main.tex 1810–1846. Two different coordinates must be allowed.
The arclength chart gives the large-scale jet. At small scale one
uses the angle chart, where it is the limiting phase, not the
change of variables, which supplies the extra derivative. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open Helmholtz.Simple.PhaseLift (edgeMeasure)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1300000

structure ArcParam where
  t : ℝ → ℝ
  w : ℝ → ℝ
  centered : t 0 = 0
  regular : ∀ x, HasDerivAt t (w x) x
  speed : Continuous w
  positive : 0 < w 0

namespace ArcParam
def straight : ArcParam where
  t := id
  w := fun _ => 1
  centered := rfl
  regular := hasDerivAt_id
  speed := continuous_const
  positive := zero_lt_one

def ampl (U : ArcParam) (a : ℝ → ℝ) (t x : ℝ) := U.w x * a (U.t x + t)
def corr (U : ArcParam) (b : ℝ → ℂ) (t x : ℝ) := (U.w x : ℂ) * b (U.t x + t)
def phase (U : ArcParam) (φ : ℝ → ℝ) (ρ t x : ℝ) := arcPhase φ ρ t (U.t x)

theorem continuous (U : ArcParam) : Continuous U.t :=
  continuous_iff_continuousAt.mpr fun x => (U.regular x).continuousAt

theorem change (U : ArcParam) (f : ℝ → ℂ) (hf : Continuous f) (u v : ℝ) :
    (∫ t in U.t u..U.t v, f t) = ∫ x in u..v, (U.w x:ℂ)*f (U.t x) := by
  let F := fun y => ∫ t in U.t u..y, f t
  have hd (x : ℝ) : HasDerivAt (fun y => F (U.t y)) ((U.w x:ℂ)*f (U.t x)) x := by
    have hd' : HasDerivAt F (f (U.t x)) (U.t x) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have h := hd'.hasFDerivAt.comp_hasDerivAt x (U.regular x)
    simpa only [Function.comp_def,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply,Complex.real_smul] using! h
  have hi := ((Complex.continuous_ofReal.comp U.speed).mul
    (hf.comp U.continuous)).intervalIntegrable (μ := volume) u v
  have hh : (∫ x in u..v, (U.w x:ℂ)*f (U.t x)) = F (U.t v)-F (U.t u) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    exact fun x _ => hd x
  simpa [F] using hh.symm

theorem push (U : ArcParam) {φ a : ℝ → ℝ} {b : ℝ → ℂ} {ρ L k t : ℝ}
    (hφ : Continuous φ) (ha : Continuous a) (hb : Continuous b) (u v : ℝ) :
    incident L k (U.t u) (U.t v) (arcPhase φ ρ t) (arcReal a t) (arcComplex b t) =
      incident L k u v (U.phase φ ρ t) (fun y => (U.ampl a t y:ℂ)) (U.corr b t) := by
  have hc : Continuous (fun x => modulation L (arcPhase φ ρ t) x *
      (arcReal a t x + arcComplex b t x / (k:ℂ))) := by
    unfold modulation arcPhase arcReal arcComplex
    fun_prop
  unfold incident modulated
  rw [U.change _ hc]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [modulation,phase,ampl,corr,arcReal,arcComplex,Complex.ofReal_mul]
  ring

theorem leading_eq (U : ArcParam) {a : ℝ → ℝ} {t h j : ℝ} (hh : j = h * U.w 0 ^ 2) :
    U.ampl a t 0 ^ 2 / j = a t ^ 2 / h := by
  rw [ampl,U.centered,zero_add,hh,mul_pow,mul_comm (U.w 0 ^ 2)]
  exact mul_div_mul_right _ _ (pow_ne_zero _ U.positive.ne')

end ArcParam

structure Rechart (F : Optics) (q : PairX) (a : ℝ → ℝ) (b : ℝ → ℂ)
    (L R α β u M : ℝ) where
  e : Bool
  σ : ℝ
  param : ArcParam
  p : Morse R α β
  J : Trace
  A : Trace
  G : ZAmp
  outside : a (F.endpoint q (!e)) = 0
  hessian : p.h 0 = F.hess q e * param.w 0 ^ 2
  sign : |σ| = 1
  cut : withinPeriod a b (F.endpoint q e) (param.t (p.inv (-u))) (param.t (p.inv u)) L
  travel : Continuous (F.phase q)
  phase : ∀ x ∈ zone R,
    param.phase (F.phase q) (gapRadius q) (F.endpoint q e) x =
      param.phase (F.phase q) (gapRadius q) (F.endpoint q e) 0 + σ*(p.φ x-p.φ 0)
  hjet : Whole R J
  hval : (fun x => (J x).v) = p.h
  ajet : Whole R A
  aval : ∀ x, (A x).v = param.ampl a (F.endpoint q e) x
  left : Vanish A (p.inv (-u))
  right : Vanish A (p.inv u)
  hcap : TraceBound R M J
  acap : TraceBound R M A
  correction : Corrector R M (param.corr b (F.endpoint q e)) G

def AdaptiveChart (F : Optics) (q : PairX) (a : ℝ → ℝ) (b : ℝ → ℂ)
    (L R α β u M r : ℝ) : Prop :=
  (∃ X : Rechart F q a b L R α β u M,
    Weighted R M (gapRadius q) X.J ∧ Weighted R M (gapRadius q) X.A) ∧
  (gapRadius q < r → ∃ X : Rechart F q a b L R α β u M,
    Reference R α β u M (gapRadius q) X.J X.A)

theorem AdaptiveChart.choose {F : Optics} {q : PairX} {a : ℝ → ℝ} {b : ℝ → ℂ}
    {L R α β u M r : ℝ} (h : AdaptiveChart F q a b L R α β u M r) (s : ℝ) :
    ∃ X : Rechart F q a b L R α β u M,
      (1 ≤ s ∨ r ≤ gapRadius q → Weighted R M (gapRadius q) X.J ∧
        Weighted R M (gapRadius q) X.A) ∧
      (s < 1 → gapRadius q < r → Reference R α β u M (gapRadius q) X.J X.A) := by
  by_cases hp : 1 ≤ s ∨ r ≤ gapRadius q
  · obtain ⟨x,hx⟩ := h.1
    refine ⟨x,fun _ => hx,fun hs hr => ?_⟩
    rcases hp with hq | hq
    · exact (hs.not_ge hq).elim
    exact (hr.not_ge hq).elim
  obtain ⟨x,hx⟩ := h.2 (lt_of_not_ge (fun he => hp (.inr he)))
  exact ⟨x,fun hq => (hp hq).elim,fun _ _ => hx⟩

#print axioms ArcParam.push
#print axioms ArcParam.leading_eq
#print axioms AdaptiveChart.choose
end Helmholtz.Simple.Upper
end

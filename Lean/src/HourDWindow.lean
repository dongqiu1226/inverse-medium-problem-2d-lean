import HourDClipped

/-!
§4.7. Localize the upper kernel and the outgoing inverse on exactly
the same disk. The operator norm gap is tested only between these
fixed cutoffs. The resulting kernel agrees with upperTime on the
two supports used in the projected low correction.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Direct.Cut
open Helmholtz.Paper.SmoothRows (cutResolvent)

variable {m q η : Medium} {R X J P : Op} {U : ℝ → Op} {V : Kernel}
    {h k E S a b L T C : ℝ} {ω : ℝ → ℝ}

theorem sandwich_bound (hx : ‖X‖ ≤ 1) (A : Op) : ‖sandwichCut X A‖ ≤ ‖A‖ :=
  (comp_contraction hx _).trans ((comp_bound le_rfl hx).trans_eq (mul_one _))

theorem shrink_resolvent (hη : plateau η 2 S) (hx : spatial η X)
    (hR : cutResolvent R m k (3/2) 2) :
    cutResolvent (sandwichCut X R) m k (3/2) 2 := by
  intro d F f hd hs hf he hr
  have heq : X f = f := by
    apply Lp.ext
    filter_upwards [hx f,hf] with x hx' hy
    by_cases h : F x = 0
    · simp [hx',hy,h]
    have ha : ‖x‖ ≤ 3/2 := by
      simpa [Metric.mem_closedBall] using hs (show x ∈ tsupport F from subset_closure h)
    simp [hx',hη.2.2.2.1 x (by linarith)]
  filter_upwards [hR d F f hd hs hf he hr,hx (R f)] with x hx' hy hz
  simp [sandwichCut,heq,hy,hη.2.2.2.1 x hz,hx' hz]

theorem commutes_spatial {A B : Op} {α β : Medium} (ha : spatial α A) (hb : spatial β B)
    (f : Signal) : A (B f) = B (A f) := by
  apply Lp.ext
  filter_upwards [ha (B f),hb (A f),ha f,hb f] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

theorem clipped_gap (hx : spatial η X) (p : Weights m)
    (hb : 0 ≤ C)
    (he : ∀ f, ‖X (outgoing k R (X f) - energyJ p E J (X f))‖ ≤ C*‖f‖) :
    ‖outgoing k (sandwichCut X R)-energyJ p E (sandwichCut X J)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro f
  have ht : (outgoing k (sandwichCut X R)-energyJ p E (sandwichCut X J)) f =
      X (outgoing k R (X f)-energyJ p E J (X f)) := by
    simp only [outgoing,energyJ,sandwichCut,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,map_sub,map_smul]
    rw [commutes_spatial p.inverse hx f,commutes_spatial p.inverse hx (J (X (p.B f)))]
  rw [ht]
  exact he f

def windowField (η : Medium) (h : ℝ) (ω : ℝ → ℝ) (V : Kernel) : Kernel :=
  fun E => clipField η (upperTime h ω V E)

theorem window_joint (hη : plateau η 2 S) (hw : Continuous ω)
    (hs : ∀ t, T ≤ |t| → ω t = 0) (hc : joint V) :
    joint (windowField η h ω V) :=
  (Complex.continuous_ofReal.comp (hη.1.continuous.comp continuous_snd.fst)).mul
    ((upper_joint hw hs hc h).mul
      (Complex.continuous_ofReal.comp (hη.1.continuous.comp continuous_snd.snd)))

theorem window_low (hη : plateau η 2 S) (hm : Continuous m) (hp : ∀ x, 0 < m x)
    (hq : Continuous q) {K : Kernel} (hk : joint K)
    (hs : ∀ E x y, S < ‖x‖ ∨ S < ‖y‖ → K E x y = 0) (E : ℝ) :
    Continuous (Function.uncurry (lowKernel E m q (K E))) ∧
      ∃ B : ℝ, ∀ x y, ‖lowKernel E m q (K E) x y‖ ≤ B := by
  have hi : Continuous (fun x => (Real.sqrt (m x))⁻¹) :=
    hm.sqrt.inv₀ (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  have hc : Continuous (Function.uncurry (lowKernel E m q (K E))) := by
    have he : Continuous (Function.uncurry (K E)) :=
      hk.comp (continuous_const.prodMk continuous_id)
    exact (continuous_const.mul
      ((Complex.continuous_ofReal.comp (hi.comp continuous_fst)).mul
        (he.mul (Complex.continuous_ofReal.comp (hi.comp continuous_snd))))).mul
          (Complex.continuous_ofReal.comp (hq.comp continuous_snd))
  have hb := isCompact_closedBall (0:Plane) S
  obtain ⟨B,hB⟩ := (hb.prod hb).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc,|B|,?_⟩
  intro x y
  by_cases h : S < ‖x‖ ∨ S < ‖y‖
  · simp [lowKernel,hs E x y h]
  push Not at h
  exact (hB (x,y) (by simpa [Metric.mem_closedBall] using h)).trans (le_abs_self _)

theorem localized_window {A : ℝ → Resolvent}
    (hη : plateau η 2 S) (hx : spatial η X) (hX : ‖X‖ ≤ 1)
    (hm : Continuous m) (hp : ∀ x, 0 < m x) (hq : Continuous q)
    (hv : KernelOf V (fun t => (U t).comp P)) (hc : joint V)
    (hb : ∀ t x y, ‖V t x y‖ ≤ L)
    (hw : Continuous ω) (hs : ∀ t, T ≤ |t| → ω t = 0) (ht : 0 ≤ T)
    (hu : ∀ t, ‖U t‖ ≤ 1) (hi : ∀ f, Continuous (fun t => U t (P f)))
    (hC : 0 ≤ C) (p : Weights m)
    (hcut : ∀ E ∈ Icc (a^2) (b^2),
      cutResolvent (A (Real.sqrt E/h)) m (Real.sqrt E/h) (3/2) 2)
    (he : ∀ E ∈ Icc (a^2) (b^2), ∀ f : Signal,
      let k := Real.sqrt E/h
      ‖X (outgoing k (A k) (X f) -
        (E:ℂ) • p.B (halfResolvent U h E T ω (P (p.B (X f)))))‖ ≤ C*‖f‖) :
    GreenWindow A m q (windowField η h ω V) a b h C ∧ joint (windowField η h ω V) ∧
    ∀ E x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → windowField η h ω V E x y = upperTime h ω V E x y := by
  have hW := window_joint (h := h) hη hw hs hc
  refine ⟨?_,hW,fun E x y h₁ h₂ => by
    simp [windowField,clipField,hη.2.2.2.1 x h₁,hη.2.2.2.1 y h₂]⟩
  intro E hE
  obtain ⟨J,hJ⟩ := half_operator hu hw hi h E T
  have hdrive (f) : Continuous (cutDrive U h E ω (P f)) := by
    rw [show cutDrive U h E ω (P f) = _ from funext (cut_identity U h E ω (P f))]
    exact (show Continuous (fun t => Complex.I/(h:ℂ)*oscillation h ω E t) by
      clear * - h E ω hw
      unfold oscillation
      fun_prop).smul (hi f)
  let k := Real.sqrt E/h
  refine ⟨p,sandwichCut X J,⟨sandwichCut X (A k),sandwich_bound hX _,
    shrink_resolvent hη hx (hcut E hE),clipped_gap hx p hC ?_⟩,
    masked_half hη hx hv hc hb hw hs ht hdrive hJ,window_low hη hm hp hq hW ?_ E⟩
  · intro f
    simp only [energyJ,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,hJ]
    exact he E hE f
  · intro e x y hy
    rcases hy with hy|hy <;> simp [windowField,clipField,hη.2.2.2.2 _ hy.le]

#print axioms shrink_resolvent
#print axioms clipped_gap
#print axioms localized_window
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

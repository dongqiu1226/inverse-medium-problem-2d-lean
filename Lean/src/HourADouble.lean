import HourAComm

/-!
The improved commutator. Split the column into frequencies below
2b and a remainder. On the first part only the tail of n−1 can
contribute above 4b. On the second part use the Lipschitz estimate
and the first-pass bound.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled)
open Helmholtz.Concentration.Virial (Coefficient)
open scoped SchwartzMap

variable {f g : Function2} {n : Plane → ℝ} {A b B C D h Q : ℝ}
    {K J : 𝓢(Plane,ℂ)}

def lift (n : Plane → ℝ) (x : Plane) := (n x : ℂ)

structure MediumBound (n : Plane → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  cont : Continuous n
  band : ∀ x, |n x| ≤ C
  lip : ∀ x y, |n x-n y| ≤ C * ‖x-y‖
  flat : ∀ x, 1 < ‖x‖ → n x = 1

theorem MediumBound.continuous (hn : MediumBound n C) : Continuous (lift n) :=
  Complex.continuous_ofReal.comp hn.cont

theorem MediumBound.bdd (hn : MediumBound n C) (x : Plane) : ‖lift n x‖ ≤ C := by
  rw [lift,Complex.norm_real,Real.norm_eq_abs]
  exact hn.band _

theorem MediumBound.commute (hn : MediumBound n C) (K : 𝓢(Plane,ℂ)) (hh : 0 < h)
    (hr : Regular f) (hf : Size f A) :
    Size (high K h (lift n*f)-lift n*high K h f) (commPrice K C*h*A) := by
  refine commutator K hh hn.pos.le hn.continuous hn.bdd ?_ hr hf
  intro x y
  rw [lift,lift,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hn.lip _ _

theorem MediumBound.mult (hn : MediumBound n C) (hc : Continuous f) (hf : Size f A) :
    Size (lift n*f) (C*A) := by
  refine hf.scale (hn.continuous.mul hc) hn.pos.le ?_
  intro x
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hn.bdd _) (norm_nonneg _)

theorem high_sub (hf : Regular f) (hg : Regular g) (K : 𝓢(Plane,ℂ)) (h : ℝ) :
    high K h (f-g) = high K h f - high K h g := by
  have he : average K h (f-g) = average K h f - average K h g := by
    funext x
    rw [Pi.sub_apply,average,average,average]
    simp only [Pi.sub_apply,smul_sub]
    exact integral_sub (average_point K h hf.1 hf.2.2.choose_spec x)
      (average_point K h hg.1 hg.2.2.choose_spec x)
  unfold high
  rw [he]
  abel

theorem high_low (hf : Regular f) (hj : FrequencyCut J b) (hk : FrequencyCut K B)
    (hb : 2*b ≤ B) (h : ℝ) : Size (high K h (average J h f)) 0 := by
  have hr := hf.low J h
  apply Size.back _ (hr.high_mem K h)
  have he : 𝓕 (high K h (average J h f)) = (0:Function2) := by
    funext ξ
    rw [high_fft hr]
    by_cases hx : ‖scaled h ξ‖ ≤ B
    · rw [symbol_zero hk hx,zero_mul]; rfl
    · rw [(band_column hf hj h).2.2 ξ (hb.trans_lt (lt_of_not_ge hx)),mul_zero]; rfl
  rw [he]
  exact ⟨0,Lp.coeFn_zero _ _ _,by simp⟩

def errorPrice (J : 𝓢(Plane,ℂ)) (D : ℝ) := (2*moment J 2+size J)*D

theorem error_nn (J : 𝓢(Plane,ℂ)) (hd : 0 ≤ D) : 0 ≤ errorPrice J D :=
  mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (moment_nn J 2)) (size_nn J)) hd

theorem error_low (hn : MediumBound n C) (hp : Coefficient n D ∨ Sobolev52 n D)
    (hd : 0 ≤ D) (hh : 0 < h) (hj : FrequencyCut J b) (hb : 1 ≤ b)
    (he : ∀ z, J (-z) = J z) (hm : (∫ z, J z) = 1)
    (hr : Regular f) (hf : Size f A) (hu : ∀ x, ‖f x‖ ≤ A) :
    Size (high J h (profile n)*average J h f) (errorPrice J D*h^2*A) := by
  have hreg := profile_regular hn.cont hn.flat
  have hc := (hreg.high_mem J h).1.mul (hr.low J h).1
  have ha := hf.nonneg
  rcases hp with hp|hp
  · have hl : Size (average J h f) (A+A) := by
      have h := hf.sub (hf.high_bound hr hj h)
      simpa only [high,sub_sub_cancel] using h
    have h₀ := moment_nn J 2
    have h₁ : Size (high J h (profile n)*average J h f) (moment J 2*D*h^2*(A+A)) := by
      refine hl.scale hc (by positivity) ?_
      intro x
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right (point_defect hp hreg he hm h x) (norm_nonneg _)
    refine h₁.enlarge ?_
    unfold errorPrice
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (size_nn J) hd) (sq_nonneg h)) ha]
  · have hl := sobolev_defect hp hreg hj hb hh
    have hs := size_nn J
    have H : Size (high J h (profile n)*average J h f) (size J*A*(D*h^2)) := by
      refine hl.scale hc (by positivity) ?_
      intro x
      rw [Pi.mul_apply,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (average_bound J h hu x) (norm_nonneg _)
    refine H.enlarge ?_
    unfold errorPrice
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (moment_nn J 2) hd) (sq_nonneg h)) ha]

theorem double_commute (hn : MediumBound n C) (hp : Coefficient n D ∨ Sobolev52 n D)
    (hd : 0 ≤ D) (hh : 0 < h) (hj : FrequencyCut J b) (hk : FrequencyCut K B)
    (hb : 1 ≤ b) (hB : 4*b ≤ B) (he : ∀ z, J (-z) = J z) (hm : (∫ z, J z) = 1)
    (hr : Regular f) (hf : Size f A) (hu : ∀ x, ‖f x‖ ≤ A)
    (hQ : Size (high J h f) Q) :
    Size (high K h (lift n*f)-lift n*high K h f)
      (commPrice K C*h*Q + errorPrice J D*h^2*A) := by
  have H := hn.commute K hh (hr.high_mem J h) hQ
  have hE := error_low hn hp hd hh hj hb he hm hr hf hu
  have H₀ := band_error hr (profile_regular hn.cont hn.flat) hk hj hh hB hn.cont hn.band hE
  have H₁ := hn.mult ((hr.low J h).high_mem K h).1
    (high_low hr hj hk (by linarith) h)
  have hs := H.add (H₀.sub H₁)
  rw [mul_zero,add_zero] at hs
  have hf' : high J h f = f - average J h f := rfl
  rw [hf',mul_sub,high_sub (hr.product hn.continuous hn.bdd)
    ((hr.low J h).product hn.continuous hn.bdd),high_sub hr (hr.low J h),mul_sub] at hs
  convert hs using 1
  unfold lift
  abel

end Helmholtz.Nontrapping.ShellGain.Elliptic
end

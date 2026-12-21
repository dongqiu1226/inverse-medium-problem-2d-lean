import HourETravel

/-! Signed travel-time defect, uniformly for both j=0 and j=1. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.Lines.Endpoint
open Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Concentration.BTwo (flux traceFlux velocity curve_minorant chord_majorant)
open Helmholtz.P1ChordArea (Pair)
open scoped Real ContDiff
set_option maxHeartbeats 2400000

variable {B G u : ℝ} {f : Plane → ℝ} {p q : Plane}

theorem travelE_sandwich (hB : 1/2 < B) (hf : ContDiff ℝ 1 f)
    (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (hs : tsupport f ⊆ disk (1/2))
    (hu : ∀ z, |u*f z| ≤ 1/2) (hp : p ∈ disk B) (hq : q ∈ disk B) :
    let d := distance B p q (fun x => 1+u*f x)
    linE p q f u / (1+2*G^2*(B*u)^2) ≤ d ∧ d ≤ linE p q f u := by
  let n := fun x => 1+u*f x
  let F := 1+2*G^2*(B*u)^2
  have hF : 0 < F := by unfold F; positivity
  have hn : ContinuousOn n (disk B) :=
    (continuous_const.add (continuous_const.mul hf.continuous)).continuousOn
  have hn' (x : Plane) : 1/2 ≤ n x := by unfold n; linarith [(abs_le.mp (hu x)).1]
  have hb : 0 < B := by linarith
  have herr (x : Plane) : |n x-(1+(B*u)*(f x/B))| ≤ 0*(B*u)^2 := by
    have he : n x = 1+(B*u)*(f x/B) := by unfold n; field_simp
    rw [he,sub_self,abs_zero,zero_mul]
  obtain ⟨e,he,hv⟩ := unitE_direction (q-p)
  let P := halfRay f (B • e)
  have hP : ContDiff ℝ 1 P := potentialE_cont hf hg _
  have ht (x : Plane) (hx : x ∈ disk B) : 2*fderiv ℝ P x e = f x/B :=
    potentialE_transport hB hf hg hs he hx
  have hline := admissibleE_seg hp hq
  have hc := fluxE_chord hB hf hg hs he hv hp hq u
  have hsame {γ : Arc} (hγ : Admissible B p q γ) :
      (∫ t in (0:ℝ)..1, traceFlux P e (B*u) γ t) = linE p q f u :=
    (fluxE_integral hγ hP e (B*u)).2.trans
      ((fluxE_integral hline hP e (B*u)).2.symm.trans hc)
  constructor
  · unfold distance
    refine le_csInf ⟨_,segE p q,hline,rfl⟩ ?_
    rintro _ ⟨γ,hγ,rfl⟩
    rw [div_le_iff₀ hF,mul_comm _ F,← hsame hγ,length,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (fluxE_integral hγ hP e (B*u)).1
      ((length_integrable hγ hn).const_mul F) ?_
    intro t h
    have hi := curve_minorant (C:=0) (G:=2*G^2) le_rfl (by positivity)
      he (hn' (γ t)) (herr _) (ht _ (hγ.2.2.2 h)) (halfRay_gradient hf hg (B • e) (γ t))
      (Helmholtz.Concentration.BTwo.velocity γ t)
    rw [zero_add] at hi
    exact hi
  · refine (competitor hline n).trans ?_
    rw [← hsame hline]
    refine intervalIntegral.integral_mono_on zero_le_one (length_integrable hline hn)
      (fluxE_integral hline hP e (B*u)).1 ?_
    intro t h
    change Real.sqrt (n (segE p q t))*‖Helmholtz.Concentration.BTwo.velocity (segE p q) t‖ ≤
      flux P e (B*u) (segE p q t) (Helmholtz.Concentration.BTwo.velocity (segE p q) t)
    rw [show Helmholtz.Concentration.BTwo.velocity (segE p q) t = q-p from
      (segE_diff p q t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t h)]
    simpa only [zero_div,zero_mul,add_zero] using
      chord_majorant (norm_nonneg _) he hv (hn' _) (herr _) (ht _ (hline.2.2.2 h))

theorem travelE_error (hB : 1/2 < B) (hf : ContDiff ℝ 1 f)
    (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (hs : tsupport f ⊆ disk (1/2))
    (hu : ∀ z, |u*f z| ≤ 1/2) (hp : p ∈ disk B) (hq : q ∈ disk B) :
    |distance B p q (fun x => 1+u*f x) - linE p q f u| ≤ 6*B^3*G^2*u^2 := by
  obtain ⟨h₁,h₂⟩ := travelE_sandwich hB hf hg hs hu hp hq
  have hD : ‖q-p‖ ≤ 2*B := by
    rw [disk,mem_closedBall,dist_zero_right] at hp hq
    exact (norm_sub_le q p).trans (by linarith)
  have hI : |u*(∫ t in (0:ℝ)..1, f (segE p q t))| ≤ 1/2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact unitE_bound (fun t => hu _)
  have hL : linE p q f u ≤ 3*B := by
    unfold linE
    linarith [norm_nonneg (q-p),mul_le_mul_of_nonneg_left (abs_le.mp hI).2 (norm_nonneg (q-p))]
  have hd := h₂.trans hL
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
  linarith only [h₁,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2*G^2*(B*u)^2)]

def shiftCostE (B A : ℝ) := 12*B^3*A^2

theorem pairE_shift {N m a A : ℝ} {v w : Helmholtz.Data.Medium}
    (hB : 1/2 < B) (hn : 1 ≤ N) (hm : 0 ≤ m) (ha : 0 < a) (ha' : a ≤ 1)
    (hf : ContDiff ℝ 1 f) (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ A*N)
    (hs : tsupport f ⊆ disk (1/2)) (hsmall : ∀ x, a*|f x| ≤ 1/2)
    (hv : v.n = signed f N a m) (hw : w.n = signed f N (-a) m) (x : Pair) :
    |(arcDistance B v x - arcDistance B w x) - chordTerm B N m a f x| ≤
      shiftCostE B A * N^(2-2*m) := by
  let p := circlePoint B x.1
  let q := circlePoint B x.2
  let u := a*N^(-m)
  have hp : 0 < N := by linarith
  have hb : 0 < B := by linarith
  have hm' : N^(-m) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (neg_nonpos.mpr hm)
  have hfc (z : Plane) : |u*f z| ≤ 1/2 := by
    unfold u
    rw [abs_mul,abs_of_pos (by positivity : 0 < a*N^(-m))]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le hm') (abs_nonneg _)).trans
      (hsmall z)
  have hp' : p ∈ disk B := by rw [disk,mem_closedBall,dist_zero_right]; exact (circlePoint_norm hb _).le
  have hq' : q ∈ disk B := by rw [disk,mem_closedBall,dist_zero_right]; exact (circlePoint_norm hb _).le
  have h₁ := travelE_error hB hf hg hs hfc hp' hq'
  have h₂ := travelE_error (u:=-u) hB hf hg hs
    (fun z => by rw [neg_mul,abs_neg]; exact hfc z) hp' hq'
  have he : arcDistance B v x - arcDistance B w x - chordTerm B N m a f x =
      (distance B p q (fun z => 1+u*f z) - linE p q f u) -
      (distance B p q (fun z => 1+(-u)*f z) - linE p q f (-u)) := by
    have hv' : v.n = fun z => 1+u*f z := hv
    have hw' : w.n = fun z => 1+(-u)*f z := by rw [hw]; funext z; simp [signed,u,neg_mul]
    rw [arcDistance,arcDistance,hv',hw']
    simp only [chordTerm,linE,segE,p,q,u]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have he' : N^(2-2*m) = N^2*(N^(-m))^2 := by
    rw [show 2-2*m = (2:ℝ)+(-m+-m) by ring,Real.rpow_add hp,
      Real.rpow_two,Real.rpow_add hp,← pow_two]
  rw [he',neg_sq]
  unfold shiftCostE u
  have hs' := pow_le_pow_left₀ ha.le ha' 2
  rw [one_pow] at hs'
  linarith only [mul_le_mul_of_nonneg_left hs'
    (by positivity : 0 ≤ 12*B^3*A^2*(N^2*(N^(-m))^2))]

end Helmholtz.P1S5Flow.Perturb
end

import OpticalPaths
/-!
Class C. Lemma 5.9, source/main.tex 3226–3231.
Local disk path concatenation, adapted from GeRigidClock, GeRigidStop, GeRigidPrimitive, GeRigidJoin, GeRigidTriangle.
The proof only uses the definition of the optical distance, hence
there is no need for a transport or wave construction.
-/
noncomputable section
namespace Helmholtz.P1S5Join
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation
open scoped Topology ContDiff Real

def ramp (u : ℝ) := u*max u 0

theorem ramp_derivative (u : ℝ) : HasDerivAt ramp (2*max u 0) u := by
  rcases lt_trichotomy u 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with v hv
    simp [ramp,max_eq_right (mem_Iio.mp hv).le]
  · subst u
    simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hh : Tendsto (fun v : ℝ ↦ max v 0) (𝓝[≠] 0) (𝓝 0) := by
      have hu : Continuous (fun v : ℝ ↦ max v 0) := by fun_prop
      simpa using (hu.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hn : v ≠ 0 := hv
    simp [slope_def_field,ramp,hn]
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun v : ℝ ↦ v*v) (2*u) u := by
      simpa [two_mul,Pi.mul_def] using (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with v hv
    simp [ramp,max_eq_left (mem_Ioi.mp hv).le]

theorem ramp_regular : ContDiff ℝ 1 ramp := by
  have hd : Differentiable ℝ ramp := fun u ↦ (ramp_derivative u).differentiableAt
  have hc : Continuous (deriv ramp) := by
    have he : deriv ramp = fun u ↦ 2*max u 0 := funext (fun u ↦ (ramp_derivative u).deriv)
    rw [he]
    fun_prop
  exact contDiff_one_iff_deriv.mpr ⟨hd,hc⟩

def Clock (q : ℝ → ℝ) :=
  ContDiff ℝ 1 q ∧ MapsTo q seg seg ∧ q 0 = 0 ∧ q 1 = 1 ∧
    ∀ t ∈ seg, 0 ≤ deriv q t

def depart (t : ℝ) := ramp (2*t-1)
def arrive (t : ℝ) := 1-ramp (1-2*t)

theorem depart_diff (t : ℝ) :
    HasDerivAt depart ((2*max (2*t-1) 0)*2) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ 2*u-1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  exact (ramp_derivative (2*t-1)).comp t hd

theorem arrive_diff (t : ℝ) :
    HasDerivAt arrive (-((2*max (1-2*t) 0)*(-2))) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1-2*u) (-2) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).const_sub 1
  exact ((ramp_derivative (1-2*t)).comp t hd).const_sub 1

#print axioms ramp_derivative
#print axioms ramp_regular
#print axioms depart_diff
#print axioms arrive_diff
end Helmholtz.P1S5Join
end

noncomputable section
namespace Helmholtz.P1S5Join
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation
open scoped Topology ContDiff Real

variable {t : ℝ}

theorem ramp_mem (ht : t ≤ 1) : ramp t ∈ seg := by
  unfold ramp
  rcases le_total t 0 with h|h
  · simp [max_eq_right h,seg]
  rw [max_eq_left h]
  exact ⟨mul_nonneg h h,(mul_le_of_le_one_left h ht).trans ht⟩

theorem depart_clock : Clock depart := by
  refine ⟨ramp_regular.comp (show ContDiff ℝ 1 (fun t : ℝ ↦ 2*t-1) by fun_prop),?_,?_,?_,?_⟩
  · intro u hu
    exact ramp_mem (by linarith [hu.2] : 2*u-1 ≤ 1)
  · norm_num [depart,ramp]
  · norm_num [depart,ramp]
  intro u _
  rw [(depart_diff u).deriv]
  positivity

theorem arrive_clock : Clock arrive := by
  have hr : ContDiff ℝ 1 (fun t : ℝ ↦ ramp (1-2*t)) :=
    ramp_regular.comp (show ContDiff ℝ 1 (fun t : ℝ ↦ 1-2*t) by fun_prop)
  refine ⟨contDiff_const.sub hr,?_,?_,?_,?_⟩
  · intro u hu
    have hv := ramp_mem (by linarith [hu.1] : 1-2*u ≤ 1)
    exact ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  · norm_num [arrive,ramp]
  · norm_num [arrive,ramp]
  intro u _
  rw [(arrive_diff u).deriv]
  nlinarith [le_max_right (1-2*u) (0:ℝ)]

theorem stop_split (t : ℝ) :
    depart t = 0 ∧ deriv depart t = 0 ∨ arrive t = 1 ∧ deriv arrive t = 0 := by
  rw [(depart_diff t).deriv,(arrive_diff t).deriv]
  rcases le_total (2*t) 1 with h|h
  · left
    simp [depart,ramp,max_eq_right (sub_nonpos.mpr h)]
  · right
    simp [arrive,ramp,max_eq_right (sub_nonpos.mpr h)]

#print axioms ramp_mem
#print axioms depart_clock
#print axioms arrive_clock
#print axioms stop_split
end Helmholtz.P1S5Join
end

noncomputable section
namespace Helmholtz.P1S5Join
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation
open scoped Topology ContDiff Real

variable {d e : ℝ} {f q : ℝ → ℝ}

def clampTo (d e t : ℝ) := min e (max d t)
def extended (d e : ℝ) (f : ℝ → ℝ) := fun t ↦ f (clampTo d e t)
def integralTo (d e : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in d..x, extended d e f t

theorem extension_cont (h : ContinuousOn f (Icc d e)) (he : d ≤ e) :
    Continuous (extended d e f) := by
  have hc : Continuous (clampTo d e) := by unfold clampTo; fun_prop
  exact h.comp_continuous hc (fun _ ↦ ⟨le_min he (le_max_left _ _),min_le_left _ _⟩)

theorem extended_eq (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc d e) :
    extended d e f x = f x := by
  simp [extended,clampTo,max_eq_right hx.1,min_eq_right hx.2]

theorem integral_end (f : ℝ → ℝ) (he : d ≤ e) :
    integralTo d e f e = ∫ t in d..e, f t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le he]
  exact fun _ ht ↦ extended_eq f ht

theorem integral_start (f : ℝ → ℝ) (d e : ℝ) :
    integralTo d e f d = 0 := by simp [integralTo]

theorem integral_diff (h : ContinuousOn f (Icc d e)) (he : d ≤ e) (x : ℝ) :
    HasDerivAt (integralTo d e f) (extended d e f x) x := by
  have hg := extension_cont h he
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem integral_cont (h : ContinuousOn f (Icc d e)) (he : d ≤ e) :
    Continuous (integralTo d e f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (integral_diff h he x).continuousAt

theorem clock_integral (h : ContinuousOn f seg) (hq : Clock q) :
    (∫ t in (0:ℝ)..1, f (q t)*deriv q t) = ∫ t in (0:ℝ)..1, f t := by
  have hh := contDiff_one_iff_deriv.mp hq.1
  have hc := (integral_cont h zero_le_one).comp hq.1.continuous
  have hi : IntervalIntegrable (fun t ↦ f (q t)*deriv q t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (h.comp hq.1.continuous.continuousOn hq.2.1).mul hh.2.continuousOn
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt ((integralTo 0 1 f) ∘ q) (f (q t)*deriv q t) t := by
    have hv := integral_diff h zero_le_one (q t)
    rw [extended_eq f (hq.2.1 (Ioo_subset_Icc_self ht))] at hv
    exact hv.comp t (hh.1 t).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd hi]
  simp only [Function.comp_apply,hq.2.2.1,hq.2.2.2.1,integral_start,sub_zero]
  exact integral_end f zero_le_one

#print axioms extension_cont
#print axioms extended_eq
#print axioms integral_end
#print axioms integral_start
#print axioms integral_diff
#print axioms integral_cont
#print axioms clock_integral
end Helmholtz.P1S5Join
end

noncomputable section
namespace Helmholtz.P1S5Join
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation
open scoped Topology ContDiff Real

variable {b t : ℝ} {x y z : Plane} {γ η : Arc} {q : ℝ → ℝ}

def density (n : Plane → ℝ) (γ : Arc) (t : ℝ) := Real.sqrt (n (γ t))*spd γ t

def joined (γ η : Arc) : Arc := fun t ↦ γ (arrive t) + (η (depart t)-η 0)

theorem timed_path (h : Admissible b x y γ) (hq : Clock q) :
    Admissible b x y (γ ∘ q) := by
  refine ⟨h.1.comp hq.1.contDiffOn hq.2.1,?_,?_,h.2.2.2.comp hq.2.1⟩
  · simpa [hq.2.2.1] using h.2.1
  · simpa [hq.2.2.2.1] using h.2.2.1

theorem timed_derivative (h : Admissible b x y γ) (hq : Clock q)
    (ht : t ∈ seg) :
    HasDerivWithinAt (γ ∘ q) (deriv q t • derivWithin γ seg (q t)) seg t := by
  have hh := (h.1.differentiableOn (by norm_num) (q t) (hq.2.1 ht)).hasDerivWithinAt
  exact hh.scomp t (hq.1.differentiable (by norm_num) t).hasDerivAt.hasDerivWithinAt hq.2.1

theorem timed_density (h : Admissible b x y γ) (hq : Clock q) (n : Plane → ℝ)
    (ht : t ∈ seg) : density n (γ ∘ q) t = density n γ (q t)*deriv q t := by
  simp only [density,spd,(timed_derivative h hq ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht),norm_smul,Real.norm_of_nonneg (hq.2.2.2.2 _ ht),
    Function.comp_apply]
  ring

theorem timed_length (h : Admissible b x y γ) (hq : Clock q)
    {n : Plane → ℝ} (hn : ContinuousOn n (disk b)) :
    length n (γ ∘ q) = length n γ := by
  have hc : ContinuousOn (density n γ) seg :=
    (hn.comp h.1.continuousOn h.2.2.2).sqrt.mul
      (h.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  refine Eq.trans ?_ (clock_integral hc hq)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht ↦ timed_density h hq n ht

theorem join_path (h : Admissible b x y γ) (g : Admissible b y z η) :
    Admissible b x z (joined γ η) := by
  have h₁ := timed_path h arrive_clock
  have h₂ := timed_path g depart_clock
  refine ⟨h₁.1.add (h₂.1.sub contDiffOn_const),?_,?_,?_⟩
  · simp [joined,arrive_clock.2.2.1,depart_clock.2.2.1,h.2.1]
  · rw [joined,arrive_clock.2.2.2.1,depart_clock.2.2.2.1,h.2.2.1,g.2.1,g.2.2.1]
    abel
  intro t ht
  rcases stop_split t with ⟨ha,_⟩|⟨ha,_⟩
  · simpa [joined,ha] using (h.2.2.2 (arrive_clock.2.1 ht))
  · rw [joined,ha,h.2.2.1,g.2.1,show y+(η (depart t)-y) = η (depart t) by abel]
    exact g.2.2.2 (depart_clock.2.1 ht)

#print axioms timed_path
#print axioms timed_derivative
#print axioms timed_density
#print axioms timed_length
#print axioms join_path
end Helmholtz.P1S5Join
end

noncomputable section
namespace Helmholtz.P1S5Join
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation
open scoped Topology ContDiff Real

variable {b t : ℝ} {x y z : Plane} {γ η : Arc} {n : Plane → ℝ}

theorem join_speed (h : Admissible b x y γ) (g : Admissible b y z η)
    (ht : t ∈ seg) :
    derivWithin (joined γ η) seg t =
      derivWithin (γ ∘ arrive) seg t + derivWithin (η ∘ depart) seg t := by
  have ha := timed_derivative h arrive_clock ht
  have hd := timed_derivative g depart_clock ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  rw [ha.derivWithin hu,hd.derivWithin hu]
  exact (ha.add (hd.sub_const (η 0))).derivWithin hu

theorem join_density (h : Admissible b x y γ) (g : Admissible b y z η)
    (n : Plane → ℝ) (ht : t ∈ seg) :
    density n (joined γ η) t = density n (γ ∘ arrive) t + density n (η ∘ depart) t := by
  have hd := (timed_derivative g depart_clock ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)
  have ha := (timed_derivative h arrive_clock ht).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [density,density,density,spd,spd,spd,join_speed h g ht]
  rcases stop_split t with ⟨he,hz⟩|⟨he,hz⟩
  · rw [hd,hz]
    simp [joined,he]
  · rw [ha,hz]
    have hv : joined γ η t = (η ∘ depart) t := by
      rw [joined,he,h.2.2.1,g.2.1,Function.comp_apply]
      abel
    simp [hv]

theorem join_length (h : Admissible b x y γ) (g : Admissible b y z η)
    (hn : ContinuousOn n (disk b)) :
    length n (joined γ η) = length n γ + length n η := by
  rw [← timed_length h arrive_clock hn,← timed_length g depart_clock hn]
  unfold length
  rw [← intervalIntegral.integral_add (length_integrable (timed_path h arrive_clock) hn)
    (length_integrable (timed_path g depart_clock) hn)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht ↦ join_density h g n ht

#print axioms join_speed
#print axioms join_density
#print axioms join_length

end Helmholtz.P1S5Join
end

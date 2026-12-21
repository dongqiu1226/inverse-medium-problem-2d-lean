import P1S5TaylorP

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3102–3112.
Apply the one-dimensional Taylor estimate on the segment between
two actual intercepts. The intermediate points stay inside the
domain of the generator bounds by convexity of the disk.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Real Set Metric
set_option maxHeartbeats 1250000

variable {D n : ℕ} {G : Plane → ℂ} {c h B : ℝ} {y z : Plane}

theorem along_intercept (hg : ContDiff ℝ D G) (hn : n < D) (κ h m θ p d t : ℝ) :
    HasDerivAt (fun u => iteratedDeriv n (generator G κ h m θ) (p+u*d))
      ((d:ℂ)*iteratedDeriv (n+1) (generator G κ h m θ) (p+t*d)) t := by
  have hp := (p_deriv hg hn κ h m θ (p+t*d)).scomp t
    (((hasDerivAt_id' t).mul_const d).const_add p)
  simpa only [Function.comp_def,one_mul,Complex.real_smul] using! hp

theorem generator_taylor (hg : ConeDecay G c D) (hd : 8 ≤ D)
    (hh : h ∈ Ioc 0 1) (κ m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Plane, ‖y‖ ≤ 1 → ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ : ℝ,
      ‖atPoint (generator G κ h m) 0 y θ - atPoint (generator G κ h m) 0 z θ -
        (intercept (y-z) θ : ℂ) * atPoint (generator G κ h m) 1 z θ‖ ≤ C*‖y-z‖^2 := by
  obtain ⟨A,hA,hb⟩ := generator_bound hg (r:=2) (J:=0) (by omega) κ m
  let B := A*h^gweight (m-5/2) 2 0*1
  have hpos := hh.1
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨4*B,by positivity,?_⟩
  intro y hy z hz θ
  let p := intercept z θ
  let d := intercept (y-z) θ
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedDeriv 2 (generator G κ h m θ) (p+t*d)‖ ≤ B := by
    obtain ⟨w,hw,he⟩ := intercept_segment hy hz θ ht
    have h := (hb h hh w hw θ).1 2 0 le_rfl
    simpa only [datum,component,iteratedDeriv_zero,atPoint,he] using h
  have H := scalar_taylor hB (along_intercept hg.2.1 (by omega : 0 < D) κ h m θ p d)
    (along_intercept hg.2.1 (by omega : 1 < D) κ h m θ p d) hu
  have he : p+1*d = intercept y θ := by
    simp only [p,d,intercept,PiLp.sub_apply]
    ring
  rw [he,zero_mul,add_zero] at H
  apply H.trans
  have hu' : |d| ≤ 2*‖y-z‖ := intercept_bound _ _
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hu' 2
  rw [sq_abs] at hh'
  exact (mul_le_mul_of_nonneg_left hh' hB).trans_eq (by ring)

#print axioms along_intercept
#print axioms generator_taylor
end Helmholtz.P1S5Cone
end

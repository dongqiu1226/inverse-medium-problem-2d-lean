import NextA3Left

/-! Compact parameter sets, including the time parameter, can be enlarged
by a fixed smooth mask. This allows a single Fourier profile estimate on
the whole parameter space even when no support hypothesis is given off
the compact set. -/
noncomputable section
namespace Helmholtz.StaticConstruction.Kernels
open MeasureTheory Set Filter Metric
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.P1S4Test (Limited seed seed_smooth seed_core seed_support)
open scoped ContDiff Real Topology

variable {K : Set Index} {R r h B W C : ℝ} {f : Index → Pair → ℝ}

theorem parameter_mask (hr : 0 < r) :
    ∃ p : Index → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      ∀ y, ‖y‖ < r → p y = 1 := by
  let a : ContDiffBump (0:ℝ) := ⟨r,2*r,hr,by linarith⟩
  let p := fun y : Index => seed (2*r) 0 y.1.1 * a y.1.2 * a y.2
  have hp : ContDiff ℝ ∞ p :=
    (((seed_smooth (2*r) 0).comp contDiff_fst.fst).mul
      (a.contDiff.comp contDiff_fst.snd)).mul (a.contDiff.comp contDiff_snd)
  refine ⟨p,hp,?_,?_⟩
  · apply HasCompactSupport.intro (((isCompact_closedBall (0:Pair) (2*r)).prod
      a.hasCompactSupport.isCompact).prod a.hasCompactSupport.isCompact)
    intro y hy
    by_contra hn
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have h₃ := right_ne_zero_of_mul hn
    have ht : ‖y.1.1 - 0‖ < 2*r := seed_support (by positivity) h₁
    exact hy ⟨⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact ht.le),
      subset_tsupport _ h₂⟩,subset_tsupport _ h₃⟩
  intro y hy
  rw [Prod.norm_def,Prod.norm_def] at hy
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hy
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  have hb (s : ℝ) (hs : ‖s‖ < r) : a s = 1 :=
    a.one_of_mem_closedBall (mem_closedBall.mpr (by rw [dist_zero_right]; exact hs.le))
  have hp' : seed (2*r) 0 y.1.1 = 1 :=
    seed_core (by positivity) (by rw [sub_zero]; linarith)
  unfold p
  rw [hp',hb _ h₄,hb _ h₂,one_mul,one_mul]

theorem build (hk : IsCompact K) (hc : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ y ∈ K, Limited R (f y)) :
    ∃ F : (Index × Plane) × Plane → ℂ, Arc.Template F ∧
      ∀ y ∈ K, ∀ x, Arc.Template.fiber F (y,x) = slice (f y) x := by
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun y : Index => y)).continuousOn
  let r := |D| + |R| + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨p,hp,hpk,hone⟩ := parameter_mask hr
  let L := fun z : Index × Pair => p z.1 * seed (2*r) 0 z.2 * f z.1 z.2
  have hL : ContDiff ℝ ∞ L := ((hp.comp contDiff_fst).mul
    ((seed_smooth (2*r) 0).comp contDiff_snd)).mul hc
  let F := fun z : (Index × Plane) × Plane => (L (z.1.1,z.1.2,z.2) : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp
    (hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))
  have hFk : HasCompactSupport F := by
    let U := closedBall (0:Plane) (2*r)
    have hu : IsCompact U := isCompact_closedBall _ _
    apply HasCompactSupport.intro ((hpk.isCompact.prod hu).prod hu)
    intro z hz
    by_contra hn
    have h : p z.1.1 * seed (2*r) 0 (z.1.2,z.2) ≠ 0 :=
      left_ne_zero_of_mul (Complex.ofReal_ne_zero.mp hn)
    have h₁ := subset_tsupport p (left_ne_zero_of_mul h)
    have h₂ := seed_support (by positivity : 0 < 2*r) (right_ne_zero_of_mul h)
    rw [sub_zero,Prod.norm_def] at h₂
    obtain ⟨hx,hy⟩ := max_lt_iff.mp h₂
    exact hz ⟨⟨h₁,by simpa only [U,mem_closedBall,dist_zero_right] using hx.le⟩,
      by simpa only [U,mem_closedBall,dist_zero_right] using hy.le⟩
  refine ⟨F,⟨hF,hFk⟩,?_⟩
  intro y hy x
  funext ξ
  have h₁ : p y = 1 := hone _ (by
    have hb : ‖y‖ ≤ D := hD _ hy
    unfold r
    linarith [le_abs_self D,abs_nonneg R])
  by_cases hv : R < ‖(x,ξ)‖
  · simp [Arc.Template.fiber,F,L,slice,(hf y hy).vanish _ hv]
  have h₂ : seed (2*r) 0 (x,ξ) = 1 :=
    seed_core (by positivity) (by rw [sub_zero]; unfold r; linarith [le_abs_self R,abs_nonneg D])
  simp [Arc.Template.fiber,F,L,slice,h₁,h₂]

theorem uniform_profile (hk : IsCompact K) (hc : ContDiff ℝ ∞ (Function.uncurry f))
    (hf : ∀ y ∈ K, Limited R (f y)) :
    ∃ B : ℝ, 0 < B ∧ ∀ h > 0, ∀ y ∈ K, Arc.LeftControl (profile (f y) h) h B := by
  obtain ⟨F,hF,he⟩ := build hk hc hf
  obtain ⟨B,hB,hb⟩ := hF.sampled zero_le_one
  refine ⟨B,hB,?_⟩
  intro h hh y hy
  let s := fun x : Plane => (y,x)
  have hs : Arc.Sample s 1 := by
    refine ⟨continuous_const.prodMk continuous_id,?_⟩
    intro x z
    change ‖(y-y,z-x)‖ ≤ _
    rw [Prod.norm_def,sub_self,norm_zero,max_eq_right (norm_nonneg _),one_mul,norm_sub_rev]
  have he' : Arc.Template.fiber F ∘ s = slice (f y) := funext (he y hy)
  have H := hb hs hh
  rw [he'] at H
  exact H

end Helmholtz.StaticConstruction.Kernels
end

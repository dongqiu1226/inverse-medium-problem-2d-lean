import RayNormal

/-!
Class C. Lemma 5.5, source/main.tex 1635–1643, 1667–1678.
The first argument remains supported on the unit disk. Only the
second ray needs a representation on tests in the larger disk.
Both orientations of optical polar coordinates are used separately.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real ContDiff
set_option maxHeartbeats 1100000

def InteriorPolar (r : ℝ) (n : Medium) (u : Rays) (τ : ExitTimes)
    (Q : Entry) (P : Center) (j : Kernel) : Prop :=
  ∀ᵐ x ∂area, ∀ σ : Bool,
    (∀ᵐ θ ∂circle, ∀ᵐ t ∂(volume.restrict (Ioc 0 (duration n τ Q P x θ σ))),
      j x (point n u Q P x θ σ t) ≠ 0) ∧
    ∀ f : Plane → ℝ, Measurable f → (∀ y, r ≤ ‖y‖ → f y = 0) →
      Integrable (fun y => f y * n.n y) volume →
      let H := fun θ => ∫ t in Ioc 0 (duration n τ Q P x θ σ),
        f (point n u Q P x θ σ t) * j x (point n u Q P x θ σ t)
      Integrable H circle ∧ (∫ θ, H θ ∂circle) = ∫ y, f y * n.n y

def TestRays (r : ℝ) (n : Medium) (b : ℝ) (u : Rays) (τ : ExitTimes)
    (J : Medium → Contrast → InData b) : Prop :=
  ∀ i : Test r, ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ ball (0:Plane) r → (i.val : Plane → ℝ) =ᵐ[volume] f →
    ∀ᵐ q ∂incomingMeasure b,
      let g := fun t => f (u n q t).1 / n.n (u n q t).1
      IntegrableOn g (Icc 0 (τ n q)) ∧ J n i.val q = ∫ t in Icc 0 (τ n q), g t

def interiorSegment (n : Medium) (u : Rays) (τ : ExitTimes) (Q : Entry) (P : Center)
    (f : Plane → ℝ) (x : Plane) (σ : Bool) (θ : ℝ) :=
  ∫ t in Ioc 0 (duration n τ Q P x θ σ),
    f (point n u Q P x θ σ t) / n.n (point n u Q P x θ σ t)

variable {n : Medium} {r b : ℝ} {u : Rays} {τ : ExitTimes}
    {J : Medium → Contrast → InData b} {Q : Entry} {P : Center} {j : Kernel}

theorem InteriorPolar.restrict (h : InteriorPolar r n u τ Q P j) (hr : 1 < r) :
    PolarLaw n u τ Q P j := by
  filter_upwards [h] with x hx
  exact fun σ => ⟨(hx σ).1,fun g hm hg => (hx σ).2 g hm (fun y hy => hg y (hr.le.trans hy))⟩

theorem interior_rows (hl : InteriorPolar r n u τ Q P j)
    (hm : Measurable (Function.uncurry j)) {f : Plane → ℝ}
    (hf : Measurable f) (hs : ∀ y, r ≤ ‖y‖ → f y = 0) :
    ∀ᵐ x ∂area, Integrable (fun y => f y / j x y) →
      ∀ σ : Bool, Integrable (interiorSegment n u τ Q P f x σ) circle ∧
      (∫ θ, interiorSegment n u τ Q P f x σ θ ∂circle) = ∫ y, f y / j x y := by
  filter_upwards [hl] with x hx
  intro hi σ
  have hj : Measurable (j x) := hm.comp (measurable_const.prodMk measurable_id)
  let g := fun y => (f y / j x y) / n.n y
  have hg : Measurable g := (hf.div hj).div n.cont.measurable
  have hu (y : Plane) (hy : r ≤ ‖y‖) : g y = 0 := by simp [g,hs y hy]
  have he : (fun y => g y * n.n y) = fun y => f y / j x y := by
    funext y
    exact div_mul_cancel₀ _ (n.pos y).ne'
  let H := fun θ => ∫ t in Ioc 0 (duration n τ Q P x θ σ),
    g (point n u Q P x θ σ t) * j x (point n u Q P x θ σ t)
  obtain ⟨hI,hV⟩ := (hx σ).2 g hg hu (by rwa [he])
  have hH : H =ᵐ[circle] interiorSegment n u τ Q P f x σ := by
    filter_upwards [(hx σ).1] with θ hθ
    apply integral_congr_ae
    filter_upwards [hθ] with t ht
    let y := point n u Q P x θ σ t
    have hn : j x y ≠ 0 := ht
    change (f y / j x y / n.n y) * j x y = f y / n.n y
    field_simp [hn,(n.pos y).ne']
  exact ⟨hI.congr hH,(integral_congr_ae hH.symm).trans (hV.trans (by rw [he]))⟩

theorem test_rows (ht : TestRays r n b u τ J) (hq : PullbackNull b Q)
    (hp : Through n τ Q P) (hl : InteriorPolar r n u τ Q P j)
    (hm : Measurable (Function.uncurry j)) (i : Test r) :
    ∀ᵐ x ∂area, Integrable (fun y => normal j x y * i.val y) →
      (∫ θ, J n i.val (Q x θ) ∂circle) = ∫ y, normal j x y * i.val y := by
  obtain ⟨f,hf,hc,hs,he⟩ := i.property
  have ho (y : Plane) (hy : r ≤ ‖y‖) : f y = 0 := by
    by_contra h
    exact (not_lt.mpr hy) (mem_ball_zero_iff.mp (hs (subset_tsupport f h)))
  filter_upwards [hq _ (ht i f hf hc hs he),hp,interior_rows hl hm hf.continuous.measurable ho]
    with x hx hP hh
  intro hI
  have hrow : (fun y => normal j x y * i.val y) =ᵐ[volume] fun y => 2*(f y / j x y) := by
    filter_upwards [he] with y hy
    rw [hy,normal]
    ring
  have hi := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)) _).mp
    (hI.congr hrow)
  have hsplit : (fun θ => J n i.val (Q x θ)) =ᵐ[circle] fun θ =>
      interiorSegment n u τ Q P f x true θ + interiorSegment n u τ Q P f x false θ := by
    filter_upwards [hx,hP] with θ hθ hu
    exact hθ.2.trans (split_interval _ hu.1 hu.2 hθ.1)
  rw [integral_congr_ae hsplit,integral_add (hh hi true).1 (hh hi false).1,
      (hh hi true).2,(hh hi false).2,integral_congr_ae hrow,integral_const_mul,two_mul]

#print axioms InteriorPolar.restrict
#print axioms interior_rows
#print axioms test_rows
end Helmholtz.Interfaces.RayForms
end

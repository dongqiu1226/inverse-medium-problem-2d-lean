import HourAColumn

/-!
The interior disk estimate used at main.tex, line 1333. This is
the local Poisson estimate for a scalar field, before specialization
to a Helmholtz equation. The application below proves the disk
inclusion and the two required bounds separately for each column.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Metric Filter
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.LocalResolvent (lap equation testAction)
open Helmholtz.Direct.Comparison (zero_forcing)
open Helmholtz.Paper.SmoothRows (RowFamily Total totalSolution anglesOf)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.P1S5Kernel (direction dir_norm)
open scoped ContDiff Real

/-- Distributional −Δu = f on an open disk. -/
def PoissonOn (x : Plane) (r : ℝ) (u f : Function2) :=
  ∀ ψ : Function2, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x r →
    (∫ z, u z*(-lap ψ z) - f z*ψ z) = 0

/-- Classical interior gradient estimate for Poisson's equation,
in its consequence for increments from the center to the half disk.
See Gilbarg and Trudinger, *Elliptic Partial Differential Equations
of Second Order*, Chapter 4, interior estimates for Poisson's equation.
This parameter has no dependence on the coefficient or the frequency. -/
def PoissonGradient (G : ℝ) :=
  ∀ x : Plane, ∀ r : ℝ, 0 < r → ∀ u f : Function2, Continuous u → Continuous f →
    PoissonOn x r u f → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    (∀ z ∈ ball x r, ‖u z‖ ≤ A) → (∀ z ∈ ball x r, ‖f z‖ ≤ B) →
    ∀ y : Plane, ‖y-x‖ ≤ r/2 → r*‖u y-u x‖ ≤ G*(A+r^2*B)*‖y-x‖

variable {r : RowFamily} {U : Total} {u : Function2} {n γ : Plane → ℝ}
    {G C h k P R A L : ℝ}

theorem interior (grad : PoissonGradient G) (hg : 0 ≤ G) (hn : MediumBound n C)
    (hh : 0 < h) (hu : h ≤ 1/4) (hk : 0 < k) (hp : (h*k)^2 ≤ P)
    (hs : SmallOn u A) (he : equation (1/k) n u 0)
    (x y : Plane) (hx : ‖x‖ ≤ 3/2) (hy : ‖y-x‖ ≤ h/2) :
    h*‖u y-u x‖ ≤ G*(1+P*C)*A*‖y-x‖ := by
  let f := fun z => (k:ℂ)^2*(n z:ℂ)*u z
  have hf : Continuous f :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hn.cont)).mul hs.2.1
  have hw : PoissonOn x h u f := by
    intro ψ hψ hψ' _
    have ht := (zero_forcing hk he ψ hψ hψ').2
    refine Eq.trans (integral_congr_ae ?_) ht
    filter_upwards with z
    simp only [f,Pi.zero_apply]
    ring
  have hb (z : Plane) (hz : z ∈ ball x h) : ‖u z‖ ≤ A := by
    apply hs.2.2
    rw [mem_ball,dist_eq_norm] at hz
    linarith [norm_sub_le_norm_sub_add_norm_sub z x 0,show ‖z-0‖ = ‖z‖ by simp,
      show ‖x-0‖ = ‖x‖ by simp]
  have hc := hn.pos
  have ha := hs.1
  have ht (z : Plane) (hz : z ∈ ball x h) : ‖f z‖ ≤ k^2*C*A := by
    unfold f
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg hk.le,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hn.band z) (sq_nonneg _)) (hb z hz)
      (norm_nonneg _) (by positivity)
  refine (grad x h hh u f hs.2.1 hf hw A (k^2*C*A) ha (by positivity) hb ht y hy).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc G]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg hc.le ha)]) hg

theorem inner_norm {v : CircleL2} (ha : 0 ≤ A)
    (h : ∀ w : CircleL2, ‖inner ℂ v w‖ ≤ A*‖w‖) : ‖v‖ ≤ A := by
  by_cases hv : v = 0
  · rwa [hv,norm_zero]
  have hs := h v
  have hself : ‖inner ℂ v v‖ = ‖v‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hself,sq] at hs
  exact le_of_mul_le_mul_right hs (norm_pos_iff.mpr hv)

theorem row_interior (grad : PoissonGradient G) (hg : 0 ≤ G) (hn : MediumBound n C)
    (hh : 0 < h) (hu : h ≤ 1/4) (hk : 0 < k) (hp : (h*k)^2 ≤ P)
    (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x)
    (hv : rowControl (diskRow 2 r) R)
    (x y : Plane) (hx : ‖x‖ ≤ 3/2) (hy : ‖y-x‖ ≤ h/2) :
    h*‖r y-r x‖ ≤ G*(1+P*C)*R*‖y-x‖ := by
  have hp' := (sq_nonneg _).trans hp
  have hc := hn.pos
  have hR := (norm_nonneg _).trans (hv.2 0)
  rw [← Real.norm_of_nonneg hh.le,← norm_smul]
  refine inner_norm (by positivity) ?_
  intro w
  have H := interior grad hg hn hh hu hk hp (test_small ht hr hv w)
    (test_solution ht hr w).2 x y hx hy
  erw [← Complex.coe_smul,inner_smul_left,norm_mul,Complex.norm_conj,
    Complex.norm_of_nonneg hh.le,inner_sub_left]
  exact H.trans_eq (by ring)

theorem lip_plateau (hγ : plateau γ (9/8) (5/4)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Plane, |γ x - γ y| ≤ L*‖x-y‖ := by
  have hc : Continuous (fderiv ℝ γ) := (hγ.1.fderiv_right (m := 0) (by simp)).continuous
  have hs : HasCompactSupport (fderiv ℝ γ) := (plateau_compact hγ).fderiv (𝕜 := ℝ)
  obtain ⟨L,hL⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro x y
  rw [← Real.norm_eq_abs]
  apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hγ.1.differentiable (by simp) z) _ (mem_univ y) (mem_univ x)
  intro z _
  by_cases hz : z ∈ tsupport (fderiv ℝ γ)
  · exact (hL z hz).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero]
    exact le_max_right _ _

end Helmholtz.Nontrapping.ShellGain.Elliptic
end

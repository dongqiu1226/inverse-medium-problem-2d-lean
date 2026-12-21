import CnSourceControl

/-!
Lemma 3.2. Localize the distributional equality and remove the frequency
scaling. Terms outside the smaller disk vanish by support of the test and
of its second derivative. This works for arbitrary real positive frequencies.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


variable {n : Medium} {w u S : Field} {r k : ℝ}

theorem zero_forcing (hk : 0 < k) (h : equation (1/k) n u 0) :
    rawForced k n u 0 := by
  intro φ hφ he
  obtain ⟨hi,hz⟩ := h φ hφ he
  have ht : zeroTest (fun x ↦ u x*testAction (1/k) n φ x) := ⟨hi,hz⟩
  have hh := ht.scale ((k:ℂ)^2)
  have h₀ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs : (fun x ↦ (k:ℂ)^2*(u x*testAction (1/k) n φ x)) =
      (fun x ↦ u x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x) - (0:Field) x*φ x) := by
    funext x
    simp only [testAction,Pi.zero_apply,Complex.ofReal_div,Complex.ofReal_one]
    field_simp <;> ring
  rw [hs] at hh
  exact hh

theorem vanishing_test {φ : Field} (h : Here r φ) {x : Plane} (hx : r ≤ ‖x‖) :
    φ x = 0 ∧ lap φ x = 0 := by
  have he : φ =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport φ)ᶜ from fun hh ↦ hx.not_gt (mem_ball.mp (h.2.2 hh)))]
      with y hy
    exact not_not.mp fun hv ↦ hy (subset_tsupport φ hv)
  have hf : fderiv ℝ φ =ᶠ[𝓝 x] (fun _ ↦ (0 : Plane →L[ℝ] ℂ)) := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    have hyy : φ =ᶠ[𝓝 y] (fun _ => 0) := hy
    rw [hyy.fderiv_eq]
    simp
  refine ⟨he.eq_of_nhds,?_⟩
  simp [lap,hf.fderiv_eq]

theorem local_homogeneous (hw : rawForced k n w S) (hu : rawForced k n u 0)
    (hs : ∀ x, ‖x‖ < r → S x = 0) :
    LocalEquation r n (k:ℂ) (w-u) := by
  intro φ hφ
  have h₁ := hw φ hφ.1 hφ.2.1
  have h₂ := hu φ hφ.1 hφ.2.1
  let A := fun x ↦ -lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x
  have e₁ : zeroTest (fun x ↦ w x*A x - S x*φ x) := h₁
  have e₂ : zeroTest (fun x ↦ u x*A x - (0:Field) x*φ x) := h₂
  have he := e₁.add (e₂.scale (-1))
  have hh : ((fun x ↦ w x*A x-S x*φ x) + fun x ↦ (-1:ℂ)*(u x*A x-(0:Field) x*φ x)) =
      (fun x ↦ (w-u) x*A x) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
    rcases lt_or_ge ‖x‖ r with hx|hx
    · rw [hs x hx]
      ring
    · rw [(vanishing_test hφ hx).1]
      ring
  rw [hh] at he
  exact he

theorem local_difference (hw : rawForced k n (χ*w) S) (hu : rawForced k n u 0)
    (hS : Annular S) : LocalEquation (9/8) n (k:ℂ) (w-u) := by
  have hh := local_homogeneous (r := 9/8) hw hu fun x hx ↦ by
    by_contra h
    linarith [(hS x h).1]
  intro φ hφ
  have he : (fun x ↦ (χ*w-u) x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x)) =
      (fun x ↦ (w-u) x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x)) := by
    funext x
    rcases lt_or_ge ‖x‖ (9/8) with hx|hx
    · rw [Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,χ_one (by linarith),one_mul]
    · obtain ⟨h₁,h₂⟩ := vanishing_test hφ hx
      simp [h₁,h₂]
  rw [← he]
  exact hh φ hφ

#print axioms zero_forcing
#print axioms vanishing_test
#print axioms local_homogeneous
#print axioms local_difference

end Helmholtz.Direct.Comparison
end

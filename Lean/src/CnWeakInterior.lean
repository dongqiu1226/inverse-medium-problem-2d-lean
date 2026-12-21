import CnLocalWeak

/-!
Lemmas 3.1–3.2. The only elliptic hypothesis is an interior Poisson estimate
on concentric disks, with no potential and no parameter. Apply it to the
computed right hand side to obtain the two powers of frequency uniformly.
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


def PoissonInterior : Prop :=
  ∀ r R : ℝ, 0 < r → r < R → ∃ A : ℝ, 0 < A ∧
    ∀ u f : Field, Continuous u → Continuous f →
    (∀ φ, Here R φ → zeroTest (fun x ↦ u x*(-lap φ x)-f x*φ x)) →
    Htwo r u (A*(diskNorm R u+diskNorm R f))

theorem Htwo.mono {r M L : ℝ} {u : Field} (h : Htwo r u M) (hl : M ≤ L) :
    Htwo r u L := by
  obtain ⟨hu,D,Q,hd,hq,he⟩ := h
  exact ⟨hu,D,Q,hd,hq,he.trans hl⟩

theorem disk_compare {f g : Field} (hf : Continuous f) (hg : Continuous g)
    (r : ℝ) {C : ℝ} (hC : 0 ≤ C) (he : ∀ x, ‖f x‖ ≤ C*‖g x‖) :
    diskNorm r f ≤ C*diskNorm r g := by
  rw [disk_extension r hf,disk_extension r hg]
  have hs : ‖(C:ℂ) • onBall r g hg‖ = C*‖onBall r g hg‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hC]
  rw [← hs]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ball_ae r f hf,Lp.coeFn_smul (C:ℂ) (onBall r g hg),
    ball_ae r g hg] with x hx hy hz
  rw [hx,hy,Pi.smul_apply,hz,norm_smul,Complex.norm_real,Real.norm_of_nonneg hC]
  by_cases h : x ∈ ball r
  · simpa only [Set.indicator_of_mem h] using he x
  · simp [h]

variable {r R B : ℝ}

theorem interior_homogeneous (h : PoissonInterior) (hr : 0 < r) (hR : r < R)
    (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : Medium) (z : ℂ) (u : Field), Continuous n →
      (∀ x, |n x-1| ≤ B) → Continuous u → LocalEquation R n z u →
      Htwo r u (A*(1+‖z‖)^2*diskNorm R u) := by
  obtain ⟨C,hC,hp⟩ := h _ _ hr hR
  refine ⟨C*(1+B),by positivity,?_⟩
  intro n z u hn hb hu he
  let f := fun x ↦ z^2*(n x:ℂ)*u x
  have hf : Continuous f :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hn)).mul hu
  have h₀ (x) : ‖f x‖ ≤ ‖z‖^2*(1+B)*‖u x‖ := by
    have h₁ : |n x| ≤ 1+B := by
      have ht := abs_le.mp (hb x)
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simp only [f,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
      (norm_nonneg _)
  have hj := disk_compare hf hu R (by positivity) h₀
  have ht : Htwo r u (C*(diskNorm R u+diskNorm R f)) := by
    apply hp u f hu hf
    intro φ hφ
    have eq : (fun x ↦ u x*(-lap φ x)-f x*φ x) =
        (fun x ↦ u x*(-lap φ x-z^2*(n x:ℂ)*φ x)) := by
      funext x
      unfold f
      ring
    rw [eq]
    exact he _ hφ
  apply ht.mono
  have hh : 1+‖z‖^2*(1+B) ≤ (1+B)*(1+‖z‖)^2 := by
    nlinarith [norm_nonneg z,mul_nonneg hB (norm_nonneg z)]
  have hs := mul_le_mul_of_nonneg_right hh (disk_nonneg R u)
  rw [mul_assoc C,mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [hj,hs]

#print axioms Htwo.mono
#print axioms disk_compare
#print axioms interior_homogeneous

end Helmholtz.Direct.Comparison
end

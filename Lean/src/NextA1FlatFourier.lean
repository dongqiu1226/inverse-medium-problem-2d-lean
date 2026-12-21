import NextA1FlatBump
import ScBandAction

/-! Local multiplication in L². Testing the weak derivative against
a cutoff plane wave yields the Cartesian Fourier identity, including
the term from differentiating the cutoff. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory FourierTransform
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (cutoff_l1)

variable {R C : ℝ} {a : Plane → ℂ} {u v F P Q : Signal} {i : Fin 2}

def Mapped (a : Plane → ℂ) (u F : Signal) : Prop :=
  ∀ᵐ x : Plane, F x = a x * u x

theorem multiply (ha : Here R a) (hb : ∀ x, ‖a x‖ ≤ C) (u : Signal) :
    ∃ F : Signal, Mapped a u F ∧ ‖F‖ ≤ C*‖u‖ := by
  have hc := (norm_nonneg _).trans (hb 0)
  have h : MemLp (fun x => C*‖u x‖) 2 volume := (Lp.memLp u).norm.const_smul C
  have hi : MemLp (fun x => a x*u x) 2 volume := by
    refine h.mono' (ha.1.continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  let F : Signal := hi.toLp _
  have he : Mapped a u F := hi.coeFn_toLp
  refine ⟨F,he,?_⟩
  calc
    _ ≤ ‖(C:ℂ) • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [he,Lp.coeFn_smul (C:ℂ) u] with x hx hy
      rw [hx,hy,Pi.smul_apply,norm_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = _ := by rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]

theorem Mapped.integrable (h : Mapped a u F) (ha : Here R a) : Integrable (⇑F) := by
  refine cutoff_l1 ha.2.1.isCompact F ?_
  filter_upwards [h] with x hx hn
  rw [hx,image_eq_zero_of_notMem_tsupport hn,zero_mul]

def wave (ξ : Plane) := plane (planeExponent ((2*π) • ξ))

theorem integral_wave (f : Plane → ℂ) (ξ : Plane) :
    𝓕 f ξ = ∫ x, f x * wave ξ x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,wave,plane,planeExponent_eval,real_inner_smul_right,mul_comm]
  congr 2
  push_cast
  ring

theorem integrable_wave {f : Plane → ℂ} (hf : Integrable f) (ξ : Plane) :
    Integrable (fun x => f x * wave ξ x) := by
  have hc : Continuous (wave ξ) := (plane_smooth _).continuous
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul]
  simp [wave,plane,planeExponent_eval,Complex.norm_exp]

def phase (i : Fin 2) (ξ : Plane) := planeExponent ((2*π) • ξ) (basisVec i)

theorem weak_fourier (hd : WeakPartial R i u v) (ha : Here R a)
    (hF : Mapped a u F) (hP : Mapped (dx i a) u P) (hQ : Mapped a v Q) :
    ∀ᵐ ξ : Plane, (𝓕 (P+Q) : Signal) ξ = -phase i ξ * (𝓕 F : Signal) ξ := by
  have hi := hF.integrable ha
  have hj : Integrable (⇑(P+Q)) :=
    ((hP.integrable (dx_here ha i)).add (hQ.integrable ha)).congr (Lp.coeFn_add P Q).symm
  filter_upwards [P1RayFourier.integral_rep F hi,P1RayFourier.integral_rep (P+Q) hj]
    with ξ hξ hξ'
  rw [hξ,hξ',integral_wave,integral_wave]
  have hw : ContDiff ℝ ∞ (wave ξ) := plane_smooth _
  have he : zeroTest (fun x => (P+Q : Signal) x*wave ξ x +
      phase i ξ*(F x*wave ξ x)) := by
    apply (hd _ (test_mul ha hw)).change
    filter_upwards [hF,hP,hQ,Lp.coeFn_add P Q] with x hx hy hz hu
    rw [hx,hu,Pi.add_apply,hy,hz,dx_mul i ha.1 hw]
    simp only [Pi.add_apply,Pi.mul_apply,wave,dx_plane,phase]
    ring
  have h₀ := he.2
  rw [integral_add (integrable_wave hj ξ) ((integrable_wave hi ξ).const_mul _),
    integral_const_mul] at h₀
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h₀

end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end

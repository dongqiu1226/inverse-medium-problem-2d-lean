import NextA2Embedding
import HourDPhysicalPrior

/-! Transfer the uniform embedding back to the unitary angular Fourier
transform used by the optical argument. No assumption that the
perturbation is itself a positive medium is needed. -/
noncomputable section
namespace Helmholtz.HourD
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace
open Helmholtz.Nontrapping (Signal signal_energy)
open Helmholtz.Nontrapping.EscapeGraph (posPhase physicalFrame scaled)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

theorem angular_direct (f : Plane → ℂ) (ξ : Plane) :
    direct f ξ = ((2*π:ℝ):ℂ)*hat f ((2*π) • ξ) := by
  have ht : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0)
  rw [hat,mul_inv_cancel_left₀ ht,direct]
  apply integral_congr_ae
  filter_upwards with x
  rw [posPhase,← Complex.exp_conj,real_inner_smul_right]
  congr 2
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem angular_power (f : Plane → ℂ) (ξ : Plane) :
    ‖((bracket ξ^(5/2:ℝ):ℝ):ℂ)*direct f ξ‖^2 =
      (2*π)^2 * powerEnergy (5/2) f ((2*π) • ξ) := by
  have h := SobolevJet.positive ξ
  have he : (bracket ξ ^ (5/2:ℝ))^2 = (1+‖(2*π) • ξ‖^2)^(5/2:ℝ) := by
    have hb : bracket ξ ^ 2 = 1+‖(2*π) • ξ‖^2 := by
      rw [bracket,Real.sq_sqrt (by positivity),scaled,mul_one]
    rw [← hb,← Real.rpow_two,← Real.rpow_two,
      ← Real.rpow_mul h.le,← Real.rpow_mul h.le,mul_comm]
  rw [angular_direct,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h.le _),mul_pow,he,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,powerEnergy]
  ring

theorem lifted_sobolev {f : Plane → ℝ} {M : ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) (hf : Sobolev (5/2) (lifted f) M) :
    Sobolev52 (fun x => f x + 1) |M| := by
  have ht : 0 < 2*π := by positivity
  have h₁ : Continuous (lifted f) := Complex.continuous_ofReal.comp hc
  have h₂ : HasCompactSupport (lifted f) := hs.comp_left Complex.ofReal_zero
  have hl : MemLp (lifted f) 2 volume := h₁.memLp_of_hasCompactSupport h₂
  let u : Signal := hl.toLp _
  have hu : (fun x => u x) =ᵐ[volume] lifted f := hl.coeFn_toLp
  let g := fun ξ => ((bracket ξ^(5/2:ℝ):ℝ):ℂ)*direct (lifted f) ξ
  have hc' : Continuous (direct (lifted f)) := by
    simp_rw [show direct (lifted f) = fun ξ =>
        ((2*π:ℝ):ℂ)*hat (lifted f) ((2*π) • ξ) from funext (angular_direct _)]
    exact continuous_const.mul ((plane_hat_cont hc
      (hc.integrable_of_hasCompactSupport hs)).comp (show Continuous (fun x : Plane => (2*π) • x) by fun_prop))
  have hg : Continuous g := (Complex.continuous_ofReal.comp
    (SobolevJet.bracket_cont.rpow_const (fun _ => Or.inr (by norm_num)))).mul hc'
  have hw : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    exact (dilated_integrable ht hf.1 (power_nn _ _)).congr
      (Eventually.of_forall fun ξ => (angular_power _ ξ).symm)
  let w : Signal := hw.toLp _
  have he : (fun ξ => w ξ) =ᵐ[volume] g := hw.coeFn_toLp
  refine ⟨u,w,?_,?_,?_⟩
  · filter_upwards [hu] with x hx
    simp [hx,profile,lifted]
  · filter_upwards [he,forward_compact _ (h₁.integrable_of_hasCompactSupport h₂) u hu]
      with ξ hξ hi
    rw [hξ,hi]
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [signal_energy,sq_abs]
  refine le_trans ?_ hf.2
  rw [← dilated_integral ht (powerEnergy (5/2) (lifted f))]
  exact le_of_eq (integral_congr_ae (he.mono fun ξ hξ => by dsimp only at hξ ⊢; rw [hξ]; exact angular_power _ _))

theorem bounded_embedding : BoundedEmbedding := by
  intro M
  obtain ⟨K,hK,h⟩ := sobolev_embedding (1/4) (by norm_num) (by norm_num)
  let A := 1+K*|M|
  have hK' := zero_lt_one.trans_le hK
  have hp : 0 < A := by unfold A; positivity
  refine ⟨2*A,by positivity,?_⟩
  intro f hc hs hf
  let n := fun x => f x+1
  obtain ⟨hd,hg⟩ := h n (hc.add continuous_const) |M| (abs_nonneg _) (lifted_sobolev hc hs hf)
  have he : f = fun x => n x - 1 := by ext x; simp [n]
  have hD (x) : fderiv ℝ f x = fderiv ℝ n x := by
    rw [he]
    exact ((hd.cd.differentiable one_ne_zero x).hasFDerivAt.sub_const 1).fderiv
  refine ⟨by rw [he];exact hd.cd.sub contDiff_const,?_⟩
  intro x y
  constructor
  · rw [show f x - f y = n x - n y by unfold n;ring]
    by_cases hz : x = y
    · rw [hz,sub_self,abs_zero];positivity
    rcases le_total ‖x-y‖ 1 with hxy|hxy
    · have hb := Real.rpow_le_rpow_of_exponent_ge
        (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hxy (by norm_num : (1:ℝ)/4 ≤ 1)
      rw [Real.rpow_one] at hb
      have hl : |n x-n y| ≤ A*‖x-y‖ := by
        rw [← Real.norm_eq_abs]
        exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hd.cd.differentiable one_ne_zero z) (fun z _ => hd.grad z)
          (mem_univ y) (mem_univ x)
      exact hl.trans (mul_le_mul (by linarith) hb (norm_nonneg _) (by positivity))
    exact (abs_sub _ _).trans ((add_le_add (hd.bound x) (hd.bound y)).trans
      ((two_mul A).symm.le.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hxy (by norm_num)))))
  rw [hD,hD]
  exact (hg x y).trans (mul_le_mul_of_nonneg_right (show A ≤ 2*A by linarith) (by positivity))

end Helmholtz.HourD
end

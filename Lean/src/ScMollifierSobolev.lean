import ScMollifierIntegral

/-!
Section 4, lines 782–787 and 1061–1068. C. The Fourier transform
acts only on the compact perturbation n-1. The weight has order
exactly 5/2. A single use of the L¹ ∩ L² Fourier compatibility
(ForwardCompact, classical Plancherel) identifies the frequency
response of the actual smoothed medium.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def bracket (ξ : Plane) := Real.sqrt (1 + ‖scaled 1 ξ‖^2)

def Sobolev52 (n : Plane → ℝ) (M : ℝ) : Prop :=
  ∃ u w : Signal, (fun x => u x) =ᵐ[volume] profile n ∧
    (∀ᵐ ξ ∂(volume : Measure Plane),
      w ξ = ((bracket ξ ^ (5/2:ℝ) : ℝ) : ℂ) * physicalFrame u ξ) ∧ ‖w‖ ≤ M

theorem bracket_dominates (ξ : Plane) : ‖scaled 1 ξ‖ ≤ bracket ξ := by
  calc
    _ = Real.sqrt (‖scaled 1 ξ‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
variable {n : Plane → ℝ} {D R r M h : ℝ}

/-- The frequency estimate is uniform in the number and location
of the Fourier modes. The norm bound includes the entire tail. -/
theorem mollify_h52_radius (hf : ForwardCompact) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hn : DiskData n D R) (hs : Sobolev52 n M) (hr : 0 ≤ r) :
    ∃ q : Signal, (∀ᵐ x ∂(volume : Measure Plane),
      q x = ((mollify μ r n x - n x : ℝ) : ℂ)) ∧ ‖q‖ ≤ 3*M*r^(5/2:ℝ) := by
  obtain ⟨u,w,hu,hw,hM⟩ := hs
  obtain ⟨v,hv⟩ := (smooth_signal hμ hn hr).2
  refine ⟨v-u,?_,?_⟩
  · filter_upwards [hu,hv,Lp.coeFn_sub v u] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
    unfold profile
    push_cast
    ring
  · let K := 3*r^(5/2:ℝ)
    have hk : 0 ≤ K := by unfold K; positivity
    have hvu : ‖physicalFrame (v-u)‖ ≤ ‖(K:ℂ) • w‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mollify_transform hf hμ hn hr hu hv,hw,Lp.coeFn_smul (K:ℂ) w]
        with ξ hq he hkw
      have hp := (smooth_symbol_power hμ hr (a := 5/2) (by norm_num) (by norm_num) ξ).2
      have ht := hp.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (bracket_dominates ξ) (by norm_num : (0:ℝ) ≤ 5/2))
        hk)
      have hb : 0 ≤ bracket ξ := Real.sqrt_nonneg _
      rw [hq,hkw,Pi.smul_apply,smul_eq_mul,he,norm_mul,norm_mul,norm_mul,
        Complex.norm_real,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hk,abs_of_nonneg (Real.rpow_nonneg hb _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hk] at hvu
    refine (hvu.trans (mul_le_mul_of_nonneg_left hM hk)).trans_eq ?_
    unfold K
    ring

/-- Line 784. In particular no C¹,¹ bound is passed to the
Sobolev case in order to use the pointwise Taylor formula. -/
theorem mollify_h52 (hf : ForwardCompact) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hn : DiskData n D R) (hs : Sobolev52 n M) (hh : 0 < h) :
    ∃ q : Signal, (∀ᵐ x ∂(volume : Measure Plane),
      q x = ((mollify μ (h ^ (39/40:ℝ)) n x - n x : ℝ) : ℂ)) ∧
      ‖q‖ ≤ 3*M*h^(2 + 7/16:ℝ) := by
  obtain ⟨q,hq,hb⟩ := mollify_h52_radius hf hμ hn hs
    (r := h ^ (39/40:ℝ)) (by positivity)
  rw [← Real.rpow_mul hh.le,show (39/40:ℝ)*(5/2) = 2+7/16 by norm_num] at hb
  exact ⟨q,hq,hb⟩

theorem flat_coefficient_data (hn : Coefficient n D)
    (he : ∀ x, R < ‖x‖ → n x = 1) : DiskData n D R :=
  ⟨hn.diff.continuous,fun x => by rw [abs_of_pos (hn.pos x)]; exact hn.upper x,he⟩

theorem smooth_exterior (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hn : DiskData n D 1)
    (hh : 0 < h) (hu : h ≤ 1) :
    ∀ x, 2 < ‖x‖ → mollify μ (h ^ (39/40:ℝ)) n x = 1 := by
  have hr : h ^ (39/40:ℝ) ≤ 1 :=
    Real.rpow_le_one hh.le hu (by norm_num)
  intro x hx
  exact mollify_exterior hμ (by positivity) hn.exterior (by linarith)


theorem mollify_prior (hf : ForwardCompact) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hn : DiskData n D R) (hp : Coefficient n D ∨ Sobolev52 n M) (hr : 0 ≤ r) :
    (∀ x, |mollify μ r n x - n x| ≤ max D (3*M) * r^2) ∨
    ∃ q : Signal, (∀ᵐ x ∂(volume : Measure Plane),
      q x = ((mollify μ r n x - n x : ℝ) : ℂ)) ∧
      ‖q‖ ≤ max D (3*M) * r^(5/2:ℝ) := by
  rcases hp with hc | hs
  · exact Or.inl fun x => (mollify_sup hμ hc hr x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · obtain ⟨q,hq,hb⟩ := mollify_h52_radius hf hμ hn hs hr
    exact Or.inr ⟨q,hq,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hr _))⟩

#print axioms bracket_dominates
#print axioms mollify_h52_radius
#print axioms mollify_h52
#print axioms flat_coefficient_data
#print axioms smooth_exterior
#print axioms mollify_prior

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

import WFC3Control
import WFC3Contrast
import WFC3Ripple
import WFC3Medium
import WFC3Lens

/-! TeX 2242–2249, 2616–2625. A single lens for a given R and tolerance.
The estimates hold throughout the whole real slab and identify the actual
H^(5/2) representative, so that totalization at zero is never needed. -/
noncomputable section
open Filter MeasureTheory Helmholtz.Data Helmholtz.Instability.P1Flow
open scoped Real Topology ContDiff
namespace Helmholtz.Instability.Strip

theorem slab_decay {ε C : ℝ} (hε : 0 < ε) (hc : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      |b| * (C * N^(5/2:ℝ)) ≤ ε/2 := by
  have ht : Tendsto (fun N : ℝ => C * N^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul C
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos hε)),eventually_gt_atTop (0:ℝ)]
    with N hn hN
  intro b hb
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans (le_trans (le_of_eq ?_) hn)
  have he : C * N^(-(1/2:ℝ)) = C * (N^3)⁻¹ * N^(5/2:ℝ) := by
    rw [show -(1/2:ℝ) = -((3:ℕ):ℝ)+5/2 by norm_num,Real.rpow_add hN,
      Real.rpow_neg hN.le,Real.rpow_natCast,mul_assoc]
  rw [he]
  ring

namespace LensData
variable {R P : ℕ} (h : LensData R P)

def base (z : Plane) : ℂ := ↑(h.model.r z)

theorem base_integrable : Integrable h.base :=
  (Complex.continuous_ofReal.comp h.model.sr.continuous).integrable_of_hasCompactSupport
    (h.model.cr.comp_left (g:=Complex.ofReal) (by simp))

theorem contrast_sample {u : HSpace} (hu : h52rep h.base u) {N b : ℝ}
    {v : HSpace} (hv : h52rep (Helmholtz.Critical.WFC0.ripple h.model.χ N) v)
    {n : Medium} (hn : n.n = h.model.sampleCoefficient N b) :
    contrast n = u + b • v := by
  let q := Helmholtz.Critical.WFC0.ripple h.model.χ N
  have he : coeff n = h.base + b • q := by
    funext z
    rw [coeff,hn,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Model.sampleCoefficient,
      medium,Model.Q,ripple]
    change ((1+h.model.r z + b * (h.model.χ z * Real.cos (N*z 1)) - 1 : ℝ):ℂ) =
      (h.model.r z:ℂ) + (b:ℂ) * ((h.model.χ z:ℂ) * (Real.cos (N*z 1):ℂ))
    push_cast
    ring
  have hq : Integrable q volume := by
    have he' : q = fun z => (h.model.Q N z : ℂ) := by
      funext z
      unfold q Helmholtz.Critical.WFC0.ripple Model.Q ripple
      rw [Complex.ofReal_mul]
      rfl
    rw [he']
    exact (Complex.continuous_ofReal.comp (h.model.sq N).continuous).integrable_of_hasCompactSupport
      ((h.model.cq N).comp_left (g:=Complex.ofReal) (by simp))
  apply contrast_eq
  rw [he]
  exact h52rep_add h.base_integrable (hq.smul b) hu (h52rep_smul hv b)

theorem tiny_slab {ε : ℝ} (hε : 0 < ε)
    {u : HSpace} (hu : h52rep h.base u) (hs : ‖u‖ < ε/4)
    (hb : ∀ z, |h.model.r z| ≤ ε/4 ∧ ‖fderiv ℝ h.model.r z‖ ≤ ε/4) :
    ∀ᶠ N : ℝ in atTop, ∀ b : ℝ, |b| ≤ (N^3)⁻¹ → ∀ n : Medium,
      n.n = h.model.sampleCoefficient N b →
      ‖contrast n‖ < ε ∧ ∀ z, |n.n z - 1| ≤ ε ∧ ‖fderiv ℝ n.n z‖ ≤ ε := by
  obtain ⟨C,hC,hq⟩ := ripple_H52 h.model.cc h.model.sc
  obtain ⟨D,hD,hd⟩ := ripple_bound h.model.norm h.model.sc h.model.cc 1
  have hD' := zero_le_one.trans hD
  filter_upwards [eventually_ge_atTop (1:ℝ),slab_decay hε hC,slab_decay hε hD'] with N hN hc he
  intro b ha n hn
  obtain ⟨v,hv,hv'⟩ := hq N hN
  constructor
  · rw [h.contrast_sample hu hv hn]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs]
    linarith [(mul_le_mul_of_nonneg_left hv' (abs_nonneg b)).trans (hc b ha)]
  intro z
  have hp (i : ℕ) (hi : i ≤ 1) :
      |b| * ‖iteratedFDeriv ℝ i (h.model.Q N) z‖ ≤ ε/2 := by
    have hi' : (i:ℝ) ≤ 5/2 := by
      have : (i:ℝ) ≤ 1 := by exact_mod_cast hi
      linarith
    have hpow : N^i ≤ N^(5/2:ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN hi'
    exact (mul_le_mul_of_nonneg_left
      ((hd N hN i hi z).trans (mul_le_mul_of_nonneg_left hpow hD'))
      (abs_nonneg b)).trans (he b ha)
  rw [hn]
  constructor
  · rw [Model.sampleCoefficient,medium,show 1 + h.model.r z + b * h.model.Q N z - 1 =
      h.model.r z + b * h.model.Q N z by ring]
    refine (abs_add_le _ _).trans ?_
    have h₀ := hp 0 (by decide)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀
    rw [abs_mul]
    linarith [(hb z).1]
  · rw [Model.coefficient_deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have h₁ := hp 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h₁
    linarith [(hb z).2]

#print axioms base_integrable
#print axioms contrast_sample
#print axioms tiny_slab
end LensData

theorem tiny_samples (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℕ) (h : LensData R P), ∀ᶠ N : ℝ in atTop, ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      ∀ n : Medium, n.n = h.model.sampleCoefficient N b →
      ‖contrast n‖ < ε ∧ ∀ z, |n.n z - 1| ≤ ε ∧ ‖fderiv ℝ n.n z‖ ≤ ε := by
  let η := min ε (1/100)
  have hη : 0 < η := lt_min hε (by norm_num)
  have h₁ : η ≤ ε := min_le_left _ _
  have h₂ : η ≤ 1/100 := min_le_right _ _
  obtain ⟨w,hw,hw',hp⟩ := tiny_lens (frequency R) hη
  obtain ⟨P,hP,u,hu,hs,hb⟩ := hp.exists
  let h : LensData R P := ⟨w,hw,hw',hP,fun z =>
    ⟨(hb z).1.trans (by linarith),(hb z).2.trans (by linarith)⟩⟩
  refine ⟨P,h,h.tiny_slab (u:=u) hε hu (by linarith) ?_⟩
  intro z
  exact ⟨(hb z).1.trans (by linarith),(hb z).2.trans (by linarith)⟩

#print axioms slab_decay
#print axioms tiny_samples
end Helmholtz.Instability.Strip
end

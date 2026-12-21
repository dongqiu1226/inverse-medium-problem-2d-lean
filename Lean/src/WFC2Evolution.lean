import WFC2Smooth

/-! TeX 2490–2510, 2586–2604, C. Use the same angular HS logarithmic
derivative in Evolution and in the generator bound. Endpoint data are on
the original angular product, with the absolute normalization explicit. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (N k : ℝ) (F : DiskOp)

theorem absolute_alpha (hk : 0 < k) :
    ‖alpha k‖ = Real.sqrt (2*π) * k^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg hk.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
    ← Real.sqrt_div (by positivity),← alpha_abs hk,Real.sqrt_sq (norm_nonneg _)]

theorem jets_smooth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ t ∈ U, ∀ j : ℕ, DifferentiableAt ℝ (iteratedDeriv j f) t)
    (n : ℕ) : ContDiffOn ℝ n f U := by
  have hd (j : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin j f U) U := by
    intro t ht
    have he : iteratedDerivWithin j f U =ᶠ[𝓝 t] iteratedDeriv j f := by
      filter_upwards [hU.mem_nhds ht] with x hx using iteratedDerivWithin_of_isOpen hU hx
    exact ((hf t ht j).hasDerivAt.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt
  exact (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU.uniqueDiffOn).mpr
    ⟨fun j _ => (hd j).continuousOn,fun j _ => hd j⟩

set_option maxHeartbeats 1800000 in
theorem disk_evolution (hN : 1 ≤ N) (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ F)
    (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u))
    (f : ℝ → Columns ι (Waves arc))
    (hs : ∀ u ∈ opened N, DifferentiableAt ℝ (scatter M N k⁻¹ F) u ∧
      star (scatter M N k⁻¹ F u) * scatter M N k⁻¹ F u = 1 ∧
      scatter M N k⁻¹ F u * star (scatter M N k⁻¹ F u) = 1 ∧
      includeHS basis (f u) = star (scatter M N k⁻¹ F u) * deriv (scatter M N k⁻¹ F) u ∧
      ∀ j : ℕ, DifferentiableAt ℝ (iteratedDeriv j f) u)
    (A : Forward) (m n : Medium) (a : ℝ) (ha : 0 < a) (ha' : a ≤ (N^3)⁻¹)
    (hm : PlaneReadout M N k F a (A m k)) (hn : PlaneReadout M N k F (-a) (A n k))
    (d : ℕ) : Evolution f d a k (Real.sqrt (2*π)) (mismatch A m n k) := by
  letI : Nontrivial (Waves arc) := by
    refine ⟨incidence k 0,0,fun h => ?_⟩
    have h' := incidence_norm k 0
    rw [h,norm_zero,zero_pow (by norm_num)] at h'
    exact (by positivity : 0 < 2*π).ne h'
  have hsub : Icc (-a) a ⊆ opened N :=
    fun u hu => opened_mem N u hN ((abs_le.mpr hu).trans ha')
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨right,hr⟩ := right_action basis
  refine evolution_of_scattering_lift (S:=scatter M N k⁻¹ F) (V:=matrixHS basis M N k F)
    (ideal basis) right hr ha (Real.sqrt_nonneg _) hk' ?_ ?_ ?_ ?_
  · intro j _ t ht
    exact (jets_smooth (f:=f) (opened_open N)
      (fun u hu => (hs u hu).2.2.2.2) j).contDiffAt ((opened_open N).mem_nhds (hsub ht))
  · intro t ht
    have h := (matrixHS_smooth basis M N k F hk hd hv 1).contDiffAt
      ((opened_open N).mem_nhds (hsub ht))
    refine ⟨h.differentiableAt (by simp),?_⟩
    filter_upwards [(opened_open N).mem_nhds (hsub ht)] with u hu
    exact ⟨matrixHS_eq basis M N k F u,(hs u hu).2.2.1,(hs u hu).2.1⟩
  · intro t ht
    exact ⟨(hs t (hsub ht)).2.2.2.1,contraction (hs t (hsub ht)).2.1⟩
  · rw [measured_difference basis M N k F hk' A m n a (-a) hm hn,absolute_alpha k hk']

#print axioms absolute_alpha
#print axioms jets_smooth
#print axioms disk_evolution
end Cone
end Helmholtz.Instability.P1HS
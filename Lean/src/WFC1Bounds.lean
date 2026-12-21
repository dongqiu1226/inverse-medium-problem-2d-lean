import WFC1Physical
import Helmholtz.P1S6MediumBounds

/-! Section 6.2, TeX 2310–2332. Uniform operator bounds for the two
types of remainder, for fixed spatial patches but moving frequencies.
The readout carries two powers of k and the resolvent contributes one. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem fixed_bound (P : Model ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, ‖waveOp area coordinates P N‖ ≤ C := by
  obtain ⟨C,hC⟩ := P.cc.exists_bound_of_continuous P.sc.continuous
  have h : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C,h,fun N => pointwise_bound _ _ h ?_⟩
  intro y
  change ‖(P.Q N (coordinates y) : ℂ)‖ ≤ C
  unfold Q ripple
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hC _)

theorem uniform_bounds (M : Model ℂ) (bg : M.Background)
    (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2) (P : ℕ → Model ℂ) (r : ℕ) (γ : ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℝ, 1 ≤ k → ∀ F : LocalOp, GPSDirect k⁻¹ F →
      (∀ θ, ‖(testing k⁻¹ γ (total M F k⁻¹ θ)).restrictScalars ℝ‖ ≤ C*k^3) ∧
      ∀ N i, i < 2^r → ‖(multipliers N P i).comp ((R M F).restrictScalars ℝ)‖ ≤ C*k^3 := by
  choose D hD hP using fun i => fixed_bound (P i)
  let A := ∑ i ∈ Finset.range (2^r), D i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => hD i)
  let d := Real.sqrt (area.real univ)
  let V := baseOp area coordinates M
  let T := d + 93*‖V‖*d
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have ht : 0 ≤ T := by unfold T;positivity
  let C := 1 + ‖γ‖*T + A*93
  have hc : 1 ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨C,hc,?_⟩
  intro k hk F hg
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hr := (background_eq M bg hb (inv_pos.mpr hk') (inv_le_one_of_one_le₀ hk) hg).2
  rw [inv_inv] at hr
  constructor
  · intro θ
    let u := beam (k⁻¹)⁻¹ θ
    have he : ‖u‖ = d := by
      rw [show d = _ from congrArg Real.sqrt (beam_energy (k⁻¹)⁻¹ θ).symm,
        Real.sqrt_sq (norm_nonneg _)]
    have hv := V.le_opNorm u
    rw [he] at hv
    have hx := ((R M F).le_opNorm (V u)).trans
      (mul_le_mul hr hv (norm_nonneg _) (by positivity))
    have hw : ‖total M F k⁻¹ θ‖ ≤ T*k := by
      refine (norm_add_le u (R M F (V u))).trans ?_
      rw [he]
      exact (add_le_add (le_mul_of_one_le_right hd hk) hx).trans_eq (by unfold T;ring)
    have hstar (y : Waves area) : ‖star y‖ = ‖y‖ := by
      rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_star y),eLpNorm_star]
    rw [norm_restrictScalars,testing,norm_smul,norm_smul,innerSL_apply_norm,hstar,
      inv_pow,inv_inv,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ k^2*(‖γ‖*(T*k)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) (sq_nonneg _)
      _ = ‖γ‖*T*k^3 := by ring
      _ ≤ C*k^3 := mul_le_mul_of_nonneg_right
        (le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity)
  intro N i hi
  refine (opNorm_comp_le _ _).trans ?_
  rw [multipliers,norm_restrictScalars,norm_restrictScalars]
  have hA' : D i ≤ A := Finset.single_le_sum (f:=D) (fun j _ => hD j) (Finset.mem_range.mpr hi)
  calc
    _ ≤ A*(93*k) := mul_le_mul ((hP i N).trans hA') hr (norm_nonneg _) hA
    _ = (A*93)*k := by ring
    _ ≤ C*k^3 := mul_le_mul (le_add_of_nonneg_left (by positivity))
      (le_self_pow₀ hk (by decide)) hk'.le (zero_le_one.trans hc)

#print axioms fixed_bound
#print axioms uniform_bounds
end Helmholtz.Instability.P1HS.Cone.WFC1


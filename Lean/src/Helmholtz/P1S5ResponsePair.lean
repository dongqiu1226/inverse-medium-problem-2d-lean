import Helmholtz.P1S5ShortDifferences
import Helmholtz.P1S5NormMoment

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
The nonnegative difference multipliers act on L². A weak equation
tested against a small translate yields the directional moment by
applying positivity to the difference of the two states.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness MeasureTheory Filter
set_option maxHeartbeats 1100000

def mass (u : State) (ξ : Plane) := ‖u ξ‖^2

def mult (n : ℕ) (j : Fin 2) (t : ℝ) (ξ : Plane) := wave (t*ξ j)^(n+2)

variable (n : ℕ) (j : Fin 2) (t : ℝ) (u v : State)

theorem mass_density : Density (mass u) :=
  ⟨fun _ => sq_nonneg _,(Lp.stronglyMeasurable u).measurable.norm.pow_const _,
    (Lp.memLp u).norm.integrable_sq⟩

theorem mult_nn (ξ : Plane) : 0 ≤ mult n j t ξ := pow_nonneg (wave_nonneg _) _

theorem mult_bound (ξ : Plane) : mult n j t ξ ≤ 2^(n+2) :=
  pow_le_pow_left₀ (wave_nonneg _) (wave_bound _) _

theorem mult_cont : Continuous (mult n j t) := by
  have hc := wave_continuous
  unfold mult
  fun_prop

theorem mult_mem : MemLp (fun ξ => mult n j t ξ • u ξ) 2 volume := by
  refine ((Lp.memLp u).const_smul ((2:ℝ)^(n+2))).of_le
    ((mult_cont n j t).aestronglyMeasurable.smul (Lp.stronglyMeasurable u).aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mult_nn _ _ _ _),
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mult_bound _ _ _ _) (norm_nonneg _)

def probe : State := (mult_mem n j t u).toLp _

theorem probe_ae : ∀ᵐ ξ ∂volume, probe n j t u ξ = mult n j t ξ • u ξ :=
  (mult_mem n j t u).coeFn_toLp

theorem response_pair :
    inner ℝ u (probe n j t u) = response n j (mass u) t := by
  rw [L2.inner_def,response]
  apply integral_congr_ae
  filter_upwards [probe_ae n j t u] with ξ hξ
  rw [hξ,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rfl

theorem probe_symm :
    inner ℝ u (probe n j t v) = inner ℝ v (probe n j t u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_ae n j t u,probe_ae n j t v] with ξ hu hv
  rw [hu,hv,real_inner_smul_right,real_inner_smul_right,real_inner_comm]

theorem probe_sub : probe n j t (u-v) = probe n j t u - probe n j t v := by
  apply Lp.ext
  filter_upwards [probe_ae n j t u,probe_ae n j t v,probe_ae n j t (u-v),Lp.coeFn_sub u v,
    Lp.coeFn_sub (probe n j t u) (probe n j t v)] with ξ hu hv he hs ht
  rw [he,hs,ht,Pi.sub_apply,Pi.sub_apply,hu,hv,smul_sub]

theorem probe_cont : Continuous (probe n j t) := by
  apply LipschitzWith.continuous (K:=⟨2^(n+2),by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm,← probe_sub]
  change ‖probe n j t (a-b)‖ ≤ (2:ℝ)^(n+2) * ‖a-b‖
  refine le_trans (b:=‖((2:ℝ)^(n+2)) • (a-b)‖) (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [probe_ae n j t (a-b),Lp.coeFn_smul ((2:ℝ)^(n+2)) (a-b)] with ξ hξ hx
    rw [hξ,hx,Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mult_nn _ _ _ _),
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mult_bound _ _ _ _) (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem tested_response (h : inner ℝ (u-v) (probe n j t u) = 0) :
    response n j (mass u) t ≤ response n j (mass v) t := by
  have hp := (mass_density (u-v)).response_pos n j t
  rw [← response_pair,probe_sub,inner_sub_right,h,inner_sub_left,probe_symm n j t u v] at hp
  rw [inner_sub_left] at h
  rw [← response_pair,← response_pair]
  linarith

theorem tested_moment {δ : ℝ} (hδ : 0 < δ) (hm : Moment n j (mass v))
    (h : ∀ t, |t| ≤ δ → inner ℝ (u-v) (probe n j t u) = 0) : Moment n j (mass u) :=
  short_moment (mass_density u) (mass_density v) hδ hm
    (fun t ht => tested_response n j t u v (h t ht))

#print axioms mass_density
#print axioms mult_nn
#print axioms mult_bound
#print axioms mult_cont
#print axioms mult_mem
#print axioms probe_ae
#print axioms response_pair
#print axioms probe_symm
#print axioms probe_sub
#print axioms probe_cont
#print axioms tested_response
#print axioms tested_moment
end Helmholtz.P1S5Gain
end

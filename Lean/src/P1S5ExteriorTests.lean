import RayWeakRecovery

/-!
Class C, Lemma 5.5, source/main.tex 1667–1678.
Construct the low-frequency representatives of physical Schwartz tests.
The exterior annihilator is treated as a *real* subspace.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Set MeasureTheory FourierTransform Metric
open scoped SchwartzMap ContDiff
set_option maxHeartbeats 1100000

def exteriorSpace : Submodule ℝ State where
  carrier := exteriorTests ∩ Set.range low.op
  zero_mem' := ⟨fun _ _ => inner_zero_right _,0,map_zero _⟩
  add_mem' := by
    rintro f g ⟨hf,a,ha⟩ ⟨hg,b,hb⟩
    refine ⟨fun v hv => ?_,a+b,by rw [map_add,ha,hb]⟩
    rw [inner_add_right,hf v hv,hg v hv,zero_add]
  smul_mem' := by
    rintro t f ⟨hf,a,ha⟩
    refine ⟨fun v hv => ?_,t • a,by rw [map_smul,ha]⟩
    rw [real_inner_smul_right,hf v hv,mul_zero]

theorem schwartz_weight (u : 𝓢(Plane,ℂ)) :
    MemLp (fun ξ => weight ξ • u ξ) 2 volume := by
  obtain ⟨C,_,hC⟩ := u.decay 0 0
  have hc := weight_continuous.smul u.continuous
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi : Integrable (fun ξ => ‖ξ‖^2 * ‖u ξ‖^2) := by
    refine ((u.integrable_pow_mul volume 2).mul_const C).mono'
      ((continuous_norm.pow 2).mul (u.continuous.norm.pow 2)).aestronglyMeasurable ?_
    filter_upwards with ξ
    have h : ‖u ξ‖ ≤ C := by simpa using hC ξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact (by rw [pow_two ‖u ξ‖,← mul_assoc]
              exact mul_le_mul_of_nonneg_left h (by positivity))
  refine (((u.memLp 2 volume).norm.integrable_sq).add
    (hi.const_mul ((2*Real.pi)^2))).congr ?_
  filter_upwards with ξ
  change ‖u ξ‖^2 + (2*Real.pi)^2*(‖ξ‖^2 * ‖u ξ‖^2) = ‖weight ξ • u ξ‖^2
  rw [norm_smul,mul_pow ‖weight ξ‖,Real.norm_eq_abs,sq_abs,weight,
    Real.sq_sqrt (by positivity : 0 ≤ 1+(2*Real.pi*‖ξ‖)^2)]
  ring

theorem schwartz_in_range (u : 𝓢(Plane,ℂ)) : u.toLp 2 volume ∈ Set.range low.op := by
  let f := fun ξ => weight ξ • u ξ
  let v := (schwartz_weight u).toLp f
  refine ⟨v,?_⟩
  apply Lp.ext
  filter_upwards [low.op_ae v,(schwartz_weight u).coeFn_toLp,u.coeFn_toLp 2] with ξ hh hv hu
  have hp : weight ξ ≠ 0 := (zero_lt_one.trans_le (weight_one ξ)).ne'
  change low.op v ξ = u.toLp 2 volume ξ
  rw [hh,hu]
  change (weight ξ)⁻¹ • ((schwartz_weight u).toLp f) ξ = _
  rw [hv,inv_smul_smul₀ hp]

def testWave (f : Plane → ℝ) (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z : ℂ) : 𝓢(Plane,ℂ) :=
  let u := fun x => (f x : ℂ) * z
  have h₁ : HasCompactSupport u := (hc.comp_left (g := Complex.ofRealCLM) rfl).mul_right
  have h₂ : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.comp hd).mul contDiff_const
  h₁.toSchwartzMap h₂

theorem exterior_wave {u : 𝓢(Plane,ℂ)}
    (he : ∀ x ∈ ball (0:Plane) 1, (u x).re = 0) :
    (𝓕 (u.toLp 2 volume : State)) ∈ exteriorSpace := by
  refine ⟨?_,?_⟩
  · intro v hv
    rw [freq,real_plancherel,L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v,hv,u.coeFn_toLp 2] with x hx hs hu
    change (Complex.ofRealCLM.compLp v : State) x = (v x : ℂ) at hx
    rw [hx,hu,real_complex_pair,Pi.zero_apply]
    rcases lt_or_ge ‖x‖ 1 with h|h
    · rw [he x (mem_ball_zero_iff.mpr h),mul_zero]
    rw [hs h,zero_mul]
  rw [SchwartzMap.toLp_fourier_eq]
  exact schwartz_in_range _

#print axioms schwartz_weight
#print axioms schwartz_in_range
#print axioms exterior_wave
end Helmholtz.Interfaces.RayCompactness
end

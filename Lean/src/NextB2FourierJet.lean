import NextB2Limit

/-! The actual Fourier derivative, proved by dominated convergence
of bounded line differences. No formal differentiation through a
non-smooth choice of endpoint representative is used. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open Helmholtz.P1S5Kernel (direction dir_norm shift_fourier phase_limit factor)
open Helmholtz.P1S5Riesz (phase phase_norm)
open MeasureTheory Filter Set Metric FourierTransform
open scoped Topology Real
set_option maxHeartbeats 2600000

variable {s : Survey} {a : Medium} {w : Phase} {k : Coefficients} {A L : ℝ}
  {e : EndpointE s A}

theorem difference_hat {f : Plane → ℝ} (hi : Integrable (fun x => (f x:ℂ)))
    (j : Fin 2) (n : ℕ) (ξ : Plane) :
    𝓕 (fun x => (difference f j n x:ℂ)) ξ =
      slope (P1S5Kernel.phase j ξ) 0 (step n) * 𝓕 (fun x => (f x:ℂ)) ξ := by
  let u := fun x => (f x:ℂ)
  let t := step n
  have hs := hi.comp_add_right (t • direction j)
  have h₁ := (Real.fourierIntegral_convergent_iff ξ).mpr hs
  have h₂ := (Real.fourierIntegral_convergent_iff ξ).mpr hi
  have he : (fun x => (difference f j n x:ℂ)) =
      fun x => (t⁻¹:ℝ) • (u (x+t • direction j) - u x) := by
    funext x
    simp [difference,line,u,t,Complex.real_smul]
  rw [he,Real.fourier_eq]
  simp only [smul_comm _ (t⁻¹:ℝ)]
  rw [integral_smul]
  simp only [smul_sub]
  rw [integral_sub h₁ h₂]
  change t⁻¹ • (𝓕 (fun x => u (x+t • direction j)) ξ - 𝓕 u ξ) = _
  rw [shift_fourier,slope_def_module,sub_zero,
    show P1S5Kernel.phase j ξ 0 = 1 by simp [P1S5Kernel.phase],
    smul_mul_assoc,sub_mul,one_mul] <;> rfl

theorem difference_out (e : EndpointE s A) (w : Phase) (j : Fin 2)
    (n : ℕ) {x : Plane} (hx : radiusMid s+1 < ‖x‖) :
    difference (spatial s a e w) j n x = 0 := by
  have hn : ‖step n • direction j‖ ≤ 1 := by
    rw [norm_smul,dir_norm,mul_one,Real.norm_of_nonneg (step_pos _).le]
    exact step_le _
  have hy : radiusMid s ≤ ‖line j x (step n)‖ := by
    have hh := norm_sub_le (x+step n • direction j) (step n • direction j)
    rw [add_sub_cancel_right] at hh
    unfold line
    linarith
  have h₀ : radiusMid s ≤ ‖x‖ := by linarith
  simp [difference,spatial,trace,weightOut,cut_zero hy,cut_zero h₀]

theorem fourier_jet (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hM : Motion s a e k)
    (hk : ∀ j i, Amplitude (k j i) L)
    (hw : firstRegular w) (ht : periodic2 w (period s.b))
    (hi : Integrable (rawBack s a (e.read w))) (j : Fin 2) :
    𝓕 (jetField s a e k w j) = dSymbolE j*𝓕 (rawBack s a (e.read w)) := by
  funext ξ
  let f := spatial s a e w
  let H := fun n x => phase x ξ * (difference f j n x:ℂ)
  let G := fun x => phase x ξ * jetField s a e k w j x
  have hf : Measurable f := spatial_meas h e hw.1
  have hm (n : ℕ) : AEStronglyMeasurable (H n) volume := by
    have hp : Continuous (fun x => phase x ξ) := by unfold phase;fun_prop
    have hd : Continuous (fun x => line j x (step n)) := by unfold line;fun_prop
    exact (hp.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((hf.comp hd.measurable).sub hf)))).aestronglyMeasurable
  obtain ⟨N,hn,hb⟩ := density_bound e hk hw ht
  have hl := angular_limit h hM hw ht hn hb j
  let K := closedBall (0:Plane) (radiusMid s+1)
  let major := K.indicator (fun _ => circle.real univ*N)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi' : Integrable major :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hb' (n : ℕ) : ∀ᵐ x ∂volume, ‖H n x‖ ≤ major x := by
    filter_upwards with x
    unfold H major
    rw [norm_mul,phase_norm,one_mul,Complex.norm_real]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hl x).1 n
    have ht' : radiusMid s+1 < ‖x‖ := by simpa [K,mem_closedBall] using hx
    rw [indicator_of_notMem hx]
    unfold f
    rw [difference_out e w j n ht',norm_zero]
  have hlim : Tendsto (fun n => ∫ x, H n x) atTop (𝓝 (∫ x, G x)) := by
    refine tendsto_integral_of_dominated_convergence major hm hi' hb' ?_
    filter_upwards [jet_row h e hk hw ht j] with x hx
    have hw' : jetField s a e k w j x = ((∫ θ, row s a e k w j x θ ∂circle:ℝ):ℂ) :=
      Complex.ext hx (jet_real _ _ _ _ _ _ _)
    unfold G
    rw [hw']
    exact ((Complex.continuous_ofReal.tendsto _).comp (hl x).2).const_mul _
  have he := spatial_ae h e hw.1
  have hid (n) : (∫ x, H n x) =
      slope (P1S5Kernel.phase j ξ) 0 (step n)*𝓕 (rawBack s a (e.read w)) ξ := by
    rw [← Real.fourier_congr_ae he,← difference_hat (hi.congr he.symm),Real.fourier_eq'] <;> rfl
  have hu := ((phase_limit j ξ).comp step_limit).mul_const (𝓕 (rawBack s a (e.read w)) ξ)
  have hh := tendsto_nhds_unique hlim (hu.congr (fun n => (hid n).symm))
  rw [Pi.mul_apply,dSymbolE,mul_comm Complex.I,Real.fourier_eq']
  exact hh

end Helmholtz.Simple.Upper.HalfOrder
end

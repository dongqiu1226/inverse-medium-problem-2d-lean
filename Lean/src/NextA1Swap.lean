import NextA1Product

/-!
At fixed positive h the product of the spatial and rescaled temporal
supports is compact. This licenses Fubini for arbitrary L² input.
The bound for the swapped integral keeps the exact rescaled L¹
mass of the time cutoff.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Actual (ContinuousThree continuous_cut SupportedAt)
open Helmholtz.P1ShortJoin (Term integrated)
open Helmholtz.P1S4Short (cut)

variable {h D T : ℝ} {ω : ℝ → ℂ} {u v U V : Term}

theorem rectangular {K : Set Plane} {I : Set ℝ}
    (hk : IsCompact K) (hi : IsCompact I)
    {G : Plane × ℝ → ℂ} (hg : Continuous G) (hz : ∀ z ∉ K ×ˢ I, G z = 0)
    (f : Signal) :
    Integrable (fun z : Plane × ℝ => G z * f z.1) (volume.prod volume) := by
  classical
  have hb : HasCompactSupport G := HasCompactSupport.intro (hk.prod hi) hz
  obtain ⟨z,hz'⟩ := hg.norm.exists_forall_ge_of_hasCompactSupport hb.norm
  have h₁ : Integrable (K.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hk.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hk)
  have h₂ : Integrable (I.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hi.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hi)
  have h₃ := (Lp.memLp f).norm.integrable_sq.add h₁
  have hm : AEStronglyMeasurable (fun p : Plane × ℝ => G p * f p.1) (volume.prod volume) := (hg.stronglyMeasurable.mul
    ((Lp.stronglyMeasurable f).comp_measurable measurable_fst)).aestronglyMeasurable
  refine ((h₃.const_mul ‖G z‖).mul_prod h₂).mono' hm ?_
  filter_upwards with p
  simp only [Pi.add_apply]
  by_cases hp : p ∈ K ×ˢ I
  · simp only [indicator_of_mem hp.1,indicator_of_mem hp.2,mul_one,norm_mul]
    refine mul_le_mul (hz' p) ?_ (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖f p.1‖-1)]
  rw [hz p hp,zero_mul,norm_zero]
  by_cases hy : p.1 ∈ K
  · simp [Set.indicator_of_notMem (show p.2 ∉ I from fun ht => hp ⟨hy,ht⟩)]
  rw [indicator_of_notMem hy,add_zero]
  by_cases ht : p.2 ∈ I
  · rw [indicator_of_mem ht]
    positivity
  rw [indicator_of_notMem ht,mul_zero]

theorem cut_swap (hh : 0 < h) (hu : ContinuousThree (u h)) (hv : ContinuousThree (v h))
    (hs : SupportedAt u h) (hc : Continuous ω) (hk : HasCompactSupport ω)
    (x : Plane) (f : Signal) :
    Integrable (fun t => ω (h*t) * ∫ y, u h x y t * v h x y t * f y) ∧
    (∫ y, integrated (Helmholtz.P1S4Short.cut ω u v) h (x,y) * f y) =
      ((h⁻¹^2:ℝ):ℂ) * ∫ t, ω (h*t) * ∫ y, u h x y t * v h x y t * f y := by
  obtain ⟨S,hS,hz⟩ := hs
  let G := fun z : Plane × ℝ => Helmholtz.P1S4Short.cut ω u v h x z.1 z.2
  have hg : Continuous G := (continuous_cut hu hv hc).comp
    (show Continuous (fun z : Plane × ℝ => ((x,z.1),z.2)) by fun_prop)
  let I := (fun t => h⁻¹*t) '' tsupport ω
  have hi : IsCompact I := hk.isCompact.image (continuous_const.mul continuous_id)
  have hz' (z : Plane × ℝ) (hn : z ∉ (Prod.snd '' S) ×ˢ I) : G z = 0 := by
    by_cases ht : ω (h*z.2) = 0
    · simp [G,Helmholtz.P1S4Short.cut,ht]
    have hs' : (x,z.1) ∉ S := fun hy => hn
      ⟨⟨(x,z.1),hy,rfl⟩,⟨h*z.2,subset_tsupport _ ht,inv_mul_cancel_left₀ hh.ne' _⟩⟩
    simp [G,Helmholtz.P1S4Short.cut,hz _ hs']
  let F := fun y t => G (y,t)*f y
  have hF : Integrable (Function.uncurry F) (volume.prod volume) :=
    rectangular (hS.image continuous_snd) hi hg hz' f
  have he (t : ℝ) : ω (h*t) * (∫ y, u h x y t * v h x y t * f y) = ∫ y, F y t := by
    rw [← integral_const_mul]
    simp only [F,G,Helmholtz.P1S4Short.cut,mul_assoc]
  simp_rw [he]
  refine ⟨hF.integral_prod_right,?_⟩
  rw [← integral_integral_swap hF,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [integrated,mul_assoc,← integral_mul_const]

theorem time_loss (hh : 0 < h) (hd : 0 ≤ D) (hc : Continuous ω) (hk : HasCompactSupport ω)
    {F : ℝ → ℂ} (k : ℕ)
    (hb : ∀ t, ω (h*t) ≠ 0 → ‖F t‖ ≤ D*h^(k+3)) :
    ‖((h⁻¹^2:ℝ):ℂ) * ∫ t, ω (h*t) * F t‖ ≤ (∫ t, ‖ω t‖)*D*h^k := by
  have hi : Integrable (fun t => ‖ω (h*t)‖) := by
    simpa only [smul_eq_mul] using
      ((hc.norm.integrable_of_hasCompactSupport hk.norm).comp_smul hh.ne')
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (hi.mul_const (D*h^(k+3))) ?_) (sq_nonneg h⁻¹)).trans_eq ?_
  · filter_upwards with t
    rw [norm_mul]
    by_cases ht : ω (h*t) = 0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  rw [integral_mul_const,Measure.integral_comp_mul_left (fun t => ‖ω t‖) h,
    abs_of_pos (inv_pos.mpr hh),smul_eq_mul,pow_add]
  field_simp
  <;> ring

end Helmholtz.Nontrapping.ShellGain.Early
end

import ScScaledDerivatives

/-!
Lemma 4.2, lines 893–896, and the time integral in line 911.
Select jointly continuous representatives rather than unrelated
almost-everywhere versions for each t. The Bessel row is weakly
continuous and has constant norm, hence is norm continuous.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


variable {J : Op} {h : ℝ} {m : ℕ} {q : Plane → Signal}

theorem inverse_continuous {v : Plane → ℂ} (hv : Integrable v) :
    Continuous (inverseIntegral v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun y ↦ ∫ ξ, posPhase y ξ * v ξ) (𝓝 x)
    (𝓝 (∫ ξ, posPhase x ξ * v ξ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ ‖v ξ‖) ?_ ?_ hv.norm ?_
  · filter_upwards with y
    exact (phase_cont _).aestronglyMeasurable.mul hv.aestronglyMeasurable
  · filter_upwards with y
    filter_upwards with ξ
    rw [norm_mul,phase_unit,one_mul]
  · filter_upwards with ξ
    have hc : Continuous (fun y ↦ posPhase y ξ * v ξ) := by unfold posPhase; fun_prop
    exact hc.continuousAt

theorem point_norm_eq
    (hq : ∀ x, (fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x)
    (x y : Plane) : ‖q x‖ = ‖q y‖ := by
  have he : ∀ᵐ ξ ∂(volume : Measure Plane), ‖physical (q x) ξ‖ = ‖physical (q y) ξ‖ := by
    filter_upwards [hq x,hq y] with ξ hx hy
    rw [hx,hy]
    simp only [sourceSymbol,norm_mul,Complex.norm_conj,phase_unit]
  rw [← physical.norm_map (q x),← physical.norm_map (q y)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))

theorem point_continuous
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hq : ∀ x, (fun ξ ↦ physical (q x) ξ) =ᵐ[volume] sourceSymbol h m (fun _ ↦ 1) x) :
    Continuous q := by
  have hweak (f : Signal) : Continuous (fun x ↦ inner ℂ (q x) f) := by
    simp_rw [point_evaluation hj hq]
    exact inverse_continuous (bessel_integrable hj hq f)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs : Continuous (fun y ↦ ‖q y - q x‖^2) := by
    have he : (fun y ↦ ‖q y - q x‖^2) =
        fun y ↦ 2*‖q x‖^2 - 2*(inner ℂ (q y) (q x)).re := by
      funext y
      have hsq : ‖q y - q x‖^2 =
          ‖q y‖^2 - 2*(inner ℂ (q y) (q x)).re + ‖q x‖^2 :=
        @norm_sub_sq ℂ _ _ _ _ (q y) (q x)
      rw [hsq,point_norm_eq hq y x]
      ring
    rw [he]
    exact continuous_const.sub
      (continuous_const.mul (Complex.continuous_re.comp (hweak (q x))))
  have ht : Continuous (fun y => Real.sqrt (‖q y - q x‖^2)) := Real.continuous_sqrt.comp hs
  have hm : Tendsto (fun y ↦ dist (q y) (q x)) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero,dist_eq_norm] using ht.tendsto x
  exact tendsto_iff_dist_tendsto_zero.mpr hm


theorem joint_strong {X : Type*} [TopologicalSpace X] {S : ℝ → Op} {D : ℝ}
    (hb : ∀ t, ‖S t‖ ≤ D) (hc : ∀ u, Continuous (fun t ↦ S t u))
    {a : X → ℝ} {g : X → Signal} (ha : Continuous a) (hg : Continuous g) :
    Continuous (fun z ↦ S (a z) (g z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hx : Tendsto (fun y ↦ D*‖g y-g z‖) (𝓝 z) (𝓝 0) := by
    have hf : Continuous (fun y ↦ D*‖g y-g z‖) := by fun_prop
    simpa using hf.tendsto z
  have ht := ((hc (g z)).comp ha).tendsto z
  have hs : Tendsto (fun y ↦ S (a y) (g y-g z)) (𝓝 z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ energy_op_bound (hb _) _) hx
  simpa only [Function.comp_apply,map_sub,sub_add_cancel,zero_add] using! hs.add ht

theorem kernel_continuity {S : ℝ → Op} {D : ℝ}
    (hS : ∀ t, ‖S t‖ ≤ D) (hc : ∀ u, Continuous (fun t ↦ S t u))
    (L R J : Op) (hq : Continuous q) :
    Continuous (fun p : ℝ × Plane × Plane ↦ weightedKernel J
      (L.comp ((S p.1).comp R)) q p.2.1 p.2.2) := by
  have ha : Continuous (fun p : ℝ × Plane × Plane ↦ J (q p.2.1)) :=
    J.continuous.comp (hq.comp (continuous_fst.comp continuous_snd))
  have hb : Continuous (fun p : ℝ × Plane × Plane ↦ R (J (q p.2.2))) :=
    R.continuous.comp (J.continuous.comp (hq.comp (continuous_snd.comp continuous_snd)))
  exact ha.inner (L.continuous.comp (joint_strong hS hc continuous_fst hb))

#print axioms inverse_continuous
#print axioms point_norm_eq
#print axioms point_continuous
#print axioms joint_strong
#print axioms kernel_continuity

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

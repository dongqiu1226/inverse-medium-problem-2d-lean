import CnAnchor

/-!
Appendix A, lines 2782–2799. A dyadic version of the iteration. Integration in time only uses continuity up to the initial time. Dissipation need only be defined at interior times.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

def totalMass (T : ℝ) (f : ℝ → ℝ) (t : ℝ) := prim (f ∘ pin T) t
def moment (T : ℝ) (f : ℝ → ℝ) := 1+totalMass T f T

variable {f g : ℝ → ℝ} {T L t A B : ℝ}

theorem continuous_mass (hT : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T)) :
    Continuous (totalMass T f) := prim_cont (hc.comp_continuous (pin_cont _) (pin_mem hT))

theorem mass_at (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivAt (totalMass T f) (f t) t := by
  have h₀ := ht.1.trans ht.2
  have hd := prim_deriv (hc.comp_continuous (pin_cont _) (pin_mem h₀)) t
  simpa only [Function.comp_apply,pin_identity ht] using! hd

theorem mass_interval (f : ℝ → ℝ) (hT : 0 ≤ T) :
    totalMass T f T = ∫ s in (0:ℝ)..T, f s := by
  unfold totalMass prim
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  intro s hs
  rw [Function.comp_apply,pin_identity hs]

theorem mass_zero (T : ℝ) (f : ℝ → ℝ) : totalMass T f 0 = 0 := by
  simp [totalMass,prim]

theorem growth (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ 0 ≤ v) : f 0 ≤ f t := by
  have hm : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_,ha,_⟩ := hd s hs
      exact ha.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨_,ha,hb⟩ := hd s hs
      rwa [ha.deriv]
  exact hm ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1

theorem moment_one (hc : ContinuousOn f (Icc 0 T)) (hT : 0 ≤ T)
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s) : 1 ≤ moment T f := by
  rw [moment,mass_interval _ hT]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT hn)

theorem mass_before (hc : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hn : ∀ s ∈ Icc 0 T, 0 ≤ f s) : totalMass T f t ≤ totalMass T f T := by
  have hT := ht.1.trans ht.2
  have hm : MonotoneOn (totalMass T f) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_mass hT hc).continuousOn
    · intro s hs
      exact (mass_at hc (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(mass_at hc (interior_subset hs)).deriv]
      exact hn _ (interior_subset hs)
  exact hm ht ⟨hT,le_rfl⟩ ht.2

theorem integral_gain (ht : t ∈ Icc 0 T) (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧ v ≤ L*(1+f s)) :
    f t ≤ f 0 + L*(t+totalMass T f t) := by
  have hT := ht.1.trans ht.2
  let G := fun s ↦ L*(s+totalMass T f s)-f s
  have hg : ContinuousOn G (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_id.add
      (continuous_mass hT hc).continuousOn)).sub hc
  have he : G 0 ≤ G t := by
    apply growth hg ht
    intro s hs
    obtain ⟨v,hv,hu⟩ := hd _ hs
    exact ⟨_,(((hasDerivAt_id' s).add
      (mass_at hc (Ioo_subset_Icc_self hs))).const_mul L).sub hv,sub_nonneg.mpr hu⟩
  unfold G at he
  rw [mass_zero] at he
  linarith

theorem differential_gain (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, ∃ v, HasDerivAt f v s ∧
      g s + B*v ≤ B*(1+L)*(1+f s)) :
    totalMass T g T + B*f T ≤ B*((1+L)*(T+totalMass T f T)+f 0) := by
  let G := fun s ↦ B*(1+L)*(s+totalMass T f s)-totalMass T g s-B*f s
  have hh : ContinuousOn G (Icc 0 T) :=
    ((continuousOn_const.mul (continuousOn_id.add (continuous_mass hT hc).continuousOn)).sub
      (continuous_mass hT hg).continuousOn).sub (continuousOn_const.mul hc)
  have he : G 0 ≤ G T := by
    apply growth hh ⟨hT,le_rfl⟩
    intro s hs
    obtain ⟨v,hv,hu⟩ := hd _ hs
    have hi := Ioo_subset_Icc_self hs
    exact ⟨_,((((hasDerivAt_id' s).add (mass_at hc hi)).const_mul (B*(1+L))).sub
      (mass_at hg hi)).sub (hv.const_mul B),by linarith only [hu]⟩
  unfold G at he
  rw [mass_zero,mass_zero] at he
  linarith only [he]

#print axioms continuous_mass
#print axioms mass_at
#print axioms mass_interval
#print axioms mass_zero
#print axioms growth
#print axioms moment_one
#print axioms mass_before
#print axioms integral_gain
#print axioms differential_gain

end Helmholtz.Concentration.Shortening.Rounding.Moser
end

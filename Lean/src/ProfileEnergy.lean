import ConcentratedProfiles

/-!
Appendix B.1 (starting at line 2844), applied to the concentrated
profiles of §5. Classification C. The dilation acts in the second
coordinate only. The plane measure and both one-dimensional measures
are Lebesgue volume.
-/

noncomputable section
namespace Helmholtz.Concentration.Lines
open MeasureTheory Set
open scoped Topology ContDiff

namespace ProfileEnergy

/-- Reading off the two coordinates avoids treating the Euclidean
norm as a product norm. Only the underlying volume is transported. -/
theorem coordinates :
    ∃ m : ℝ × ℝ → Plane, MeasurePreserving m (volume.prod volume) volume ∧
      ∀ p, m p = (!₂[p.1,p.2] : Plane) := by
  refine ⟨_, (PiLp.volume_preserving_toLp (Fin 2)).comp
    (volume_preserving_finTwoArrow ℝ).symm, ?_⟩
  intro p
  ext j
  fin_cases j <;> rfl

theorem plane_integral {f : Plane → ℝ} (hi : Integrable f volume) :
    (∫ z : Plane, f z) = ∫ x : ℝ, ∫ y : ℝ, f (!₂[x,y] : Plane) := by
  obtain ⟨m,hm,he⟩ := coordinates
  have hm' : AEStronglyMeasurable f (Measure.map m (volume.prod volume)) := by
    rw [hm.map_eq]
    exact hi.aestronglyMeasurable
  calc
    _ = ∫ z, f z ∂Measure.map m (volume.prod volume) := by rw [hm.map_eq]
    _ = ∫ p, (f ∘ m) p ∂(volume.prod volume) :=
      integral_map hm.measurable.aemeasurable hm'
    _ = ∫ x : ℝ, ∫ y : ℝ, (f ∘ m) (x,y) :=
      integral_prod _ (hm.integrable_comp_of_integrable hi)
    _ = _ := by simp only [Function.comp_apply,he]

theorem square_support {q : Plane → ℝ} (hs : HasCompactSupport q) :
    HasCompactSupport (fun z => (q z)^2) := by
  have he : Function.support (fun z => (q z)^2) = Function.support q := by
    ext z
    change (q z)^2 ≠ 0 ↔ q z ≠ 0
    exact ⟨fun h hz => h (by simp [hz]),fun h => pow_ne_zero 2 h⟩
  change IsCompact (closure (Function.support (fun z => (q z)^2)))
  rw [he]
  exact hs

theorem square_integrable {q : Plane → ℝ} (hq : Continuous q) (hs : HasCompactSupport q) :
    Integrable (fun z => (q z)^2) volume :=
  (hq.pow 2).integrable_of_hasCompactSupport (square_support hs)

theorem profile_continuous {q : Plane → ℝ} (hq : Continuous q) (N a : ℝ) :
    Continuous (profile q N a) := by
  have hv : Continuous (verticalMap N) := by
    unfold verticalMap Moments.point
    fun_prop
  exact continuous_const.mul (hq.comp hv)

/-- The factor N⁻¹ occurs once, since the horizontal variable is fixed. -/
theorem vertical_integral (f : ℝ → ℝ) {N : ℝ} (hN : 0 < N) :
    (∫ y : ℝ, f (N*y)) = N⁻¹ * ∫ y : ℝ, f y := by
  simpa [smul_eq_mul,Real.norm_eq_abs,abs_of_pos hN,abs_of_pos (inv_pos.mpr hN)] using
    Measure.integral_comp_smul volume f N

theorem fiber (q : Plane → ℝ) {N : ℝ} (hN : 0 < N) (a x : ℝ) :
    (∫ y : ℝ, (profile q N a (!₂[x,y] : Plane))^2) =
       (a^2/N) * ∫ y : ℝ, (q (!₂[x,y] : Plane))^2 := by
  let k := fun y : ℝ => (q (!₂[x,y] : Plane))^2
  calc
    _ = ∫ y : ℝ, a^2 * k (N*y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp [profile,verticalMap,Moments.point_eq,k,mul_pow]
    _ = a^2 * (N⁻¹ * ∫ y : ℝ, k y) := by rw [integral_const_mul,vertical_integral k hN]
    _ = _ := by rw [div_eq_mul_inv,mul_assoc] <;> rfl

end ProfileEnergy

/-- A continuous nonzero compactly supported witness has strictly positive
square integral. No positive energy hypothesis is introduced. -/
theorem profile_base_energy_pos {q : Plane → ℝ} (hn : q ≠ 0)
    (hq : Continuous q) (hs : HasCompactSupport q) :
    0 < ∫ z : Plane, (q z)^2 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  change q z ≠ 0 at hz
  exact (hq.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (ProfileEnergy.square_support hs) (fun w => sq_nonneg (q w)) (pow_ne_zero 2 hz)

/-- Exact square energy of the same vertical profile as in the line
integral calculation. This includes vanishing and signed amplitudes. -/
theorem profile_energy {q : Plane → ℝ} (hq : Continuous q) (hs : HasCompactSupport q)
    {N : ℝ} (hN : 0 < N) (a : ℝ) :
    (∫ z : Plane, (profile q N a z)^2) = (a^2/N) * ∫ z : Plane, (q z)^2 := by
  have hi := ProfileEnergy.square_integrable hq hs
  have hp := ProfileEnergy.square_integrable (ProfileEnergy.profile_continuous hq N a)
    (profile_compact hs hN a)
  rw [ProfileEnergy.plane_integral hp,ProfileEnergy.plane_integral hi,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (ProfileEnergy.fiber q hN a)

theorem profile_energy_pos {q : Plane → ℝ} (hn : q ≠ 0)
    (hq : Continuous q) (hs : HasCompactSupport q)
    {N a : ℝ} (hN : 0 < N) (ha : a ≠ 0) :
    0 < ∫ z : Plane, (profile q N a z)^2 := by
  rw [profile_energy hq hs hN a]
  exact mul_pos (div_pos (sq_pos_of_ne_zero ha) hN) (profile_base_energy_pos hn hq hs)

/-- At amplitude √N the square integral is exactly unchanged. -/
theorem profile_energy_sqrt {q : Plane → ℝ} (hq : Continuous q) (hs : HasCompactSupport q)
    {N : ℝ} (hN : 0 < N) :
    (∫ z : Plane, (profile q N (Real.sqrt N) z)^2) = ∫ z : Plane, (q z)^2 := by
  rw [profile_energy hq hs hN,Real.sq_sqrt hN.le,div_self hN.ne',one_mul]

/-- Appendix B.1 applied to §5. Both the finite-area statement and all
energy identities refer to one fixed candidate chosen before N and a.
The positivity of its base energy cannot depend on the dilation. -/
theorem constructed_profile_energy {c : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    let G := Poles.candidate c (2*D)
    let q := reconstructed (imagPart G)
    AreaWitness c r D q G ∧
    0 < (∫ z : Plane, (q z)^2) ∧
    ∀ N : ℝ, 0 < N → ∀ a : ℝ,
      (∫ z : Plane, (profile q N a z)^2) = (a^2/N) * (∫ z : Plane, (q z)^2) ∧
      (a ≠ 0 → 0 < ∫ z : Plane, (profile q N a z)^2) := by
  have hw := constructed_area hc hr hD
  have hn := hw.1
  have hq := hw.2.1.continuous
  have hs := hw.2.2.1
  exact ⟨hw,profile_base_energy_pos hn hq hs,fun N hN a =>
    ⟨profile_energy hq hs hN a,fun ha => profile_energy_pos hn hq hs hN ha⟩⟩

#print axioms ProfileEnergy.coordinates
#print axioms ProfileEnergy.plane_integral
#print axioms ProfileEnergy.square_support
#print axioms ProfileEnergy.square_integrable
#print axioms ProfileEnergy.profile_continuous
#print axioms ProfileEnergy.vertical_integral
#print axioms ProfileEnergy.fiber
#print axioms profile_base_energy_pos
#print axioms profile_energy
#print axioms profile_energy_pos
#print axioms profile_energy_sqrt
#print axioms constructed_profile_energy

end Helmholtz.Concentration.Lines
end

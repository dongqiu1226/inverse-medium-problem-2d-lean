import RayFiniteTests

/-!
Lemma 5.5, lines 1629–1685. Classification C. Uniform recovery via
the compact set of normalized limits and finitely many tests. The
injectivity input is pointwise, on the original L² source space.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data MeasureTheory Set Filter
open scoped Topology

theorem finite_ray_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {S : Set Medium} {F : A → Medium} (cover : S ⊆ range F) {r b : ℝ}
    {J : Medium → Contrast → InData b} {N : A → Test r → State}
    {E : Plane → Probe} (he : CutoffTests E)
    {C : ℝ} (hC : 0 < C)
    (hpre : ∀ a, ∀ v : Contrast, Supported v →
      negativeHalf v ^ 2 ≤ C * (‖J (F a) v‖^2 + ‖down v‖^2))
    (hc : ∀ i, Continuous (fun a => N a i))
    (hdiag : ∀ a, ∀ i : Test r, inner ℝ (down i.val) (N a i) = ‖J (F a) i.val‖^2)
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hzero : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) → z = 0) :
    RayBound S (incomingMeasure b) J negativeHalf := by
  choose K hk hK using test_bound hc hdiag
  have hδ : 0 < (C+1)⁻¹ := by positivity
  obtain ⟨B,hB,I,hdet⟩ := finite_detection he hc hzero K hk hδ
  refine ⟨max B (2*C+1),hB.trans_le (le_max_left _ _),?_⟩
  intro n hn v hv
  obtain ⟨a,rfl⟩ := cover hn
  have hq := norm_nonneg (J (F a) v)
  by_cases hp : 0 < negativeHalf v
  · have hu : unit v ∈ Limits := subset_closure
      (show ∃ w : Contrast, Supported w ∧ 0 < negativeHalf w ∧ unit w = unit v
        from ⟨v,hv,hp,rfl⟩)
    by_cases hs : (C+1)⁻¹ ≤ ‖unit v‖
    · have hh : 1 ≤ B * (‖J (F a) v‖ / negativeHalf v) := by
        refine hdet a (unit v) hu hs _ (div_nonneg hq hp.le) ?_
        intro i _
        have hm : |inner ℝ (down v) (N a i)| ≤ ‖J (F a) v‖ * K i := by
          rw [hpair a v hv i]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hK i a) hq)
        rw [unit,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp)]
        refine (mul_le_mul_of_nonneg_left hm (inv_pos.mpr hp).le).trans_eq ?_
        rw [div_eq_mul_inv]
        ring
      rw [← mul_div_assoc,le_div_iff₀ hp,one_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)
    · have hlo := le_of_lt (lt_of_not_ge hs)
      rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,
        ← one_div,div_le_div_iff₀ hp (by positivity : 0 < C+1),one_mul,mul_comm] at hlo
      exact (absorb_small hC hq (norm_nonneg _) (hpre a v hv) hlo).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)
  · exact (le_of_not_gt hp).trans (mul_nonneg (hB.le.trans (le_max_left _ _)) hq)

/-- Application to the same rays and the same medium projection. The test
diagonal is required on the enlarged disk. There is no assumption of
uniform injectivity or continuity in operator norm of the ray transforms.
The closure argument uses only tests which extend beyond the unit disk. -/
theorem ray_input_from_local_tests {S : Set Medium} (hne : S.Nonempty)
    {r b : ℝ} (hr : 1 < r) (_hrb : r < b)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] (F : A → Medium)
    (cover : S ⊆ range F) (J : Medium → Contrast → InData b)
    {u : Rays} {τ : ExitTimes}
    (hsimple : SimpleFamily S) (hrays : OpticalRays S b u τ)
    (hrep : RayRepresentation S b u τ J)
    {E : Plane → Probe} (he : CutoffTests E)
    (hd : ExteriorDensity) (hs : SmoothL2Density)
    (L R T M : A → State →L[ℝ] State)
    (near far : A → Fin 2 → State →L[ℝ] State)
    (N : A → Test r → State)
    (hl : ∀ v, Continuous (fun a => L a v))
    (hrm : ∀ v, Continuous (fun a => R a v))
    (hn : NormalDecomposition F J L R)
    (hc : ∀ i, Continuous (fun a => N a i))
    (hdiag : ∀ a, ∀ i : Test r, inner ℝ (down i.val) (N a i) = ‖J (F a) i.val‖^2)
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hleft : ∀ a, Function.LeftInverse (M a) (T a))
    (hm : ∀ a, MapsTo (M a) (range low.op) (range low.op))
    (ht : ∀ a, LocalDerivativeTests (N a) (T a) (near a) (far a))
    (hj : ∀ a, ContinuousOn (J (F a)) {v | Supported v})
    (hi : ∀ a, ∀ v : Contrast, Supported v → J (F a) v = 0 → v = 0) :
    RayInput S b u τ J := by
  obtain ⟨n,hn₀⟩ := hne
  obtain ⟨a₀,_⟩ := cover hn₀
  letI : Nonempty A := ⟨a₀⟩
  obtain ⟨C,hC,hpre⟩ := simultaneous_compact_estimate hl hrm hn
  refine ⟨hsimple,hrays,hrep,finite_ray_bound cover he hC hpre hc hdiag hpair ?_⟩
  intro a z hz hzero
  exact limit_injective hr hd hs (hleft a) (hm a) (ht a) (hj a) (hpair a) (hi a) hz hzero

#print axioms finite_ray_bound
#print axioms ray_input_from_local_tests
end Helmholtz.Interfaces.RayCompactness
end

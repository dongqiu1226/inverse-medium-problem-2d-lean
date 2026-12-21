import Helmholtz.P1RayInput

/-!
Class C. Lemma 5.5, source/main.tex 1667–1685.
Specialize the compactness criterion to a direct bound with compact
remainder. The ray transform of a fixed test need only be bounded,
as the moving parameter occurs in the continuous H¹ test lift.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data Set MeasureTheory Filter Metric
open scoped Topology
set_option maxHeartbeats 1300000

theorem bounded_tests {S : Set Medium} {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    {A : Type*} [MetricSpace A] [CompactSpace A] (F : A → Medium) (cover : S ⊆ range F)
    (J : Medium → Contrast → InData b) (N : A → Test r → State) (D : A → Test 1 → OutData b)
    {u : Helmholtz.Interfaces.Rays} {τ : ExitTimes}
    (hrep : RayRepresentation (range F) b u τ J)
    {C : ℝ} (hC : 0 < C)
    (hcompact : ∀ n ∈ S, ∀ v : Contrast, Supported v →
      negativeHalf v ^ 2 ≤ C * (‖J n v‖^2 + ‖down v‖^2))
    (hcont : ∀ i : Test r, Continuous (fun a => N a i))
    (hforw : ∀ i : Test r, ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖J (F a) i.val‖ ≤ K)
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hreg : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) →
      ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v)
    (hd : ∀ a, TangentialControl (D a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (D a i) g = inner ℝ (J (F a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (F a) (D a)) :
    RayBound S (incomingMeasure b) J negativeHalf := by
  let lift : S → A := fun n => Classical.choose (cover n.property)
  have F_lift (n : S) : F (lift n) = n.val := Classical.choose_spec (cover n.property)
  let param : RaySample S → A := fun x => lift ⟨x.val.1,x.property.1⟩
  have p_eq (x : RaySample S) : F (param x) = x.val.1 := F_lift _
  let P := fun (x : RaySample S) (i : Test r) => inner ℝ (down x.val.2) (N (param x) i)
  let Q := fun (z : A × Limits) (i : Test r) => inner ℝ z.2.val (N z.1 i)
  let : CompactSpace Limits := isCompact_iff_compactSpace.mp actual_compact_limits
  refine ray_bound_of_compactness J (fun x => ‖down x.val.2‖) (fun z => ‖z.2.val‖)
    P Q (C := C) hC ?_ ?_ ?_ ?_
  · intro x
    exact hcompact _ x.property.1 _ x.property.2
  · intro i
    obtain ⟨K,hK₀,hK⟩ := hforw i
    refine ⟨K,hK₀,?_⟩
    intro x
    unfold P
    rw [hpair (param x) _ x.property.2 i, ← p_eq x]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hK (param x)) (norm_nonneg _)
  · intro x hp
    let seq : ℕ → A × Limits := fun j =>
      (param (x j), ⟨unit (x j).val.2, subset_closure
        (show ∃ v : Contrast, Supported v ∧ 0 < negativeHalf v ∧ unit v = unit (x j).val.2
          from ⟨_, (x j).property.2, hp j, rfl⟩)⟩)
    obtain ⟨z,s,hs,hlim⟩ := CompactSpace.tendsto_subseq seq
    have hv : Tendsto (fun j => unit (x (s j)).val.2) atTop (𝓝 z.2.val) :=
      ((show Continuous (fun p : A × Limits => p.2.val) from
        continuous_subtype_val.comp continuous_snd).tendsto z).comp hlim
    have ha : Tendsto (fun j => param (x (s j))) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
    refine ⟨s,z,hs,?_,?_⟩
    · refine hv.norm.congr' (Eventually.of_forall ?_)
      intro j
      dsimp only
      rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp _)),
        div_eq_mul_inv,mul_comm]
    · intro i
      have ht : Tendsto (fun j => inner ℝ (unit (x (s j)).val.2) (N (param (x (s j))) i))
          atTop (𝓝 (Q z i)) := hv.inner (((hcont i).tendsto _).comp ha)
      refine ht.congr' (Eventually.of_forall ?_)
      intro j
      simp only [P,unit,real_inner_smul_left,div_eq_mul_inv,mul_comm]
  · intro z h
    exact limit_zero hr (J (F z.1)) (N z.1) (D z.1) (hpair z.1) (hreg z.1)
      (density_of_control disc_density
        (P1Positive.ray_continuous (show F z.1 ∈ range F from ⟨z.1,rfl⟩) hrep)
        (hd z.1)) (hadj z.1) (linearized_bound (hr.trans hrb) (hgeom z.1)) z.2.property h

#print axioms bounded_tests
end Helmholtz.Interfaces.RayCompactness
end

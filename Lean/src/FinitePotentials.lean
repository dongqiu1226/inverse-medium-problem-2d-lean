import PotentialRadius

/-!
Lemma 2.1 and the long-time partition in Lemmas 4.6–4.8. One finite
set of potentials suffices. Their common modulus of continuity is
selected independently of the medium, the center of a phase-space box,
the semiclassical parameter and the length of a branch. This does not
assume a common upper bound for their second derivatives.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

variable {A : Set Fn} {S : Set Plane} {C R ρ : ℝ}

theorem gradient_family_bound (hs : IsCompact S) (hne : S.Nonempty)
    (J : Finset Fn) (hc : ∀ f ∈ J, ContinuousOn (fderiv ℝ f) S) :
    ∃ G : ℝ, 0 < G ∧ ∀ f ∈ J, ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ G := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert g J hg ih =>
    obtain ⟨G,hG,hJ⟩ := ih (fun f hf => hc f (Finset.mem_insert.mpr (Or.inr hf)))
    obtain ⟨M,hM,hm⟩ := gradient_max hs hne (hc g (Finset.mem_insert_self _ _))
    refine ⟨max G M,hG.trans_le (le_max_left _ _),?_⟩
    intro f hf x hx
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact (hm x hx).trans (le_max_right _ _)
    · exact (hJ f hf x hx).trans (le_max_left _ _)

theorem gradient_family_modulus (hs : IsCompact S)
    (J : Finset Fn) (hc : ∀ f ∈ J, ContinuousOn (fderiv ℝ f) S) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ J, ∀ x ∈ S, ∀ y ∈ S,
      ‖x-y‖ < δ → ‖fderiv ℝ f x - fderiv ℝ f y‖ < ε := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert g J hg ih =>
    obtain ⟨δ,hδ,hJ⟩ := ih (fun f hf => hc f (Finset.mem_insert.mpr (Or.inr hf)))
    have hu := hs.uniformContinuousOn_of_continuous (hc g (Finset.mem_insert_self _ _))
    obtain ⟨η,hη,hg'⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
    refine ⟨min δ η,lt_min hδ hη,?_⟩
    intro f hf x hx y hy hxy
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [← dist_eq_norm]
      exact hg' x hx y hy (by rw [dist_eq_norm]; exact hxy.trans_le (min_le_right _ _))
    · exact hJ f hf x hx y hy (hxy.trans_le (min_le_left _ _))

/-- The classical flow and local inverse obligations are explicit.
The compactness hypothesis can be applied to a closed family containing
the rough media. For empty A this statement has no physical force. -/
theorem uniform_layers (ha : compactC1 A)
    (hm : ∀ m ∈ A, Coefficient m C)
    (hf : ∀ m ∈ A, flatOutside m R) (hl : ∀ m ∈ A, leaves m R)
    (hs : IsCompact S) (hs' : S.Nontrivial) (ho : S ⊆ Metric.ball (0:Plane) ρ)
    (hr : R < ρ) (hρ : 0 < ρ) (hi : LocalInverse) (hg : CircleExistence C ρ) :
    ∃ (d G : ℝ) (J : Finset Fn), 0 < d ∧ 0 < G ∧
      (∀ m ∈ A, ∃ f ∈ J, ∀ x ∈ S, Positive m f d x) ∧
      (∀ f ∈ J, ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ G) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ J, ∀ x ∈ S, ∀ y ∈ S,
        ‖x-y‖ < δ → ‖fderiv ℝ f x - fderiv ℝ f y‖ < ε := by
  obtain ⟨d,J,hd,hJ,hc⟩ := finite_potentials ha hm hs hs'.nonempty
    (fun m h => circle_reduction hs hs' ho (hm m h) (hf m h) (hl m h) hr hρ hi hg)
  obtain ⟨G,hG,hb⟩ := gradient_family_bound hs hs'.nonempty J hc
  exact ⟨d,G,J,hd,hG,hJ,hb,gradient_family_modulus hs J hc⟩

#print axioms gradient_family_bound
#print axioms gradient_family_modulus
#print axioms uniform_layers

end Helmholtz.Concentration.Shortening.Rounding
end

import NextB1Radius

/-! The C² openness input concerns a single fixed metric on a single
disk. Neither a family-wide radius nor a common perturbation budget
is included. The compactness argument below uses the actual C⁴ jets.
See main.tex 1439–1444, 1682 and 1939. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.P1S5Prior
open scoped Topology ContDiff
set_option maxHeartbeats 1900000

def SimpleOpen : Prop :=
  ∀ (n : Medium) (R : ℝ), SimpleDisc n R →
    ∃ d : ℝ, 0 < d ∧ ∀ m : Medium, ContDiff ℝ 2 m.n →
      (∀ j : ℕ, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j m.n x - iteratedFDeriv ℝ j n.n x‖ < d) →
        SimpleDisc m R

variable {S : Set Medium} {R : ℝ}

theorem global_jet_limit (hs : SimpleFamily S) {A : ℕ → Param S} {a : Param S}
    (ha : Tendsto A atTop (𝓝 a)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, ‖jet (media hs (A i)).n x - jet (media hs a).n x‖ < ε := by
  have ht : Tendsto (fun i => (A i).val) atTop (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp ha
  have h : Approach (fun i => (media hs (A i)).n) a.val := by
    intro K hK
    have he : (fun i => jet (media hs (A i)).n) = fun i => ((A i).val : Plane → Jet) :=
      funext fun i => (media_spec hs (A i)).2.2.2
    rw [he]
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht K hK
  rw [(media_spec hs a).2.2.2]
  exact approach_global (F:=fun i => media hs (A i)) h ε he

theorem uniform_open_closed (ho : SimpleOpen) (hs : SimpleFamily S)
    (hd : ∀ k, SimpleDisc (media hs k) R) :
    ∃ d : ℝ, 0 < d ∧ ∀ k, ∀ m : Medium, ContDiff ℝ 2 m.n →
       (∀ j : ℕ, j ≤ 2 → ∀ x,
         ‖iteratedFDeriv ℝ j m.n x - iteratedFDeriv ℝ j (media hs k).n x‖ < d) →
       SimpleDisc m R := by
  by_contra! hbad
  let r (i : ℕ) := 1 / ((i:ℝ)+1)
  choose A u h₂ hc hn using fun i : ℕ => hbad (r i) (by unfold r; positivity)
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  obtain ⟨a,_,φ,hφ,h⟩ := (isCompact_univ (X:=Param S)).tendsto_subseq (x:=A)
    (fun i => mem_univ _)
  obtain ⟨δ,hδ,p⟩ := ho _ R (hd a)
  have hr : Tendsto (r ∘ φ) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := ((global_jet_limit hs h (δ/2) (by positivity)).and
      (hr.eventually (gt_mem_nhds (half_pos hδ)))).exists
  apply hn (φ i)
  apply p _ (h₂ (φ i))
  intro j hj x
  have h₁ : ‖iteratedFDeriv ℝ j (media hs (A (φ i))).n x -
      iteratedFDeriv ℝ j (media hs a).n x‖ < δ/2 :=
    (norm_le_pi_norm _ (⟨j,by omega⟩ : Fin 5)).trans_lt (hi x)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add ((hc (φ i) j hj x).trans hi') h₁).trans_eq (add_halves δ))

theorem uniform_open (ho : SimpleOpen) (hs : SimpleFamily S)
    (hd : ∀ k, SimpleDisc (media hs k) R) :
    ∃ d : ℝ, 0 < d ∧ ∀ n ∈ S, ∀ m : Medium, ContDiff ℝ 2 m.n →
       (∀ j : ℕ, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j m.n x - iteratedFDeriv ℝ j n.n x‖ < d) →
       SimpleDisc m R := by
  obtain ⟨d,hd',h⟩ := uniform_open_closed ho hs hd
  refine ⟨d,hd',?_⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  exact h a

#print axioms uniform_open
end Helmholtz.Simple.Upper.Incoming.Boundary
end

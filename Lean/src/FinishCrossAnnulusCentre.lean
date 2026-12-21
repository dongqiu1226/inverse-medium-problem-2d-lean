import NextA2Plan

/-! main.tex 1204–1234 (C). A fixed prescribed centre must work on
an entire neighbourhood. An arbitrary measurable assignment to a
finite subcover need not have this property. Adjoin the prescribed
centre and give it priority on a small C¹ ball. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter LongChain
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (annulus_data)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Data (Medium)
open scoped Topology ContDiff
set_option maxHeartbeats 1600000

variable {S : Set Medium} {G : Set Coeff} {a D A ρ τ t η : ℝ} {χ : ℝ → ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {R : Requirement} {M N : ℕ}

private theorem add_centre (H : Cohort S G a D A)
    (hc : ∀ m ∈ G, Nonempty (Reference ρ τ t R m)) (o : Option ↥G) :
    ∃ M : ℕ, ∃ z : Centres G ρ τ t R M, ∀ w : G, o = some w →
      ∃ j : Fin M, z.w j = w.val := by
  obtain ⟨M,⟨z⟩⟩ := H.select hc
  cases o with
  | none => exact ⟨M,z,fun _ h => by cases h⟩
  | some w =>
    obtain ⟨u⟩ := hc w w.property
    let T := Σ m : G, Reference ρ τ t R m.val
    let q : Fin M → T := fun j => ⟨⟨z.w j,z.mem j⟩,z.item j⟩
    let F : Fin (M+1) → T := Fin.cons (⟨w,u⟩ : T) q
    have cover (m) (hm : m ∈ G) :
        ∃ j : Fin (M+1), C1Close m (F j).1.val ((F j).2.radius/4) := by
      obtain ⟨j,hj⟩ := z.cover m hm
      exact ⟨j.succ,by simpa [F,q] using! hj⟩
    refine ⟨M+1,⟨fun j => (F j).1.val,fun j => (F j).1.property,fun j => (F j).2,cover⟩,?_⟩
    intro v hv
    cases Option.some.inj hv
    exact ⟨0,by simp [F]⟩

/-- The same chart, independent of scale, represents the prescribed
limit coefficient and all pairs in one of its C¹ neighbourhoods. -/
def Pinned (o : Option ↥G) (S : Set Medium) (δ : ℝ) (w : Fin M → Coeff)
    (code : Subtype (nearClass S δ) → Fin M) : Prop :=
  ∀ v : G, o = some v → ∃ (j : Fin M) (ε : ℝ), w j = v.val ∧ 0 < ε ∧
    ∀ n ∈ S, ∀ m ∈ S, C1Close n.n v.val ε → C1Close m.n v.val ε →
      ∃ h : nearClass S δ (n,m), code ⟨(n,m),h⟩ = j

private theorem pinned_assignment (H : Cohort S G a D A) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hp : 0 < η) (o : Option ↥G) (z : Centres G ρ τ t R M)
    (hz : ∀ w : G, o = some w → ∃ j, z.w j = w.val) :
    ∃ δ h₀ : ℝ, ∃ u : Assignment S μ a D η δ h₀ z.w (fun i => (z.item i).radius),
      Pinned o S δ z.w u.code := by
  classical
  obtain ⟨δ,h₀,⟨u⟩⟩ := assignment H hμ hp (w:=z.w) (r:=fun i => (z.item i).radius)
    (fun i => (z.item i).small) z.cover
  cases o with
  | none => exact ⟨δ,h₀,u,fun _ h => by cases h⟩
  | some w =>
    obtain ⟨j,hj⟩ := hz w rfl
    let ε := min (δ/2) ((z.item j).radius/2)
    have he : 0 < ε := lt_min (half_pos u.near) (half_pos (z.item j).small)
    have hδ : ε+ε ≤ δ := by linarith [show ε ≤ δ/2 from min_le_left _ _]
    have hr : ε+ε ≤ (z.item j).radius := by
      linarith [show ε ≤ (z.item j).radius/2 from min_le_right _ _]
    obtain ⟨b,hb,hs⟩ := H.uniform hμ he
    let near := fun i : Subtype (nearClass S δ) =>
      C1Close i.val.1.n w.val ε ∧ C1Close i.val.2.n w.val ε
    let code := fun i => if near i then j else u.code i
    have work (i : Subtype (nearClass S δ)) (h : ℝ) (hh : 0 < h) (ht : h ≤ min h₀ b) :
        C1Close (leftAt μ i h) (z.w (code i)) (z.item (code i)).radius ∧
        C1Close (rightAt μ i h) (z.w (code i)) (z.item (code i)).radius := by
      obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
      by_cases hi : near i
      · rw [show code i = j from if_pos hi]
        obtain ⟨hL,hR⟩ := hi
        rw [← hj] at hL hR
        exact ⟨close_mono (close_triangle (hs h hh h₂ _ (H.incl i.property.1)) hL) hr,
          close_mono (close_triangle (hs h hh h₂ _ (H.incl i.property.2.1)) hR) hr⟩
      rw [show code i = u.code i from if_neg hi]
      exact u.nearby i h hh h₁
    refine ⟨δ,min h₀ b,⟨code,u.near,lt_min u.scale hb,
      fun i h hh ht => u.pair i h hh (le_min_iff.mp ht).1,work⟩,?_⟩
    intro v hv
    cases Option.some.inj hv
    refine ⟨j,ε,hj,he,?_⟩
    intro n hn m hm h₁ h₂
    have hi : nearClass S δ (n,m) :=
      ⟨hn,hm,close_mono (close_triangle h₁ (close_symm h₂)) hδ⟩
    exact ⟨hi,if_pos (show near ⟨(n,m),hi⟩ from ⟨h₁,h₂⟩)⟩

theorem pinned_plan (H : Cohort S G a D A) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hχ : BandLight χ (a/2) (2*D))
    (hc : ∀ m ∈ G, Nonempty (Reference ρ τ t R m)) (o : Option ↥G) :
    ∃ M N : ℕ, ∃ p : Plan S G μ a D ρ τ t R χ M N,
      Pinned o S p.δ p.z.w p.code := by
  obtain ⟨M,z,hz⟩ := add_centre H hc o
  obtain ⟨s,hs,hs'⟩ := common_small (fun i => (z.item i).size)
    (fun i => (z.item i).win.small)
  obtain ⟨N,B,hB⟩ := incoming hs
  obtain ⟨r,hr,hr'⟩ := common_small (fun i => (z.item i).d/2)
    (fun i => half_pos (z.item i).win.radius)
  obtain ⟨u,_,hu⟩ := common_large (fun i => 4*(z.item i).d⁻¹ + (z.item i).d)
  obtain ⟨φ,P,hφ,hP,hn⟩ := Late.pad_operator hr (le_max_left r u)
  obtain ⟨T,hT,_⟩ := target_multiplier
  obtain ⟨hc₁,hc₂,_⟩ := annulus_data hr hφ
  obtain ⟨η,C,hη,hC,⟨hp⟩⟩ := prepare (L:=2*D) hB hχ (half_pos H.lower)
    (by linarith [H.upper,H.lower]) (by linarith [H.cap]) hc₁ hc₂ hT hP
  obtain ⟨δ,h₀,hi,hi'⟩ := pinned_assignment H hμ hη o z hz
  exact ⟨M,N,⟨z,B,s,hs,hs',hB,r,max r u,hr,le_max_left _ _,hr',
    fun i => (hu i).trans (le_max_right _ _),φ,T,P,hφ,hT,hP,hn,η,C,h₀,δ,hη,hC,hp,hi⟩,hi'⟩

#print axioms pinned_plan
end Helmholtz.Nontrapping.ShellGain.Arc
end

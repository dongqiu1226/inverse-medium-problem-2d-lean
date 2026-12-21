import NextB2Derivative

/-! Uniform assembly of the ray inverse. The only remaining inputs
concern the geometry of the rays and perturbations of the metric.
No Sobolev mapping estimate is required from that geometry. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter Set
set_option maxHeartbeats 3500000

variable {s : Survey} {S : Set Medium} {a : Medium}
  {R c B A L H G δ : ℝ} {l : ℕ}

theorem inverse_atlas (hs : s.Valid S) (hsimp : SimpleFamily S) (hne : S.Nonempty)
    (hR : s.D ≤ R) (hc : 0 < c)
    (hg : ∀ a ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE s a g)
    (hp : ∀ a ∈ S, Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (hA : 0 < A) (hδ : 0 < δ)
    (hm : ∀ a ∈ S, ∃ e : EndpointE s A, ∃ k : Coefficients,
      Motion s a e k ∧ (∀ j i, Amplitude (k j i) L) ∧
      (∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) H) ∧
      ∀ C ≥ G, ∀ hAC : A ≤ C, FamilyE s S a C C δ (raiseEndpoint e hA.le hAC)) :
    InverseAtlasE s S l := by
  obtain ⟨c₀,H₀,B₀,hc₀,_,_,hn⟩ := P1S5Prior.regular_prior hsimp hne
  obtain ⟨K,_,hK⟩ := normal_uniform s hsimp hne hR hc hg
  obtain ⟨U,D,_,hu⟩ := geometry_family s hsimp hne hR hc hg hp
  intro M b
  let P := backCost s U D
  let Q := (∫ z, envelope3 L z)/c₀
  let J := jetPrice s U D L A
  let C := max M (max K (max G (max A (max H (max P (max Q J))))))
  have h : max M (max K (max G (max A (max H (max P (max Q J)))))) ≤ C := le_rfl
  simp only [_root_.max_le_iff] at h
  obtain ⟨hM,hKC,hG,hAC,hH,hP,hQ,hJ⟩ := h
  refine ⟨C,δ,hM,hδ,?_⟩
  intro a ha
  obtain ⟨g,hg'⟩ := hu a ha
  obtain ⟨W,hW,hw⟩ := hK C hKC a ha
  obtain ⟨e,k,hM',hk,hr,hf⟩ := hm a ha
  have hpos : ∀ x, c₀ ≤ a.n x := fun x => ((hn a ha).2.1 x).1
  exact ⟨{
    e := raiseEndpoint e hA.le hAC
    W := W
    jets := makeJets hk hr hc₀ hpos hH hQ
    motion := hf C hG hAC
    disk := (hp a ha).change
    back := makeBack hs ha hg' hP _ (b.grow hM) W hW
    normal := hw
    derivatives := fun _ h₁ h₂ =>
      ⟨makeDerivative hs ha hg' hP (b.grow hM) W hW e hA hAC hM' hk hr
        hc₀ hpos hH hQ hJ h₁ h₂⟩
  }⟩

end Helmholtz.Simple.Upper.HalfOrder
end

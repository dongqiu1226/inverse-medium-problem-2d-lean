import P1S5Geometric

/-!
Class C. Lemma 5.5, source/main.tex 1629–1685.
No regularization or Fredholm estimate is required as input.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior MeasureTheory Set
set_option maxHeartbeats 1500000

theorem ray_input_of_geometry {S : Set Medium} (hne : S.Nonempty)
    (hs : SimpleFamily S) {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    {u : Rays} {τ : ExitTimes} (hrays : OpticalRays S b u τ)
    (J : Medium → Contrast → InData b)
    (hrep : RayRepresentation (range (media hs)) b u τ J)
    {s c B : ℝ} (hsr : r < s) (hc : 0 < c)
    (ht : ∀ a, TestRays r (media hs a) b u τ J)
    (hp : ∀ a, Geometry (media hs a) r b u τ s c B)
    (N : Param S → Test r → State) (G : Param S → Test 1 → OutData b)
    (hcont : ∀ i : Test r, Continuous (fun a => N a i))
    (hforw : ∀ i : Test r, Continuous (fun a => J (media hs a) i.val))
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (media hs a) v) (J (media hs a) i.val))
    (hd : ∀ a, TangentialControl (G a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (G a i) g = inner ℝ (J (media hs a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (media hs a) (G a)) :
    RayInput S b u τ J := by
  obtain ⟨C,hC,hu⟩ := expanded_polar_data (hr.trans hsr) hc B
  refine ray_input_of_polar_data hne hs hr hrb hrays J hrep hC (by linarith : 0 ≤ 2*s)
    ?_ N G hcont hforw hpair ?_ hd hadj hgeom
  · intro n hn
    obtain ⟨a,rfl⟩ := covers hs hn
    exact hu _ _ _ _ ((hp a).restrict hr)
  intro a z hz h
  exact geometric_regularity (show media hs a ∈ range (media hs) from ⟨a,rfl⟩)
    (media_spec hs a).2.2.1 hr hsr hc hrep (ht a) (hp a) (N a) (hpair a) hz h

#print axioms ray_input_of_geometry
end Helmholtz.Interfaces.RayForms
end

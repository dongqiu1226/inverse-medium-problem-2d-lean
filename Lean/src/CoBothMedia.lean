import CoPhysicalPatch
import CoFieldGain

/- Lemma 4.5, lines 1040–1069. Use a common ambient family G and
one physical field u, one resolvent R and one synthesis V. The only
small-scale frequency floor used here is k ≥ k₀ from 0<a≤hk. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial


abbrev Disk (L : ℝ) := {x : Plane // ‖x‖ ≤ L}
abbrev Placed (α : Type*) (L : ℝ) := α × Disk (L-1)

theorem band_floor {a h k k₀ : ℝ}
    (hh : 0 < h) (hk : 0 < k₀) (hs : h ≤ a/k₀) (hb : a ≤ h*k) :
    k₀ ≤ k :=
  le_of_mul_le_mul_left (((le_div_iff₀ hk).mp hs).trans hb) hh

variable {α : Type*} {n m : α → Medium} {h k : α → ℝ}
    {u : Medium → ℝ → Total} {w : Medium → ℝ → RowFamily}
    {R : Medium → ℝ → Resolvent} {V : Medium → ℝ → Synthesis} {G : Set Medium}
    {a b k₀ r L C Q D A P : ℝ}

theorem transfer_rows
    (ha : 0 < a) (hb : 0 ≤ b) (hk₀ : 0 < k₀) (hL : r ≤ L-1)
    (hh : ∀ q, 0 < h q) (hl : ∀ q, a ≤ h q*k q) (hu : ∀ q, h q*k q ≤ b)
    (hc : 0 ≤ C) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hdata : ∀ j ∈ G, Continuous j ∧ flatOutside j r ∧ (∀ x, |j x| ≤ D))
    (hreal : ∀ j ∈ G, ∀ l : ℝ, k₀ ≤ l →
      totalSolution j l (u j l) ∧ (∀ x, anglesOf (u j l) (w j l) x) ∧
      cutResolvent (R j l) j l r (L+1) ∧
      (∀ g, agreesOn (synthesisValue (u j l) g) (V j l g) r))
    (hR : ResolventBound G R k₀ C) (hV : SynthesisBound G V k₀ C)
    (hn : ∀ q, n q ∈ G) (hm : ∀ q, m q ∈ G)
    (hprior : ∀ q, sourcePrior (n q) (m q) (h q) Q)
    (hi : flatInterior L A) (he : scaledEmbedding L P)
    (smooth : boundedFamily (fun q : Placed α L => h q.1)
      (fun q => ‖w (m q.1) (k q.1) q.2.1‖)) :
    ∃ C₀ δ : ℝ, 0 < C₀ ∧ 0 < δ ∧ ∀ q, h q ≤ δ →
      (∀ x, ‖x‖ ≤ L-1 → angleMass (u (m q) (k q)) x ≤ C₀ ∧
        angleMass (u (n q) (k q)) x ≤ C₀) ∧
      ∀ g : CircleL2,
        (∃ f : Space, (∀ᵐ x : Plane, f x =
           sourceWave (n q) (m q) (u (m q) (k q)) g x) ∧
          ‖f‖ ≤ C₀*(h q)^(2+mu)*‖g‖) ∧
        scaledH2 L (h q) (differenceWave (u (n q) (k q)) (u (m q) (k q)) g)
          (C₀*(h q)^(1+mu)*‖g‖) := by
  obtain ⟨B,hB,δ,hδ,hsm⟩ := smooth
  let J := sourceCost Q C B a
  let H := gainH2 A D b C J
  let Y := (B+2*Real.pi*(P*H))^2/(2*Real.pi)
  let C₀ := 1+J+H+Y
  have hj : 0 ≤ J := sourceCost_nonneg hQ hc hB
  have hH : 0 ≤ H := by unfold H gainH2; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  refine ⟨C₀,min δ (min 1 (a/k₀)),by unfold C₀; positivity,by positivity,?_⟩
  intro q hq
  obtain ⟨hδ',hs,hf⟩ := (show h q ≤ δ ∧ h q ≤ 1 ∧ h q ≤ a/k₀ by
    simpa only [le_min_iff] using hq)
  have hk := band_floor (hh q) hk₀ hf (hl q)
  have hk' := hk₀.trans_le hk
  obtain ⟨hcn,hnr,hnD⟩ := hdata _ (hn q)
  obtain ⟨hcm,hmr,_⟩ := hdata _ (hm q)
  obtain ⟨htu,hu',hr,_⟩ := hreal _ (hn q) _ hk
  obtain ⟨htv,hv',_,hv⟩ := hreal _ (hm q) _ hk
  have hsmooth (x : Plane) (hx : ‖x‖ ≤ L-1) :
      ‖w (m q) (k q) x‖ ≤ B := hsm (q,⟨x,hx⟩) hδ'
  have hen := hV _ (hm q) _ hk
  have hfield := field_gain (hh q) hs hk' ha (hl q) (hu q) hc hB hQ hA hP
    hcn hcm hnD hnr hmr htu htv hr (hR _ (hn q) _ hk) hv hen
    (fun x hx => ⟨hv' x,hsmooth x (hx.trans hL)⟩) (hprior q) hi he
  constructor
  · intro x hx
    have hav := recover_angle_mass (hh q) hs hB (mul_nonneg hP hH) (hu' x)
      (hv' x) (hsmooth x hx) (fun g => (hfield g).2 x hx)
    have hle : Y ≤ C₀ := by unfold C₀; linarith
    exact ⟨hav.1.trans hle,hav.2.trans hle⟩
  intro g
  constructor
  · obtain ⟨f,hfe,hfs,_⟩ := source_representative hnr hmr hcn hcm htv (hv g)
    have hj' : ‖f‖ ≤ J*(h q)^(2+mu)*‖g‖ := by
      apply source_product (v:=u (m q) (k q)) (r:=w (m q) (k q))
        (hh q) hs ha hk' (hl q) hc hQ hB hen hfs _ _ (hprior q)
      · filter_upwards [hv g] with x heq
        exact fun hx => heq (same_support hnr hmr hx)
      exact fun x hx => ⟨hv' x,hsmooth x ((same_support hnr hmr hx).trans hL)⟩
    refine ⟨f,hfe,hj'.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show J ≤ C₀ by unfold C₀; linarith)
        (Real.rpow_nonneg (hh q).le _)) (norm_nonneg _)
  exact (hfield g).1.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show H ≤ C₀ by unfold C₀; linarith)
      (Real.rpow_nonneg (hh q).le _)) (norm_nonneg _))

#print axioms band_floor
#print axioms transfer_rows
end Helmholtz.Paper.SmoothRows
end

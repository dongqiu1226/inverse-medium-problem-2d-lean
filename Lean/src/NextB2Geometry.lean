import NextB2SlopeBounds

/-! End of the analytic reduction. A priori estimates on the
differentials of the metric-dependent two-point problem are stated
on the physical affine cylinders. Ordinary mean value estimates
then give the two drift rates required by the quadratic comparison. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.P1S5Prior
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3000000

variable {s : Survey} {a b : Medium} {S : Set Medium} {hs : SimpleFamily S}
  {M B R δ : ℝ}

def Varies {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → X) (C : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C

theorem Varies.change {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {C u : ℝ} (h : Varies f C) (hu : u ∈ Icc (0:ℝ) 1) : ‖f 0-f u‖ ≤ C := by
  have h₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  have hc := (norm_nonneg _).trans (h 0 h₀).2
  have hn := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) h₀ hu
  rw [sub_zero,Real.norm_of_nonneg hu.1,norm_sub_rev] at hn
  exact hn.trans (mul_le_of_le_one_right hc hu.2)

structure Differential (p : Segment s a b R) (M : ℝ) : Prop where
  bounded : ∀ u ∈ Icc (0:ℝ) 1, Bounded (p.track u) M
  position : ∀ z t, t ∈ Icc (0:ℝ) 1 →
    Varies (fun u => (p.track u).P (z,t)) (M*firstJet (perturbE a b))
  density : ∀ z t, t ∈ Icc (0:ℝ) 1 → ∀ j,
    Varies (fun u => shape (p.track u).W j (z,t)) (M*secondJet (perturbE a b))
  derivative : ∀ z t, t ∈ Icc (0:ℝ) 1 → ∀ j, j ≠ .value →
    Varies (fun u => shape (p.track u).P j (z,t)) (M*secondJet (perturbE a b))

theorem Differential.stable {p : Segment s a b R} (h : Differential p M) : Stable p M := by
  intro u hu
  refine ⟨h.bounded 0 (left_mem_Icc.mpr zero_le_one),h.bounded _ hu,
    fun z t ht => (h.position z t ht).change hu,?_,
    fun z t ht j hj => (h.derivative z t ht j hj).change hu⟩
  intro z t ht j
  rw [← Real.norm_eq_abs]
  exact (h.density z t ht j).change hu

theorem of_geodesics (h : RegularPolar hs R) (hne : S.Nonempty)
    (hr : s.b < R) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hρ : ContinuousOn (fun p : Param S × EndsE =>
      rate s.b (media hs p.1) p.2.1 p.2.2) (univ ×ˢ boxK s.b))
    (hl : ∀ a ∈ S, ∃ p q, Lifted s a p q ∧ SlopeControl s p B ∧ SlopeControl s q B)
    (hd : ∀ a ∈ S, ∀ b ∈ S, energyError a b < δ →
      ∃ p : Segment s a b R, Differential p M) :
    Variations s S := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  obtain ⟨L,hL,hK⟩ := uniform_factors s hs hne hB
  obtain ⟨K,hk⟩ := ((isCompact_univ (X:=Param S)).prod (compact_box s.b)).exists_bound_of_continuousOn hρ
  refine regular_variations (A:=1+|K|) (M:=M) h hne hr (by positivity) hL hδ ?_
  intro a ha da
  obtain ⟨p,q,hh,hp,hq⟩ := hl a ha
  refine ⟨?_,⟨p,q,hh,hK a ha p q hp hq⟩,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw⟩ := covers hs ha
    have hh' := hk (w,z) ⟨mem_univ _,hz⟩
    change ‖rate s.b (media hs w) z.1 z.2‖ ≤ K at hh'
    rw [hw,Real.norm_eq_abs] at hh'
    exact (le_abs_self _).trans (hh'.trans (by
      nlinarith [le_abs_self K,abs_nonneg K,sq_nonneg |K|]))
  · obtain ⟨r,hg⟩ := hd a ha a ha (by simpa [energyError] using hδ)
    rw [← r.track_zero da hr]
    exact hg.bounded _ (left_mem_Icc.mpr zero_le_one)
  intro b hb he
  obtain ⟨r,hg⟩ := hd a ha b hb he
  exact ⟨r,hg.stable⟩

end Helmholtz.Simple.Upper.HalfOrder.Variation
end

import WFC3FinishJacobi

/-! Class C, main.tex 298–322 and 337–347. Show that the suprema in
the fixed-background statement are honest global derivative bounds and
that the Hilbert representative used for compactness is the same one as
the physical Fourier norm used in Section 4. -/
noncomputable section
namespace Helmholtz.Main.OpticalAudit
open Set Filter MeasureTheory
open scoped ContDiff Topology
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD (CoreOptics)
open Helmholtz.Critical (small rays admissible)
open Helmholtz.Critical.WFC0 (actual Pair cj supJet)
open Helmholtz.Instability.Strip (coeff h52rep contrast_spec)
open Helmholtz.Instability.Strip.Band (contrast_prior)
open Helmholtz.Nontrapping (priorDensity mediumProfile)
open Helmholtz.Nontrapping.PhysicalPrior (vacuum)
set_option maxHeartbeats 2400000

variable {ε : ℝ} {u v : Medium}

theorem compact_difference (u v : Medium) :
    HasCompactSupport (fun x => u.n x - v.n x) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hz (by simp [u.exterior z h.le,v.exterior z h.le])

theorem jet_bound (hu : ContDiff ℝ ∞ u.n) (hv : ContDiff ℝ ∞ v.n)
    {i j : ℕ} (hij : i ≤ j) (x : Plane) :
    ‖iteratedFDeriv ℝ i (fun z => u.n z - v.n z) x‖ ≤ cj j u v := by
  let f := fun z => u.n z - v.n z
  have hs : HasCompactSupport (iteratedFDeriv ℝ i f) :=
    (compact_difference u v).iteratedFDeriv i
  have hc : Continuous (iteratedFDeriv ℝ i f) :=
    (contDiff_infty.mp (hu.sub hv) i).continuous_iteratedFDeriv le_rfl
  obtain ⟨D,hd⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  have hb : BddAbove (range (fun y => ‖iteratedFDeriv ℝ i f y‖)) := by
    refine ⟨max D 0,?_⟩
    rintro _ ⟨y,rfl⟩
    by_cases hy : y ∈ tsupport (iteratedFDeriv ℝ i f)
    · exact (hd y hy).trans (le_max_left _ _)
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
    exact le_max_right _ _
  have h : ‖iteratedFDeriv ℝ i f x‖ ≤ supJet i f := le_ciSup hb x
  exact h.trans (Finset.single_le_sum (f:=fun k => supJet k f)
    (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hij)))

def UniformJets (x : ℝ → Pair ε) (u : Medium) :=
  ∀ j : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ K : ℝ in atTop, ∀ i ≤ j, ∀ z : Plane,
    ‖iteratedFDeriv ℝ i (fun y => (x K).val.1.n y - u.n y) z‖ < δ ∧
    ‖iteratedFDeriv ℝ i (fun y => (x K).val.2.n y - u.n y) z‖ < δ

theorem uniform_jets {x : ℝ → Pair ε} (hu : ContDiff ℝ ∞ u.n)
    (h : ∀ j, Tendsto (fun K => max (cj j (x K).val.1 u) (cj j (x K).val.2 u))
      atTop (𝓝 0)) : UniformJets x u := by
  intro j δ hd
  filter_upwards [(h j).eventually (gt_mem_nhds hd)] with K hk i hi z
  change max (cj j (x K).val.1 u) (cj j (x K).val.2 u) < δ at hk
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hk
  exact ⟨(jet_bound (x K).property.1.1.1 hu hi z).trans_lt ha,
         (jet_bound (x K).property.2.1.1 hu hi z).trans_lt hb⟩

structure Regular (ε : ℝ) (u : Medium) : Prop where
  size : small actual ε u
  compact : IsCompact (tsupport (fun x => u.n x - 1))
  representative : h52rep (coeff u) (actual.contrast u)
  integrable : Integrable (priorDensity (5/2) (mediumProfile u vacuum))
  physical : Real.sqrt (∫ ξ, priorDensity (5/2) (mediumProfile u vacuum) ξ) +
    cj 1 u actual.free < ε
  optical : rays actual 5 u
  geodesics : Geometric u

def Focal (ε : ℝ) (u : Medium) := Regular ε u ∧ JacobiSegment u

theorem regular (o : CoreOptics) (hs : small actual ε u) (hr : rays actual 5 u) :
    Regular ε u := by
  obtain ⟨hi,he⟩ := contrast_prior u hs.1
  refine ⟨hs,?_,contrast_spec hs.1,hi,?_,hr,geometry o hs hr⟩
  · exact (isCompact_closedBall (0:Plane) (1/2:ℝ)).of_isClosed_subset
      (isClosed_tsupport _) (hs.2.1.trans Metric.ball_subset_closedBall)
  rw [he,Real.sqrt_sq (norm_nonneg _)]
  exact hs.2.2.2

theorem focal (o : CoreOptics) (hu : admissible actual ε 5 u) : Focal ε u :=
  ⟨regular o hu.1 hu.2.1,jacobi hu.1.1 hu.2.2⟩

#print axioms compact_difference
#print axioms jet_bound
#print axioms uniform_jets
#print axioms regular
#print axioms focal
end Helmholtz.Main.OpticalAudit
end

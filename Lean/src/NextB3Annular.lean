import NextB3Along

/-! Compact annular sectors. The distance and all cutoff factors are
bounded together with the required spatial derivatives, uniformly in
the receiver position. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.BTwo (basis_expand eval_two inner_basis)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1600000

variable {S T E : Set Plane} {n : ℕ} {A L U V : ℝ} {x z : Plane} {χ : ScalarField}

def slice (f : Plane × Plane → ℝ) (x z : Plane) := f (x,z)
def step (i : Fin 2) (f : Plane × Plane → ℝ) (p : Plane × Plane) :=
  fderiv ℝ f p (0,basisVec i)

theorem step_at {f : Plane × Plane → ℝ} (hf : DifferentiableAt ℝ f (x,z)) (i : Fin 2) :
    slice (step i f) x z = part i (slice f x) z := by
  have hd := hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜:=ℝ) x z)
  change _ = fderiv ℝ (f ∘ fun y => (x,y)) z (basisVec i)
  rw [hd.fderiv]
  rfl

theorem compact_rect (hE : IsCompact E) (hT : IsCompact T) (ho : IsOpen S)
    (hs : S ⊆ T) (f : Plane × Plane → ℝ)
    (hf : ∀ p ∈ E ×ˢ T, ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ A, 0 < A ∧ ∀ x ∈ E, Rect S n A (slice f x) := by
  induction n generalizing f with
  | zero =>
    have hc : ContinuousOn f (E ×ˢ T) := fun p hp =>
      (hf p hp).continuousAt.continuousWithinAt
    obtain ⟨A,hA⟩ := (hE.prod hT).exists_bound_of_continuousOn hc
    exact ⟨|A|+1,by positivity,fun x hx z hz =>
      (hA (x,z) ⟨hx,hs hz⟩).trans (by linarith [le_abs_self A])⟩
  | succ n ih =>
    have hh (i : Fin 2) (p : Plane × Plane) (hp : p ∈ E ×ˢ T) :
        ContDiffAt ℝ ∞ (step i f) p :=
      ((hf p hp).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    obtain ⟨A,hA,ha⟩ := ih f hf
    obtain ⟨B,hB,hb⟩ := ih _ (hh 0)
    obtain ⟨C,hC,hc⟩ := ih _ (hh 1)
    refine ⟨max A (max B C),hA.trans_le (le_max_left _ _),?_⟩
    intro x hx
    refine ⟨fun z hz => ⟨((ha _ hx).val hz).trans (le_max_left _ _),?_⟩,?_⟩
    · have hp := hf (x,z) ⟨hx,hs hz⟩
      exact (hp.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    intro i
    have hu : Rect S n (max A (max B C)) (slice (step i f) x) := by
      fin_cases i
      · exact (hb _ hx).enlarge ((le_max_left _ _).trans (le_max_right _ _))
      exact (hc _ hx).enlarge ((le_max_right _ _).trans (le_max_right _ _))
    exact hu.congr ho fun z hz =>
      step_at ((hf _ ⟨hx,hs hz⟩).differentiableAt (by simp)) i

def annulus (U V : ℝ) := {z : Plane | U < ‖z‖ ∧ ‖z‖ < V}
def closedAnnulus (U V : ℝ) := {z : Plane | U ≤ ‖z‖ ∧ ‖z‖ ≤ V}

theorem annulus_open (U V : ℝ) : IsOpen (annulus U V) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem annulus_compact (U V : ℝ) : IsCompact (closedAnnulus U V) := by
  apply (isCompact_closedBall (0:Plane) V).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  exact fun z hz => mem_closedBall_zero_iff.mpr hz.2

theorem annulus_subset (U V : ℝ) : annulus U V ⊆ closedAnnulus U V :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

theorem annulus_finite (U V : ℝ) : volume (annulus U V) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt (measure_mono (annulus_subset U V))
    (annulus_compact U V).measure_lt_top)

theorem radial_clear (hx : ‖x‖ ≤ L) (hz : z ∈ closedAnnulus U V) :
    U-L ≤ ‖z-x‖ ∧ ‖z-x‖ ≤ V+L := by
  have hh := norm_add_le (z-x) x
  rw [sub_add_cancel] at hh
  exact ⟨by linarith [hz.1],(norm_sub_le _ _).trans (add_le_add hz.2 hx)⟩

theorem radial_rect (h : L < U) (V : ℝ) :
    ∃ A, 0 < A ∧ ∀ x : Plane, ‖x‖ ≤ L → Rect (annulus U V) 4 A (radialDist x) := by
  let f : Plane × Plane → ℝ := fun p => ‖p.2-p.1‖
  have hf (p : Plane × Plane)
      (hp : p ∈ closedBall (0:Plane) L ×ˢ closedAnnulus U V) : ContDiffAt ℝ ∞ f p := by
    have hh := (sub_pos.mpr h).trans_le
      (radial_clear (mem_closedBall_zero_iff.mp hp.1) hp.2).1
    exact (contDiffAt_norm ℝ (norm_pos_iff.mp hh)).comp p (contDiffAt_snd.sub contDiffAt_fst)
  obtain ⟨A,ha,hh⟩ := compact_rect (isCompact_closedBall _ _) (annulus_compact _ _)
    (annulus_open _ _) (annulus_subset _ _) f hf 4
  exact ⟨A,ha,fun x hx => hh x (mem_closedBall_zero_iff.mpr hx)⟩

theorem cutoff_rect (hχ : ContDiff ℝ ∞ χ) (U V : ℝ) :
    ∃ A, 0 < A ∧ Rect (annulus U V) 4 A χ ∧ Rect (annulus U V) 3 A (laplace χ) := by
  have hh : ContDiff ℝ ∞ (laplace χ) := by
    have h₂ := (hχ.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
    have h₃ (i : Fin 2) : ContDiff ℝ ∞
        (fun x => fderiv ℝ (fderiv ℝ χ) x (basisVec i) (basisVec i)) :=
      (h₂.clm_apply contDiff_const).clm_apply contDiff_const
    unfold laplace
    simp only [Fin.sum_univ_two]
    exact (h₃ 0).add (h₃ 1)
  have aux (f : ScalarField) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
      ∃ A, 0 < A ∧ Rect (annulus U V) n A f := by
    obtain ⟨A,ha,hu⟩ := compact_rect (isCompact_singleton (x:=(0:Plane)))
      (annulus_compact U V) (annulus_open U V) (annulus_subset U V)
      (fun p => f p.2) (fun _ _ => (hf.comp contDiff_snd).contDiffAt) n
    exact ⟨A,ha,hu 0 (mem_singleton _)⟩
  obtain ⟨A,ha,h₁⟩ := aux χ hχ 4
  obtain ⟨B,hb,h₂⟩ := aux _ hh 3
  exact ⟨max A B,ha.trans_le (le_max_left _ _),h₁.enlarge (le_max_left _ _),
    h₂.enlarge (le_max_right _ _)⟩

#print axioms radial_rect
#print axioms cutoff_rect
end Helmholtz.Simple.Upper.Defect.Shell
end

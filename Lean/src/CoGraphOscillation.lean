import CoGradientField

/-! Paper 4.3, 928–930. Compact graph estimate with arbitrary order.
K, the phase and the amplitude are all fixed before selecting frequency.
No bound on an oscillatory integral appears among the hypotheses. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (P × Plane)} {Y : P → Velocity} {f : P → Amplitude}

theorem graph_oscillation {ψ : P → ScalarField}
    (hd : DivergenceRule) (hk : IsCompact K)
    (hp : smoothOnGraph K ψ) (hf : smoothOnGraph K f)
    (hn : ∀ z ∈ K, fderiv ℝ (ψ z.1) z.2 ≠ 0)
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : P) (S : Set Plane),
      IsOpen S → (∀ y ∈ S, (p,y) ∈ K) → tsupport (f p) ⊆ S →
      ∀ h : ℝ, 0 < h →
        ‖phaseIntegral S (1/h) (ψ p) (f p)‖ ≤ C*h^n := by
  let Y := fun p ↦ descent (ψ p)
  have hy : smoothOnGraph K Y := descent_smooth hp hn
  obtain ⟨B,hb,hf'⟩ := compact_jets hk hy hf n
  obtain ⟨A,ha,hd'⟩ := compact_jets hk hy (div_smooth hy) (n-1)
  let D := Prod.snd '' K
  have hD : IsCompact D := hk.image continuous_snd
  let C := partsCost n (max 1 A) * B * (volume D).toReal
  have hz : 0 ≤ partsCost n (max 1 A) := parts_nonneg _ (by positivity)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by linarith,?_⟩
  intro p S ho hs ht h hh
  have hsub : S ⊆ D := fun y hy' ↦ ⟨(p,y),hs y hy',rfl⟩
  have hfin := hD.measure_lt_top (μ:=volume)
  have hfin' := (measure_mono hsub).trans_lt hfin
  have h₁ : ContDiffOn ℝ 1 (normalizedField (Y p) (fun _ ↦ 1)) S := by
    have he : normalizedField (Y p) (fun _ ↦ 1) = Y p := by funext; simp [normalizedField]
    rw [he]
    exact fun y hys ↦ ((hy.slice (hs y hys)).of_le (by simp)).contDiffWithinAt
  have h₂ : ContDiffOn ℝ 1 (ψ p) S :=
    fun y hys ↦ ((hp.slice (hs y hys)).of_le (by simp)).contDiffWithinAt
  have h₃ : ∀ y ∈ S, (1:ℝ) * transport (Y p) (ψ p) y = 1 :=
    fun y hys ↦ (one_mul _).trans (descent_identity (hn _ (hs y hys)))
  have hfc : HasCompactSupport (f p) :=
    hD.of_isClosed_subset (isClosed_tsupport _) (ht.trans hsub)
  have hi := nonstationary (n:=n) (k:=1/h) hd ho hfin'.ne h₁ h₂ h₃
    (show 0 ≤ max 1 A by positivity) hb.le
    ((unit_weight (Y p) S (n-1)).increase (le_max_left 1 A))
    ((hd' p S hs).increase (le_max_right 1 A)) (hf' p S hs) hfc ht (by positivity)
  rw [one_div,inv_pow,div_inv_eq_mul] at hi
  rw [one_div]
  apply hi.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hh.le _)
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne (measure_mono hsub))
    (mul_nonneg hz hb.le)).trans (show C ≤ C+1 by linarith)

#print axioms graph_oscillation
end Helmholtz.Paper.Window
end

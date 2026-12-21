import Helmholtz.P1S4Selection

/-! Lemmas 4.2 and 4.7, C. If two smoothings converge to the
same reference in local C¹, both flows converge to the same
continuous group on every bounded positive-momentum window. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Selection
namespace Helmholtz.P1S4Reference

def Approaches (m : ℝ → Plane → ℝ) (a : Plane → ℝ) : Prop :=
  ∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K,
      |m h x - a x| + ‖fderiv ℝ (m h) x - fderiv ℝ a x‖ < ε

def Close (Ψ : ℝ → Flow) (Φ : Flow) : Prop :=
  ∀ R T l d : ℝ, 0 ≤ T → 0 < l → 0 < d → ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ z : Phase, ‖z‖ ≤ R → l ≤ ‖z.2‖ → ∀ t, |t| ≤ T →
      dist (Ψ h t z) (Φ t z) ≤ d/2

variable {m n : ℝ → Plane → ℝ} {a : Plane → ℝ} {Ψ : ℝ → Flow} {Φ : Flow}

theorem bounds (hm : Smoothing m) (hl : Approaches m a) :
    ∃ c D : ℝ, 0 < c ∧ ∀ x, c ≤ a x ∧ a x ≤ D := by
  obtain ⟨c,D,hc,_,h₁⟩ := hm.1
  refine ⟨c,D,hc,?_⟩
  intro x
  have hv : Tendsto (fun h => m h x) (𝓝[>] (0:ℝ)) (𝓝 (a x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hl {x} isCompact_singleton ε he] with h h₂
    rw [Real.dist_eq]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (h₂ x (mem_singleton x))
  exact isClosed_Icc.mem_of_tendsto hv (h₁.mono fun _ h => h.2 x)

theorem fixed {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝[>] 0))
    (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x)
    (hm : Smoothing m) (hu : LimitUniqueness m) (hl : Approaches m a)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΦ : Continuous (Function.uncurry Φ)) (hf : ∀ z, Trajectory a z (fun t => Φ t z)) :
    Close Ψ Φ := by
  intro R T l d hT hl' hd
  obtain ⟨c,D,hc,_,h₁⟩ := hm.1
  obtain ⟨S,δ,hS,hδ,h₂⟩ := P1S4Stable.compact m hu σ a hσ ha hp
    (fun K hk ε he => hσ.eventually (hl K hk ε he)) Φ hΦ hf (D:=D) (R:=R) hc hT hl' hd
  filter_upwards [h₁,hΨ,hl S hS δ hδ] with h h₃ h₄ h₅ z hz h₆ t ht
  exact h₂ (m h) (h₃.1.differentiable (by simp)) (fun x => (h₃.2 x).1)
    (fun x => (h₃.2 x).2) h₅ z hz h₆ _ (h₄ z) t ht

theorem common (ha : ContDiff ℝ 1 a)
    (hm : Smoothing m) (hn : Smoothing n) (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hl : Approaches m a) (hk : Approaches n a) {Ξ : ℝ → Flow}
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΞ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Ξ h t z)) :
    ∃ Φ : Flow, Continuous (Function.uncurry Φ) ∧
      (∀ s r x, Φ s (Φ r x) = Φ (s+r) x) ∧
      (∀ s x, Φ s (flip x) = flip (Φ (-s) x)) ∧
      (∀ z : Phase, z.2 ≠ 0 → ∃ E : ℝ, 0 < E ∧ ∀ s, ‖(Φ s z).2‖^2 / a (Φ s z).1 = E) ∧
      Close Ψ Φ ∧ Close Ξ Φ := by
  obtain ⟨c,D,hc,h₁⟩ := bounds hm hl
  have hp (x) := hc.trans_le (h₁ x).1
  let σ := fun j : ℕ => 1/((j:ℝ)+1)
  have hσ : Tendsto σ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (show (0:ℝ) < 1/((j:ℝ)+1) by positivity)⟩
  have huniq := P1S4Flow.entire (ha.differentiable one_ne_zero) hp
    (hu σ a hσ ha hp (fun K hK ε he => hσ.eventually (hl K hK ε he)))
  obtain ⟨Φ,hf,hΦ,hadd,hrev,henergy⟩ :=
    P1S4Flow.build ha hc (fun x => (h₁ x).1) (D:=D) (fun x => (h₁ x).2) huniq
  exact ⟨Φ,hΦ,hadd,hrev,henergy,fixed hσ ha hp hm hu hl hΨ hΦ hf,
    fixed hσ ha hp hn hv hk hΞ hΦ hf⟩

#print axioms bounds
#print axioms fixed
#print axioms common
end Helmholtz.P1S4Reference
end

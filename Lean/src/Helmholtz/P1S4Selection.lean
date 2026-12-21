import Helmholtz.P1S4Compact
import Helmholtz.P1S4Flow
import Helmholtz.P1S4Stable

/-! Lemma 4.2, lines 845–891, C. Every positive small-parameter
sequence admits a common C¹ and flow subsequence. This suffices for
uniform estimates even if the constants depend on the limit. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.Data
open scoped Topology
namespace Helmholtz.P1S4Selection

theorem upgrade (R : ℝ → ℝ → Prop)
    (hm : ∀ h, 0 < h → ∀ A B, A ≤ B → R h A → R h B)
    (hs : ∀ σ : ℕ → ℝ, Tendsto σ atTop (𝓝[>] 0) →
      ∃ (ψ : ℕ → ℕ) (L : ℝ), StrictMono ψ ∧ 0 < L ∧ ∀ᶠ j in atTop, R (σ (ψ j)) L) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), R h L := by
  by_contra bad
  have H (j : ℕ) : ∃ h : ℝ, 0 < h ∧ h < 1/((j:ℝ)+1) ∧ ¬ R h ((j:ℝ)+1) := by
    by_contra! hn
    apply bad
    refine ⟨(j:ℝ)+1,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1/((j:ℝ)+1) by positivity))] with h h0 h1
    exact hn h h0 h1
  choose σ hσ using H
  have ht : Tendsto σ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (hσ i).1.le) (fun i => (hσ i).2.1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun i => (hσ i).1⟩
  obtain ⟨ψ,L,hψ,_,hR⟩ := hs σ ht
  obtain ⟨j,hj,hg⟩ := (hR.and (hψ.tendsto_atTop.eventually (eventually_ge_atTop ⌈L⌉₊))).exists
  have hl : L ≤ (ψ j:ℝ)+1 := (Nat.le_ceil L).trans
    ((Nat.cast_le.mpr hg).trans (le_add_of_nonneg_right one_pos.le))
  exact (hσ (ψ j)).2.2 (hm _ (hσ (ψ j)).1 _ _ hl hj)

def Limit (m : ℝ → Plane → ℝ) (σ : ℕ → ℝ) (a : Plane → ℝ) : Prop :=
  Tendsto σ atTop (𝓝[>] 0) ∧ ContDiff ℝ 1 a ∧ (∀ x, 0 < a x) ∧
    ∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (σ j) x - a x| + ‖fderiv ℝ (m (σ j)) x - fderiv ℝ a x‖ < ε

def Flows (σ : ℕ → ℝ) (a : Plane → ℝ) (Ψ : ℝ → ℝ → Pair → Pair)
    (Φ : ℝ → Pair → Pair) : Prop :=
  Continuous (Function.uncurry Φ) ∧ (∀ z, Trajectory a z (fun t => Φ t z)) ∧
  (∀ s r x, Φ s (Φ r x) = Φ (s+r) x) ∧
  (∀ s x, Φ s (P1Path.flip x) = P1Path.flip (Φ (-s) x)) ∧
  (∀ z : Pair, z.2 ≠ 0 → ∃ E : ℝ, 0 < E ∧ ∀ s, ‖(Φ s z).2‖^2 / a (Φ s z).1 = E) ∧
  ∀ R T r ε : ℝ, 0 ≤ T → 0 < r → 0 < ε → ∀ᶠ j in atTop,
    ∀ z : Pair, ‖z‖ ≤ R → r ≤ ‖z.2‖ → ∀ t, |t| ≤ T → dist (Ψ (σ j) t z) (Φ t z) ≤ ε/2

theorem selection (m : ℝ → Plane → ℝ) (hs : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝[>] 0)) :
    ∃ (ψ : ℕ → ℕ) (a : Plane → ℝ) (Φ : ℝ → Pair → Pair),
      StrictMono ψ ∧ Limit m (σ ∘ ψ) a ∧ Flows (σ ∘ ψ) a Ψ Φ := by
  obtain ⟨ψ,a,c,D,hψ,ha,hc,hb,hlim⟩ := P1S4Compact.sequence m hs σ hσ
  have ht := hσ.comp hψ.tendsto_atTop
  have hp (x) := hc.trans_le (hb x).1
  have huniq := P1S4Flow.entire (ha.differentiable one_ne_zero) hp (hu _ _ ht ha hp hlim)
  obtain ⟨Φ,hf,hΦ,hadd,hrev,henergy⟩ :=
    P1S4Flow.build ha hc (fun x => (hb x).1) (D:=D) (fun x => (hb x).2) huniq
  refine ⟨ψ,a,Φ,hψ,⟨ht,ha,hp,hlim⟩,hΦ,hf,hadd,hrev,henergy,?_⟩
  intro R T r ε hT hr he
  exact P1S4Stable.along m hu _ a ht ha hp hlim Φ hΦ hf hs Ψ hΨ hT hr he

#print axioms upgrade
#print axioms selection
end Helmholtz.P1S4Selection
end

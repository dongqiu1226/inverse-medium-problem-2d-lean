import Helmholtz.P1S4Support
import Helmholtz.P1S4KernelRows
import Helmholtz.P1S4RowLocal
import Helmholtz.P1S4ZeroRapid

/-! Lemma 4.2, C. Direct estimate for phase-space cutoff pairs.
For the zeroth derivative, a fixed bound on the uncut operator
suffices. In particular no graph estimates for point sources
are used in this alternative. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Rows ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.P1S4Mean

def localized (B D : ℝ → Op) (A : ℝ → ℝ → Op) (h t : ℝ) :=
  B h ∘L A h t ∘L (D h)†

structure PairData (T d : ℝ) (p q : Pair) (b c : Kernel)
    (B D : ℝ → Op) (A : ℝ → ℝ → Op) (W : ℝ → ℝ → Pair → ℂ) : Prop where
  cutoffB : Cutoff b B
  cutoffD : Cutoff c D
  localB : ∀ᶠ h in 𝓝[>] (0:ℝ), Local b q d h
  localD : ∀ᶠ h in 𝓝[>] (0:ℝ), Local c p d h
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ‖A h t‖ ≤ C
  actual : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
    Continuous (W h t) ∧ Represents (localized B D A h t) (W h t)

variable {T d : ℝ} {p q : Pair} {b c : Kernel} {B D : ℝ → Op}
  {A : ℝ → ℝ → Op} {W : ℝ → ℝ → Pair → ℂ}

theorem PairData.polynomial (H : PairData T d p q b c B D A W) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      (∀ z, ‖W h t z‖ ≤ C*(h^2)⁻¹) ∧
      (∀ z w, ‖W h t z-W h t w‖ ≤ L*(h^3)⁻¹ * dist z w) ∧
      (∀ x y, W h t (x,y) ≠ 0 → dist q.1 x ≤ d ∧ dist p.1 y ≤ d) := by
  obtain ⟨U,L,hu,hl,h₁⟩ := row_bounds H.cutoffB H.localB
  obtain ⟨V,M,hv,hm,h₂⟩ := row_bounds H.cutoffD H.localD
  obtain ⟨C,hc,h₃⟩ := H.bounded
  refine ⟨U*V*C,(L*V+U*M)*C,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃,H.actual,concentrate H.cutoffB,
    concentrate H.cutoffD,H.localB,H.localD] with h hh hb hd hA hW h₄ h₅ h₆ h₇ t ht
  have hp : 0 < h := hh
  obtain ⟨hc',hr⟩ := hW t ht
  have hk := kernel hc' hr hb hd (by positivity) (by positivity) (by positivity)
    (by positivity) (hA t ht)
  refine ⟨fun z => (hk.1 z).trans_eq (by ring),fun z w => (hk.2 z w).trans_eq (by ring),?_⟩
  exact support hc' hr (h₄ q d h₆) (h₅ p d h₇)

theorem PairData.lipschitz (H : PairData T d p q b c B D A W) : LipschitzBudget W T := by
  obtain ⟨_,L,_,hl,h₁⟩ := H.polynomial
  exact ⟨3,L,hl,h₁.mono fun _ h t ht => (h t ht).2.1⟩

theorem PairData.point_rapid (H : PairData T d p q b c B D A W) {sep : ℝ → ℝ → Prop}
    (ha : P1S4Kernel.Rapid (localized B D A) sep T) : PointRapid W sep T :=
  rapid ha H.actual H.lipschitz

#print axioms PairData.polynomial
#print axioms PairData.lipschitz
#print axioms PairData.point_rapid
end Helmholtz.P1S4Mean
end

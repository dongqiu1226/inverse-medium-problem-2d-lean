import HourPriorEntry
import CnGeodesicTheorem
import Helmholtz.P1S4Compact

/-!
Lines 174–180, Lemma 2.1 and Appendix A. The escape hypothesis is a
condition on complete unit-speed geodesics for each C¹ limit. Neither a
uniform time of flight nor a convex multiplier is part of that hypothesis.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace
open Helmholtz.Concentration.Shortening.Rounding.Evolution
open Helmholtz.WaveWindow.Control
namespace Helmholtz.HourD

/-- Bounded form of the classical subcritical Sobolev embedding used in
Appendix A. The exponent is 1/4 < 5/2 − 1 − dim(ℝ²)/2. -/
def BoundedEmbedding : Prop :=
  ∀ M : ℝ, ∃ L : ℝ, 0 < L ∧ ∀ f : Plane → ℝ,
    Continuous f → HasCompactSupport f → Sobolev (5/2) (lifted f) M →
      ContDiff ℝ 1 f ∧ ∀ x y,
        |f x - f y| ≤ L * ‖x-y‖^(1/4:ℝ) ∧
        ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x-y‖^(1/4:ℝ)

theorem BoundedEmbedding.single (h : BoundedEmbedding) : HolderEmbedding := by
  intro f M hc hs hf
  obtain ⟨L,hL,h⟩ := h M
  obtain ⟨hd,he⟩ := h f hc hs hf
  exact ⟨hd,L,hL,he⟩

/-- Classical inputs used by the existing Appendix A proof. All the
predicates here are for general equations, curves or test functions. -/
structure OpticalFacts : Prop where
  peano : LinearPeano
  shortening : SurfaceTheorem
  tube : SignedCollar
  inversion : Inversion
  plancherel : Plancherel
  partialFourier : PartialSchwartz
  derivative : Differentiation
  convolution : Convolution
  mollifier : SmoothDerivative
  embedding : BoundedEmbedding
  composition : SmoothComposition

def Escapes (A : Set Medium) : Prop :=
  ∀ m : Plane → ℝ, ContDiff ℝ 1 m →
    (∃ u : ℕ → Medium, (∀ i, u i ∈ A) ∧ convergesC1 (fun i => (u i).n) m) →
      Concentration.Shortening.Rounding.Coarse.Nontrapping m

theorem OpticalFacts.local_potential (o : OpticalFacts) {A : Set Medium}
    {m : Plane → ℝ} {a b M : ℝ} (ha : 0 < a) (hb : ∀ x, a ≤ m x ∧ m x ≤ b)
    (hf : flatOutside m 1) (hc : MetricClass m M)
    (he : Escapes A) (hd : ContDiff ℝ 1 m) {u : ℕ → Medium}
    (hu : ∀ i, u i ∈ A) (ht : convergesC1 (fun i => (u i).n) m) :
    LocalPotential m := by
  obtain ⟨_,_,hv⟩ := lemma_2_1 o.peano o.shortening o.tube o.inversion o.plancherel
    o.partialFourier o.derivative o.convolution o.mollifier o.embedding.single o.composition
    ha (fun x => (hb x).1) (fun x => (hb x).2) hf hc
  exact hv (he m hd ⟨u,hu,ht⟩)

theorem exterior (u : Medium) : flatOutside u.n 1 := fun x hx => u.exterior x hx.le

theorem limit_value {u : ℕ → Plane → ℝ} {m : Plane → ℝ} (ht : convergesC1 u m) (x : Plane) :
    Tendsto (fun i => u i x) atTop (𝓝 (m x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact (hi x).1.trans_lt (half_lt_self hε)

theorem limit_derivative {u : ℕ → Plane → ℝ} {m : Plane → ℝ} (ht : convergesC1 u m) (x : Plane) :
    Tendsto (fun i => fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ m x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with i hi
  rw [dist_eq_norm]
  exact (hi x).2.trans_lt (half_lt_self hε)

theorem flat_limit {u : ℕ → Medium} {m : Plane → ℝ}
    (ht : convergesC1 (fun i => (u i).n) m) : flatOutside m 1 := by
  intro x hx
  exact tendsto_nhds_unique (limit_value ht x)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((u i).exterior x hx.le).symm))

/-- Support turns convergence on compact sets into convergence for the
global C¹ norm with both value and differential controlled. -/
theorem compact_to_global {u : ℕ → Medium} {m : Plane → ℝ}
    (hc : ∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x ∈ K, |(u i).n x-m x| + ‖fderiv ℝ (u i).n x-fderiv ℝ m x‖ < ε) :
    convergesC1 (fun i => (u i).n) m := by
  have hf : flatOutside m 1 := by
    intro x hx
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨i,hi⟩ := (hc _ (isCompact_singleton (x := x)) δ hδ).exists
    have hh := hi x (mem_singleton _)
    rw [(u i).exterior x hx.le,abs_sub_comm] at hh
    linarith [norm_nonneg (fderiv ℝ (u i).n x-fderiv ℝ m x)]
  intro ε hε
  filter_upwards [hc _ (isCompact_closedBall (0:Plane) 1) ε hε] with i hi
  intro x
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · have hb := hi x (by simpa [Metric.mem_closedBall] using hx)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb.le,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hb.le⟩
  · simp [(u i).exterior x hx.le,hf x hx,(exterior (u i)).deriv hx,hf.deriv hx,hε.le]

theorem extract {A : Set Medium} {a b B L : ℝ} (ha : 0 < a)
    (hb : ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hd : ∀ u ∈ A, ContDiff ℝ 1 u.n)
    (hg : ∀ u ∈ A, ∀ x, ‖fderiv ℝ u.n x‖ ≤ B)
    (hh : ∀ u ∈ A, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ L*‖x-y‖^(1/4:ℝ))
    (u : ℕ → Medium) (hu : ∀ i, u i ∈ A) :
    ∃ (φ : ℕ → ℕ) (m : Plane → ℝ), StrictMono φ ∧ ContDiff ℝ 1 m ∧
      (∀ x, a ≤ m x ∧ m x ≤ b) ∧ convergesC1 (fun i => (u (φ i)).n) m := by
  obtain ⟨φ,m,hφ,hm,hb',ht⟩ := P1S4Compact.extract (F := fun i => (u i).n)
    ha hB hL (fun i => (hd _ (hu i)).differentiable one_ne_zero)
    (fun i => hb _ (hu i)) (fun i => hg _ (hu i)) (fun i => hh _ (hu i))
  exact ⟨φ,m,hφ,hm,hb',compact_to_global (u := u ∘ φ) ht⟩

#print axioms compact_to_global
#print axioms extract
end Helmholtz.HourD
end

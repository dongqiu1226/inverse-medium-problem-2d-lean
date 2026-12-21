import NextA1Algebra

/-! Specialize the ordinary symbol rules to the generators of §4.2.
Differentiating a varying cutoff is done before invoking any static
product rule. In particular its quantization is justified for h > 0. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior Helmholtz.P1S4Evolution
open scoped ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard

variable {m : ℝ → Plane → ℝ} {Q : Quantizer}

def atom (m : ℝ → Plane → ℝ) (f : Letter) : Collection :=
  fun h X S => ∃ T, Acts m h f X T ∧ S = closure T

theorem Algebra.fixed (g : Algebra Q) (a : Pair → ℝ)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) (flip : Bool) :
    Expands Q (Chart (fun _ => a) {0} flip) := by
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.exists_norm_le
  apply g.chart (fun _ => a) {0} flip isCompact_singleton (ha.comp contDiff_snd)
  refine ⟨R,fun _ _ => ⟨ha,?_⟩⟩
  intro z hz
  by_contra hn
  exact hz.not_ge (hR z (subset_tsupport _ hn))

theorem complement_support (a : Pair → ℝ) :
    closure {z | a z ≠ 1} = tsupport (fun z => 1 - a z) := by
  change _ = closure (Function.support _)
  congr 1
  ext z
  change a z ≠ 1 ↔ 1 - a z ≠ 0
  rw [Ne,Ne,sub_eq_zero,eq_comm]

theorem Algebra.variableTest (g : Algebra Q) (A : Family) :
    Expands Q (atom m (.family A)) := by
  have h := g.chart A.freeze.raw A.freeze.K A.complement A.freeze.compact
    A.freeze.smooth A.freeze.finite
  apply h.restrict
  rintro t _ X S ⟨T,hT,rfl⟩
  obtain ⟨θ,s,hθ,rfl,rfl⟩ := hT
  exact ⟨(θ,s),hθ,rfl,rfl⟩

theorem Algebra.difference (g : Algebra Q) (A : Family) :
    Expands Q (atom m (.diff A)) := by
  have h := g.chart A.freeze.raw A.freeze.K (!A.complement) A.freeze.compact
    A.freeze.smooth A.freeze.finite
  apply h.restrict
  rintro t _ X S ⟨T,hT,rfl⟩
  obtain ⟨θ,s,hθ,rfl,rfl⟩ := hT
  refine ⟨(θ,s),hθ,?_,?_⟩
  · cases he : A.complement <;> simp [Family.quant,Family.freeze,he]
  rw [complement_support]
  cases he : A.complement <;> simp [Family.test,Family.freeze,he]

theorem Algebra.derivative (g : Algebra Q) (A : Family) :
    Expands Q (atom m (.derivative A)) := by
  obtain ⟨R,hR⟩ := A.uniform_near
  let a := fun y : Index => A.dt y.1 y.2
  have ha : ∀ y ∈ A.freeze.K, Limited R (a y) := by
    intro y hy
    have hi := hR y.1 y.2 hy
    exact A.dt_limited ((continuous_const.prodMk continuous_id).continuousAt.eventually hi)
  apply (g.chart a A.freeze.K false A.freeze.compact A.dt_smooth ⟨R,ha⟩).enlarge
  rintro t ht X S ⟨T,hT,rfl⟩
  obtain ⟨θ,s,hθ,rfl,rfl⟩ := hT
  rw [closure_univ,A.rate_eq ht hθ.1]
  exact ⟨isClosed_univ,tsupport (a (θ,s)),subset_univ _,(θ,s),hθ,rfl,rfl⟩

theorem Algebra.atom (g : Algebra Q) (hm : UniformMetric m) (f : Letter) :
    Expands Q (Standard.atom m f) := by
  induction f with
  | compact a ha hk =>
    apply (g.fixed a ha hk false).restrict
    rintro t _ X S ⟨T,hT,rfl⟩
    exact ⟨0,mem_singleton _,hT.1,by rw [hT.2]; rfl⟩
  | cutoff b B hb =>
    apply (g.cutoff b B hb).restrict
    rintro t _ X S ⟨T,hT,rfl⟩
    exact ⟨hT.1,by rw [hT.2,(isClosed_tsupport _).closure_eq]⟩
  | energy χ hχ =>
    apply (g.spectral m (elliptic hm) χ hχ).enlarge
    rintro t _ X S ⟨T,hT,rfl⟩
    exact ⟨isClosed_closure,T,subset_closure,hT.1,hT.2⟩
  | clock χ p =>
    apply (g.smoothSpectral m (elliptic hm) p.q).restrict
    rintro t _ X S ⟨T,hT,rfl⟩
    exact ⟨hT.1,by rw [hT.2,closure_univ]⟩
  | family A => exact g.variableTest A
  | derivative A => exact g.derivative A
  | adj f ih =>
    apply (g.adjoint _ ih).restrict
    rintro t _ X S ⟨T,hT,rfl⟩
    obtain ⟨Y,hY,hX⟩ := hT
    exact ⟨Y,⟨T,hY,rfl⟩,hX⟩
  | diff A => exact g.difference A
  | fixedDiff a ha hk =>
    apply (g.fixed a ha hk true).restrict
    rintro t _ X S ⟨T,hT,rfl⟩
    exact ⟨0,mem_singleton _,hT.1,by rw [hT.2]; exact complement_support a⟩

end Helmholtz.StaticConstruction.Standard
end

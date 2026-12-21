import FinishB1Chart

/-! Joint continuity in the compactified C⁴ family. The parameter is
not assumed differentiable. Spatial and velocity derivatives use a
Banach-space extension near each actual pair. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Flow
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleDisc SimpleFamily)
open Helmholtz.Interfaces.RayForms (PhaseState canonical_solution phasePath)
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Pencil
open scoped Topology ContDiff
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {R : ℝ}

theorem family_floor (hs : SimpleFamily S) (hne : S.Nonempty) :
    ∃ b : Floor, ∀ a, b.agrees (familyCode hs a) (media hs a) := by
  obtain ⟨c,hc,_,h⟩ := uniform_positive hs hne
  let b : Floor := ⟨c,hc⟩
  exact ⟨b,fun a => b.agrees_code (media_spec hs a).2.2.1 (h a)⟩

theorem velocity_chart (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) {z : Param S × Joint} (hz : z.2 ∈ openPairs R) :
    Chart (familyCode hs) 3 (fun k => Function.uncurry (velocity (media hs k))) z := by
  obtain ⟨b,hb⟩ := family_floor hs hne
  obtain ⟨V,hV,h⟩ := local_velocity (hb z.1) (hd z.1) hz
  have hc : Continuous (embed (E:=Joint) (familyCode hs)) :=
    ((code_cont hs).comp continuous_fst).prodMk continuous_snd
  refine ⟨V,hV,?_⟩
  filter_upwards [(hc.tendsto z).eventually h] with w hw
  exact (hw _ (hd w.1) (hb w.1)).symm

theorem velocity_joint (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) :
    ContinuousOn (fun z : Param S × Joint => velocity (media hs z.1) z.2.1 z.2.2)
      (univ ×ˢ openPairs R) := by
  intro z hz
  exact ((velocity_chart hs hne hd (z:=z) hz.2).continuous (code_cont hs)).continuousWithinAt

theorem velocity_derivative_joint (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) :
    ContinuousOn (fun z : Param S × Joint =>
      fderiv ℝ (Function.uncurry (velocity (media hs z.1))) z.2) (univ ×ˢ openPairs R) := by
  intro z hz
  have h := velocity_chart hs hne hd (z:=z) hz.2
  exact ((h.deriv (code_cont hs) (s:=2) (by norm_num)).continuous
    (code_cont hs)).continuousWithinAt

theorem velocity_jets_joint (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) (i : ℕ) (hi : i ≤ 3) :
    ContinuousOn (fun z : Param S × Joint =>
      iteratedFDeriv ℝ i (Function.uncurry (velocity (media hs z.1))) z.2)
      (univ ×ˢ openPairs R) := by
  intro z hz
  exact ((velocity_chart hs hne hd (z:=z) hz.2).jets (code_cont hs)
    i (by exact_mod_cast hi)).continuousWithinAt

theorem phase_chart (hs : SimpleFamily S) (hne : S.Nonempty) (z : Param S × PhaseState) :
    Chart (familyCode hs) 3 (phasePath hs) z := by
  obtain ⟨b,hb⟩ := family_floor hs hne
  obtain ⟨V,hV,h⟩ := b.local_flow (hb z.1) (media_spec hs z.1).2.1 z.2
  have hc : Continuous (embed (E:=PhaseState) (familyCode hs)) :=
    ((code_cont hs).comp continuous_fst).prodMk continuous_snd
  refine ⟨V,hV,?_⟩
  filter_upwards [(hc.tendsto z).eventually h] with w hw
  rw [hw _ (media_spec hs w.1).2.1 (hb w.1)]
  ext1 t
  change _ = traceRay (media hs w.1) _ _ t
  rw [traceRay_unique (media_spec hs w.1).2.1.2.1 (canonical_solution hs w.1 _ _)] <;> rfl

theorem phase_jets_joint (hs : SimpleFamily S) (hne : S.Nonempty) (i : ℕ) (hi : i ≤ 3) :
    Continuous (fun z : Param S × PhaseState => iteratedFDeriv ℝ i (phasePath hs z.1) z.2) :=
  continuous_iff_continuousAt.mpr fun z =>
    (phase_chart hs hne z).jets (code_cont hs) i (by exact_mod_cast hi)

#print axioms velocity_derivative_joint
#print axioms velocity_jets_joint
#print axioms phase_jets_joint
end Helmholtz.Simple.Upper.Incoming.Boundary.Flow
end

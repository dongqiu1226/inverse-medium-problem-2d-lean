import FinishB1Weights

/-! Pull back the Gaussian curvature by the full endpoint phase
path. Continuity into the sup norm on [0,1] is retained through the
two spatial derivatives needed by the Jacobi equation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleDisc SimpleFamily)
open Helmholtz.Interfaces.RayForms (PhaseState)
open Helmholtz.P1S5Prior (Param media media_spec)
open Helmholtz.P1S5Polar (Polar Joint)
open Helmholtz.WFB1.Paths (compose_regular)
open Flow (openPairs open_pairs)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

namespace Floor
variable (b : Floor)

def phaseCurvature : C(Initial,ℝ) :=
  ⟨fun z => b.curvature (z.1,z.2.1),
    b.curvature_smooth.continuous.comp (continuous_fst.prodMk continuous_snd.fst)⟩

theorem phaseCurvature_smooth :
    ContDiff ℝ 2 (b.phaseCurvature.comp : C(I,Initial) → C(I,ℝ)) := by
  have h : ContDiff ℝ 2 b.phaseCurvature :=
    b.curvature_smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  simpa using compose_regular 2 b.phaseCurvature (by simpa using h)

theorem profile_eq {u : Model} {n : Medium} {T : ℝ} {p : Polar}
    (hu : b.agrees u n) (hd : SimpleDisc n T) (hn : ContDiff ℝ 4 n.n)
    (hp : ends p ∈ openPairs T) :
    profile n p = b.phaseCurvature.comp (join (u,joined hd (ends p))) := by
  ext1 t
  change Boundary.curvature n p.1 (endPoint p) t = b.curvature (u,(joined hd (ends p) t).1)
  have h : ValidPair n T p.1 (endPoint p) := Flow.valid hd hp
  rw [b.curvature_actual hu,joined_actual hd hp t,h.curvature_eq hn t] <;> rfl
end Floor

variable {S : Set Medium} {T : ℝ} {p : Polar}

theorem profile_chart (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) T) (hp : ends p ∈ openPairs T) (k : Param S) :
    Chart (familyCode hs) 2 (fun i => profile (media hs i)) (k,p) := by
  obtain ⟨b,hb⟩ := Flow.family_floor hs hne
  obtain ⟨W,hW,he⟩ := local_joined (hb k) (hd k) hp
  let g : Input → Model × Joint := fun z => (z.1,ends z.2)
  let G := fun z : Input => b.phaseCurvature.comp (join (z.1,W (g z)))
  have hg : ContDiff ℝ 2 g :=
    contDiff_fst.prodMk ((ends_smooth.of_le (by norm_num)).comp contDiff_snd)
  have hw : ContDiffAt ℝ 2 (W ∘ g) (familyCode hs k,p) :=
    (hW.of_le (by norm_num : (2:ℕ∞ω) ≤ 3)).comp (f:=g) _ hg.contDiffAt
  have hj : ContDiff ℝ 2 (join (A:=Model) (B:=PhaseState) : Model × C(I,PhaseState) → C(I,Initial)) :=
    ContinuousLinearMap.contDiff _
  refine ⟨G,b.phaseCurvature_smooth.contDiffAt.comp _
    (hj.contDiffAt.comp _ (contDiffAt_fst.prodMk hw)),?_⟩
  have hc : Continuous (fun z : Param S × Polar => (familyCode hs z.1,ends z.2)) :=
    ((code_cont hs).comp continuous_fst).prodMk (ends_smooth.continuous.comp continuous_snd)
  filter_upwards [(hc.tendsto (k,p)).eventually he,
    ((ends_smooth.continuous.comp continuous_snd).tendsto (k,p)).eventually
      ((open_pairs _).mem_nhds hp)] with z hz ht
  change profile (media hs z.1) z.2 = b.phaseCurvature.comp
    (join (familyCode hs z.1,W (familyCode hs z.1,ends z.2)))
  rw [hz _ (hd z.1) (hb z.1)]
  exact b.profile_eq (hb z.1) (hd z.1) (media_spec hs z.1).2.2.1 ht

#print axioms profile_chart
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end

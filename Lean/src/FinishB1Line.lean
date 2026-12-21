import FinishB1Launch

/-! A smooth line in the coefficient model gives a simultaneous
three-derivative branch of the endpoint velocity and of the entire
phase path. The local identification does not require simplicity
at any parameters outside the given line. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Interfaces.RayForms.OpticalPath (Path)
open Helmholtz.P1S5Polar (Joint)
open Flow (openPairs open_pairs)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {n : Medium} {u : Model} {p : Joint} {b : Floor}

def joined (hd : SimpleDisc n R) (p : Joint) : Path :=
  track hd (p.1,vel n p)

theorem joined_actual (hd : SimpleDisc n R) (hp : p ∈ openPairs R) (t : I) :
    joined hd p t = Boundary.link n p.1 p.2 t := by
  change traceRay n p.1 (velocity n p.1 p.2) t = _
  rw [traceRay_unique hd.2.1 (Flow.valid hd hp).sol]

theorem local_joined (hu : b.agrees u n) (hd : SimpleDisc n R) (hp : p ∈ openPairs R) :
    ∃ W : Model × Joint → Path, ContDiffAt ℝ 3 W (u,p) ∧
      ∀ᶠ z in 𝓝 (u,p), ∀ m : Medium, ∀ d : SimpleDisc m R,
        b.agrees z.1 m → W z = joined d z.2 := by
  obtain ⟨V,hV,h⟩ := local_velocity hu hd hp
  obtain ⟨F,hF,h'⟩ := b.local_flow hu hd (p.1,vel n p)
  let g : Model × Joint → Initial := fun z => (z.1,z.2.1,V z)
  have hg : ContDiffAt ℝ 3 g (u,p) :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk hV)
  have he : g (u,p) = (u,p.1,vel n p) := by
    unfold g
    rw [h.self_of_nhds _ hd hu]
  rw [← he] at hF h'
  refine ⟨F ∘ g,hF.comp _ hg,?_⟩
  filter_upwards [h,hg.continuousAt.eventually h'] with z hz ht
  intro m d hm
  rw [Function.comp_apply,ht m d hm]
  change track d (z.2.1,V z) = _
  rw [hz m d hm] <;> rfl

theorem velocity_line (b : Floor) (u : ℝ → Model) (n : ℝ → Medium)
    (hc : ContDiff ℝ 3 u) (hn : ∀ t, b.agrees (u t) (n t))
    (hd : ∀ t, SimpleDisc (n t) R) :
    ContDiffOn ℝ 3 (fun z : ℝ × Joint => vel (n z.1) z.2) (univ ×ˢ openPairs R) := by
  intro z hz
  obtain ⟨V,hV,h⟩ := local_velocity (hn z.1) (hd z.1) hz.2
  have hc' : ContDiff ℝ 3 (fun w : ℝ × Joint => (u w.1,w.2)) :=
    (hc.comp contDiff_fst).prodMk contDiff_snd
  apply ContDiffAt.contDiffWithinAt
  apply (hV.comp z hc'.contDiffAt).congr_of_eventuallyEq
  exact ((hc'.continuous.tendsto z).eventually h).mono
    (fun w hw => (hw _ (hd w.1) (hn w.1)).symm)

theorem joined_line (b : Floor) (u : ℝ → Model) (n : ℝ → Medium)
    (hc : ContDiff ℝ 3 u) (hn : ∀ t, b.agrees (u t) (n t))
    (hd : ∀ t, SimpleDisc (n t) R) :
    ContDiffOn ℝ 3 (fun z : ℝ × Joint => joined (hd z.1) z.2) (univ ×ˢ openPairs R) := by
  intro z hz
  obtain ⟨W,hW,h⟩ := local_joined (hn z.1) (hd z.1) hz.2
  have hc' : ContDiff ℝ 3 (fun w : ℝ × Joint => (u w.1,w.2)) :=
    (hc.comp contDiff_fst).prodMk contDiff_snd
  apply ContDiffAt.contDiffWithinAt
  apply (hW.comp z hc'.contDiffAt).congr_of_eventuallyEq
  exact ((hc'.continuous.tendsto z).eventually h).mono
    (fun w hw => (hw _ (hd w.1) (hn w.1)).symm)

theorem traced_line (b : Floor) (u : ℝ → Model) (n : ℝ → Medium)
    (hc : ContDiff ℝ 3 u) (hn : ∀ t, b.agrees (u t) (n t))
    (hd : ∀ t, SimpleDisc (n t) R) :
    ContDiffOn ℝ 3 (fun z : (ℝ × Joint) × ℝ => path (n z.1.1) z.1.2.1 z.1.2.2 z.2)
      ((univ ×ˢ openPairs R) ×ˢ univ) := by
  intro z hz
  let G := fun w : (ℝ × Joint) × ℝ => (u w.1.1,w.1.2.1,w.2 • vel (n w.1.1) w.1.2)
  have hv := (velocity_line b u n hc hn hd).contDiffAt
    ((isOpen_univ.prod (open_pairs R)).mem_nhds hz.1)
  have hg : ContDiffAt ℝ 3 G z := (hc.contDiffAt.comp z
    (contDiffAt_fst.comp _ contDiffAt_fst)).prodMk
      ((contDiffAt_fst.comp z (contDiffAt_snd.comp z contDiffAt_fst)).prodMk
        (contDiffAt_snd.smul (hv.comp z contDiffAt_fst)))
  obtain ⟨E,hE,h⟩ := local_shoot (hn z.1.1) (hd z.1.1) (G z).2
  apply ContDiffAt.contDiffWithinAt
  apply (hE.comp z hg).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually h,
    (continuous_fst.snd.tendsto z).eventually ((open_pairs R).mem_nhds hz.1.2)] with w hw hp
  exact (actual_path (hd w.1.1) hp w.2).trans (hw _ (hd w.1.1) (hn w.1.1)).symm

#print axioms velocity_line
#print axioms joined_line
#print axioms traced_line
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end

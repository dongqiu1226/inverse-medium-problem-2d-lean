import FinishB1Variation

/-! Lemma 5.5. The perturbed minimizing rays, their boundary
Jacobian and the differentiable launch velocity now come from one
and the same pair of endpoints in the perturbed metric. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Pencil
open scoped Topology ContDiff
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

variable {n : Medium} {S : Set Medium} {hs : SimpleFamily S} {r R γ : ℝ}

theorem smooth_launch_at {d : ℝ → Medium} {t : ℝ} {w : ℝ → Model} {b : Floor}
    (hw : ContDiff ℝ 3 w) (hr : 1 < r) (hR : r < R)
    (hd : ∀ᶠ s in 𝓝 t, b.agrees (w s) (d s) ∧ SimpleDisc (d s) R ∧ ContDiff ℝ 4 (d s).n)
    (z : ArcPair) :
    ContDiffAt ℝ 3 (launchVelocity (fun s => arcs r (d s))) (z,t) := by
  obtain ⟨h₀,h₁,_⟩ := hd.self_of_nhds
  obtain ⟨V,hV,h⟩ := local_velocity h₀ h₁ (B_open hr hR z)
  let g : ArcPair × ℝ → Model × Joint := fun q => (w q.2,B r q.1)
  have hg : ContDiff ℝ 3 g := (hw.comp contDiff_snd).prodMk ((B_smooth r).comp contDiff_fst)
  apply (hV.comp (z,t) hg.contDiffAt).congr_of_eventuallyEq
  filter_upwards [(hg.continuous.tendsto (z,t)).eventually h,
    (continuous_snd.tendsto (z,t)).eventually hd] with p hp hq
  change Boundary.V (arcs r (d p.2)) p.1 = V (g p)
  rw [(smooth hq.2.1 hq.2.2).velocity hr hR,hp _ hq.2.1 hq.1] <;> rfl

/-- Equality of the two boundary points includes different arclength
labels that differ by a whole number of turns. -/
theorem launch_diagonal (hn : ContDiff ℝ 4 n.n) (h : SimpleDisc n R)
    (hr : 1 < r) (hR : r < R) (z : ArcPair)
    (hz : OpticalComparison.point r z.1 = OpticalComparison.point r z.2) :
    V (arcs r n) z = 0 ∧ rate r n z.1 z.2 = 0 := by
  rw [arc_point,arc_point] at hz
  have he : (B r z).1 = (B r z).2 := hz
  have hp := Flow.valid h (B_open hr hR z)
  have hx : ValidPair n R (B r z).1 (B r z).1 := ⟨h,hp.left,hp.left⟩
  have hv := same_point hx
  rw [distance,initialSpeed] at hv
  constructor
  · rw [(smooth h hn).velocity hr hR]
    change velocity n (B r z).1 (B r z).2 = 0
    rw [← he]
    exact norm_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (Real.sqrt_pos.mpr (n.pos _)).ne')
  rw [rate,if_pos hz]

theorem varying_launch (ho : SimpleOpen) (H : SantaloIdentity)
    (hn : ContDiff ℝ 4 n.n) (h : SimpleDisc n R) (hr : 1 < r) (hR : r < R)
    {f : Plane → ℝ} {d : ℝ → Medium}
    (hf : ContDiff ℝ 4 f) (hk : tsupport f ⊆ ball (0:Plane) 1)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), (∀ x, (d t).n x = n.n x + t * f x) ∧ ContDiff ℝ 4 (d t).n) :
    ∀ᶠ t in 𝓝 (0:ℝ), BoundaryGeometry r (d t) (arcs r (d t)) (rate r (d t)) ∧
      BoundaryODE r (d t) (arcs r (d t)) ∧ ∀ z : ArcPair,
        ContDiffAt ℝ 3 (launchVelocity (fun s => arcs r (d s))) (z,t) ∧
        (OpticalComparison.point r z.1 = OpticalComparison.point r z.2 →
          launchVelocity (fun s => arcs r (d s)) (z,t) = 0 ∧ rate r (d t) z.1 z.2 = 0) := by
  obtain ⟨b,w,hw,he⟩ := perturbation ho hn h hf hk hd
  filter_upwards [eventually_eventually_nhds.mpr he] with t ht
  obtain ⟨_,h₁,h₂⟩ := ht.self_of_nhds
  obtain ⟨hg,ha⟩ := geometry H h₁ h₂ hr hR
  exact ⟨hg,ha,fun z => ⟨smooth_launch_at hw hr hR ht z,launch_diagonal h₂ h₁ hr hR z⟩⟩

theorem boundary_launch (ho : SimpleOpen) (H : SantaloIdentity)
    (hn : ContDiff ℝ 4 n.n) (h : SimpleDisc n R) (hr : 1 < r) (hR : r < R) :
    BoundaryLaunchFamily r n := by
  intro f hf _ hk d _ hd
  refine ⟨fun t => arcs r (d t),fun t => rate r (d t),?_⟩
  filter_upwards [varying_launch ho H hn h hr hR (hf.of_le (by norm_cast)) hk hd] with t ht
  exact ⟨ht.1,ht.2.1,fun z _ => (ht.2.2 z).1.of_le (by norm_num)⟩

theorem Collar.launch (d : Collar hs γ) (ho : SimpleOpen) (H : SantaloIdentity) :
    ∀ a, BoundaryLaunchFamily (1+γ) (media hs a) := by
  intro a
  exact boundary_launch ho H (media_spec hs a).2.2.1 (d.simple a)
    (by linarith [d.pos]) (by linarith [d.pos])

#print axioms varying_launch
#print axioms boundary_launch
#print axioms Collar.launch
end Helmholtz.Simple.Upper.Incoming.Boundary
end

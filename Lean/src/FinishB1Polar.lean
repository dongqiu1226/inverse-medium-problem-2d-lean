import FinishB1Profile

/-! Complete the six polar coefficient estimates before solving
the Jacobi equation. Simplicity is used on a strictly larger disk,
and every jet is an ambient spatial derivative. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleDisc SimpleFamily)
open Helmholtz.P1S5Prior (Param media media_spec)
open Helmholtz.P1S5Polar (Polar Joint)
open Helmholtz.WFB1.Rays (distanceSlope)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

namespace Pencil
attribute [local instance] modelGroup modelSpace
variable {S : Set Medium} {R T : ℝ} {p : Polar}

theorem slope_chart (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) T) (hr : 1 ≤ R) (ht : R < T)
    (hp : p ∈ sector R) (k : Param S) :
    Chart (familyCode hs) 3 (fun i => Jets.slope (media hs i)) (k,p) := by
  obtain ⟨b,hb⟩ := Flow.family_floor hs hne
  obtain ⟨Q,hQ,he⟩ := defect_chart hs hne hd (ends_inside ht hp) k
  let t : Input → ℝ := fun z => z.2.2.1
  let θ : Input → Plane := fun z => z.2.2.2
  let v := fun z => θ z + t z • Q z
  let G := fun z => distanceSlope (b.speed z) (t z) (θ z) (Q z)
  have ht' : ContDiffAt ℝ 3 t (familyCode hs k,p) :=
    contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  have hθ : ContDiffAt ℝ 3 θ (familyCode hs k,p) :=
    contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  have hv : ContDiffAt ℝ 3 v (familyCode hs k,p) := hθ.add (ht'.smul hQ)
  have h₀ : v (familyCode hs k,p) ≠ 0 := by
    have h : Jets.defect (media hs k) p = Q (familyCode hs k,p) := he.self_of_nhds
    change p.2.2 + p.2.1 • Q (familyCode hs k,p) ≠ 0
    rw [← h]
    exact Jets.normalizedV_ne (smaller (hd k) hr ht.le) hp
  have hG : ContDiffAt ℝ 3 G (familyCode hs k,p) :=
    ((b.speed_smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).contDiffAt.mul
      ((contDiffAt_const.mul (hθ.inner ℝ hQ)).add (ht'.mul (hQ.norm_sq ℝ)))).div
      (contDiffAt_const.add (hv.norm ℝ h₀))
      (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'
  refine ⟨G,hG,?_⟩
  filter_upwards [he] with z hz
  change Jets.slope (media hs z.1) z.2 =
    distanceSlope (b.speed (familyCode hs z.1,z.2)) z.2.2.1 z.2.2.2 (Q (embed (familyCode hs) z))
  rw [Jets.slope,hz,b.speed_eq (hb z.1)]

theorem divided_chart (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) T) (hr : 1 ≤ R) (ht : R < T)
    (hp : p ∈ sector R) (k : Param S) :
    Chart (familyCode hs) 2 (fun i => (Jets.g (media hs i)).b₀) (k,p) :=
  (slope_chart hs hne hd hr ht hp k).divide (code_cont hs)
    (slope_chart hs hne hd hr ht (Jets.face_sector hp) k)

theorem distance_chart (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) T) (hr : 1 ≤ R) (ht : R < T)
    (hp : p ∈ sector R) (k : Param S) :
    Chart (familyCode hs) 2 (fun i => (Jets.g (media hs i)).D) (k,p) := by
  obtain ⟨b,hb⟩ := Flow.family_floor hs hne
  obtain ⟨Q,hQ,he⟩ := divided_chart hs hne hd hr ht hp k
  let t : Input → ℝ := fun z => z.2.2.1
  let G := fun z => b.speed z + t z * b.linear z + t z * t z * Q z
  have ht' : ContDiffAt ℝ 2 t (familyCode hs k,p) :=
    contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  have ha : ContDiffAt ℝ 2 b.speed (familyCode hs k,p) :=
    (b.speed_smooth.of_le (by norm_num)).contDiffAt
  have hl : ContDiffAt ℝ 2 b.linear (familyCode hs k,p) :=
    (b.linear_smooth.of_le (by norm_num)).contDiffAt
  refine ⟨G,(ha.add (ht'.mul hl)).add ((ht'.mul ht').mul hQ),?_⟩
  filter_upwards [he] with z hz
  let u := familyCode hs z.1
  let n := media hs z.1
  change Jets.a n z.2 + z.2.2.1 * Jets.ell n z.2 + z.2.2.1*z.2.2.1*(Jets.g n).b₀ z.2 =
    b.speed (u,z.2) + z.2.2.1 * b.linear (u,z.2) + z.2.2.1*z.2.2.1*Q (u,z.2)
  have h : b.agrees u n := hb z.1
  rw [b.speed_eq h,b.linear_eq h,hz] <;> rfl

theorem compact_jets {A F : Type} [MetricSpace A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : A → Model} (hc : Continuous c) {f : A → Polar → F}
    (h : ∀ a p, p ∈ sector R → Chart c 2 f (a,p)) : Jets.ContinuousJets R f := by
  refine ⟨fun a p hp => (h a p hp).regular,?_,?_⟩
  · intro z hz
    exact ((h z.1 z.2 hz.2).continuous hc).continuousWithinAt
  intro i hi z hz
  exact ((h z.1 z.2 hz.2).jets hc i (by exact_mod_cast hi)).continuousWithinAt

end Pencil
open Pencil

theorem Collar.jets {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ}
    (d : Collar hs γ) (hne : S.Nonempty) :
    @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _) (media hs) (1+3*γ) := by
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  have hr : 1 ≤ 1+3*γ := by linarith [d.pos]
  have ht : 1+3*γ < 1+4*γ := by linarith [d.pos]
  obtain ⟨b,hb⟩ := Flow.family_floor hs hne
  have hc := code_cont hs
  constructor
  · exact compact_jets hc fun a p _ => global_chart (b.speed_smooth.of_le (by norm_num))
      (fun i => b.speed_eq (hb i)) a p
  · exact compact_jets hc fun a p _ => global_chart (b.linear_smooth.of_le (by norm_num))
      (fun i => b.linear_eq (hb i)) a p
  · exact compact_jets hc fun a _ hp => distance_chart hs hne d.simple hr ht hp a
  · exact compact_jets hc fun a _ hp => divided_chart hs hne d.simple hr ht hp a
  · exact compact_jets hc fun a p _ => global_chart b.remainder_smooth
      (fun i => b.remainder_eq (hb i)) a p
  · exact compact_jets hc fun a _ hp => profile_chart hs hne d.simple (ends_inside ht hp) a

#print axioms Pencil.divided_chart
#print axioms Pencil.distance_chart
#print axioms Collar.jets
#print axioms Collar.launch
end Helmholtz.Simple.Upper.Incoming.Boundary
end

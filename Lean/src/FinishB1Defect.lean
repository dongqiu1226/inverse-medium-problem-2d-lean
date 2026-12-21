import FinishB1Diagonal

/-! In the normalized velocity equation at zero separation, the
derivative with respect to the unknown path is the identity, including
when the metric varies. Away from that face we use ordinary shooting. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleDisc SimpleFamily)
open Helmholtz.Interfaces.RayForms (PhaseState)
open Helmholtz.WFB1.Rays (Curve constant shift pairMap phase
  residual christoffel diagonal_ift position_regular)
open Helmholtz.WFB1.Paths (compose_regular)
open Helmholtz.P1S5Polar (Polar Joint)
open Helmholtz.P1S5Prior (Param media media_spec)
open Flow (openPairs open_pairs)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

abbrev Input := Model × Polar
abbrev System := Input × Curve

namespace Floor
variable (b : Floor) {n : Medium} {u : Model}

def fieldForce : C(Initial,Plane) := ⟨b.force,b.force_smooth.continuous⟩

def imbalance (z : System) :=
  shift (b.fieldForce.comp (join (z.1.1,phase (z.1.2,z.2))))

def splitEquation (z : System) :=
  z.2 - (constant z.1.2.2.2 + z.1.2.2.1 • b.imbalance z)

theorem imbalance_smooth : ContDiff ℝ 3 b.imbalance := by
  have hf : ContDiff ℝ 3 (b.fieldForce.comp : C(I,Initial) → Curve) := by
    simpa using! compose_regular 3 b.fieldForce (by simpa using! b.force_smooth)
  have hp : ContDiff ℝ 3 phase :=
    pairMap.contDiff.comp (position_regular.prodMk contDiff_snd)
  have hv : ContDiff ℝ 3 (fun z : System => phase (z.1.2,z.2)) :=
    hp.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hj : ContDiff ℝ 3 (join (A:=Model) (B:=PhaseState) : Model × C(I,PhaseState) → C(I,Initial)) :=
    ContinuousLinearMap.contDiff _
  exact shift.contDiff.comp (hf.comp (hj.comp
    ((contDiff_fst.comp contDiff_fst).prodMk hv)))

theorem split_smooth : ContDiff ℝ 3 b.splitEquation := by
  have hp : ContDiff ℝ 3 (fun z : System => z.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  exact contDiff_snd.sub ((constant.contDiff.comp (contDiff_snd.comp hp)).add
    ((contDiff_fst.comp hp).smul b.imbalance_smooth))

theorem imbalance_eq (hu : b.agrees u n) (hn : ContDiff ℝ 4 n.n) (p : Polar) (q : Curve) :
    b.imbalance ((u,p),q) = shift (Helmholtz.WFB1.Rays.force n hn (phase (p,q))) := by
  apply congrArg shift
  ext1 t
  exact b.force_actual hu _

theorem split_eq (hu : b.agrees u n) (hn : ContDiff ℝ 4 n.n) (p : Polar) (q : Curve) :
    b.splitEquation ((u,p),q) = residual n hn (p,q) := by
  change q - (constant p.2.2 + p.2.1 • b.imbalance ((u,p),q)) = _
  rw [b.imbalance_eq hu hn] <;> rfl

theorem face_chart {p : Polar} (hz : p.2.1 = 0) (u : Model) :
    ∃ G : Input → Plane, ContDiffAt ℝ 3 G (u,p) ∧
      ∀ᶠ z in 𝓝 (u,p), ∀ m : Medium, ContDiff ℝ 4 m.n → b.agrees z.1 m →
        ∀ R : ℝ, SimpleDisc m R → ends z.2 ∈ openPairs R →
          Jets.defect m z.2 = G z := by
  have hi (w : Curve) : b.splitEquation ((u,p),w) = w - constant p.2.2 := by
    have hzero (v : Curve) : p.2.1 • v = 0 := by rw [hz]; exact zero_smul ℝ v
    simp only [splitEquation,hzero,add_zero]
  obtain ⟨Q,hq,hQ,h,_⟩ := diagonal_ift b.split_smooth.contDiffAt hi
  let G := fun z : Input => b.imbalance (z,Q z) 0
  have hg : ContDiffAt ℝ 3 G (u,p) :=
    (ContinuousMap.evalCLM ℝ (0:I) : Curve →L[ℝ] Plane).contDiff.contDiffAt.comp _
      (b.imbalance_smooth.contDiffAt.comp _ (contDiffAt_id.prodMk hQ))
  refine ⟨G,hg,?_⟩
  filter_upwards [h] with z he
  intro m hm hu R d hp
  rcases z with ⟨v,y⟩
  rw [b.split_eq hu hm] at he
  exact (defect_eq hm d hp he).trans (congrArg (fun w : Curve => w 0)
    (b.imbalance_eq hu hm y (Q (v,y))).symm)
end Floor

variable {S : Set Medium} {R : ℝ} {p : Polar}

theorem defect_chart (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) (hp : ends p ∈ openPairs R) (k : Param S) :
    Chart (familyCode hs) 3 (fun i => Jets.defect (media hs i)) (k,p) := by
  have hc : Continuous (embed (E:=Polar) (familyCode hs)) :=
    ((code_cont hs).comp continuous_fst).prodMk continuous_snd
  by_cases hz : p.2.1 = 0
  · obtain ⟨b,hb⟩ := Flow.family_floor hs hne
    obtain ⟨G,hG,h⟩ := b.face_chart hz (familyCode hs k)
    refine ⟨G,hG,?_⟩
    filter_upwards [(hc.tendsto (k,p)).eventually h,
      ((ends_smooth.continuous.comp continuous_snd).tendsto (k,p)).eventually
        ((open_pairs _).mem_nhds hp)] with z hz hz'
    exact hz _ (media_spec hs z.1).2.2.1 (hb z.1) R (hd z.1) hz'
  have hv := Flow.velocity_chart hs hne hd (z:=(k,ends p)) hp
  obtain ⟨V,hV,he⟩ := hv.restrict (g:=ends) (y:=p) rfl (ends_smooth.of_le
    (by norm_num : (3:ℕ∞ω) ≤ 4)).contDiffAt
  let t : Input → ℝ := fun z => z.2.2.1
  let θ : Input → Plane := fun z => z.2.2.2
  let G := fun z : Input => (t z)⁻¹ • ((t z)⁻¹ • V z - θ z)
  have ht : ContDiffAt ℝ 3 t (familyCode hs k,p) :=
    contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  have hθ : ContDiffAt ℝ 3 θ (familyCode hs k,p) :=
    contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  have hi := ht.inv hz
  refine ⟨G,hi.smul ((hi.smul hV).sub hθ),?_⟩
  filter_upwards [he,(continuous_snd.snd.fst.continuousAt
    (x:=(k,p))).eventually_ne hz] with z h hn
  change velocity (media hs z.1) z.2.1 (endPoint z.2) = _ at h
  rw [Jets.defect,if_neg hn,h] <;> rfl

#print axioms Floor.face_chart
#print axioms defect_chart
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end

import FinishB2Compact
import FinishB1Line

/-! A single smooth clamping function gives global cylinders. The
coefficient is exactly affine on an open interval containing [0,1].
The weight is smooth through coincident endpoints. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

def χ : ContDiffBump (0:ℝ) := ⟨1,3/2,by norm_num,by norm_num⟩

def cut (t : ℝ) := (1:ℝ)/2 + χ (t-1/2) * (t-1/2)

theorem cut_smooth : ContDiff ℝ 3 cut :=
  contDiff_const.add ((χ.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))

theorem cut_range (t : ℝ) : cut t ∈ Icc (-1:ℝ) 2 := by
  unfold cut
  rcases le_or_gt (3/2:ℝ) ‖t-1/2‖ with h|h
  · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact h)]
    norm_num
  have hu : |χ (t-1/2) * (t-1/2)| ≤ 3/2 := by
    rw [abs_mul,abs_of_nonneg χ.nonneg,← Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans h.le
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

theorem cut_id {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : cut =ᶠ[𝓝 t] id := by
  have ha : |t-1/2| < (1:ℝ) := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc : Continuous (fun u : ℝ => |u-1/2|) := (continuous_id.sub continuous_const).abs
  filter_upwards [(hc.tendsto t).eventually (Iio_mem_nhds ha)] with u hu
  have he : χ (u-1/2) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]; exact le_of_lt hu)
  rw [cut,he,id_eq]
  ring

def speed (s : Survey) (v : Plane) :=
  Real.sqrt (‖v‖^2 + Boundary.cap (s.hd.trans s.hb) v)

theorem speed_smooth (s : Survey) : ContDiff ℝ 3 (speed s) := by
  let b := Boundary.cap (s.hd.trans s.hb)
  refine ((contDiff_id.norm_sq ℝ).add b.contDiff).sqrt ?_
  intro v
  by_cases h : v = 0
  · subst v
    simp [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
    b.nonneg).ne'

variable {R : ℝ} {a b : Medium} {«σ» : Stock R} {s : Survey}

namespace Stock
def med («σ» : Stock R) (k : «σ».K) := («σ».live k k.property).choose

theorem active («σ» : Stock R) (k : «σ».K) : Live «σ».floor R k.val («σ».med k) :=
  («σ».live k k.property).choose_spec
end Stock

namespace Chord
variable (l : Chord «σ» a b)

def coeff (t : ℝ) := blend l.start l.stop (cut t)

def inner (t : ℝ) : «σ».K := ⟨l.coeff t,l.mem _ (cut_range t)⟩

def medium (t : ℝ) := «σ».med (l.inner t)

theorem valid (t : ℝ) : Live «σ».floor R (l.coeff t) (l.medium t) :=
  «σ».active (l.inner t)

theorem smooth : ContDiff ℝ 3 l.coeff :=
  contDiff_const.add (cut_smooth.smul contDiff_const)

theorem linear {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ u in 𝓝 t, (l.medium u).n = fun x => a.n x + u * (b.n x-a.n x) := by
  filter_upwards [cut_id ht] with u hu
  funext x
  rw [← (l.valid u).read,coeff,blend_read,hu,id_eq,l.left,l.right]

theorem first : l.medium 0 = a := by
  apply medium_eq
  rw [(l.linear (left_mem_Icc.mpr zero_le_one)).self_of_nhds]
  simp

theorem last : l.medium 1 = b := by
  apply medium_eq
  rw [(l.linear (right_mem_Icc.mpr zero_le_one)).self_of_nhds]
  funext x
  ring

theorem direction {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt l.coeff (l.stop-l.start) t := by
  have hc : HasDerivAt (fun u : ℝ => l.start + u • (l.stop-l.start))
      (l.stop-l.start) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (l.stop-l.start)).const_add l.start
  apply hc.congr_of_eventuallyEq
  filter_upwards [cut_id ht] with u hu
  rw [coeff,blend,hu,id_eq]

theorem positions (hr : s.b < R) :
    ContDiff ℝ 3 (fun p : Point × ℝ => tube (arcs s.b (l.medium p.1.2)) (p.1.1,p.2)) := by
  let g := fun p : Point × ℝ => ((p.1.2,B s.b p.1.1),p.2)
  have hg : ContDiff ℝ 3 g :=
    ((contDiff_snd.comp contDiff_fst).prodMk
      ((B_smooth _).comp (contDiff_fst.comp contDiff_fst))).prodMk contDiff_snd
  have ht := traced_line «σ».floor l.coeff l.medium l.smooth
    (fun t => (l.valid t).agree) (fun t => (l.valid t).simple)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (ht.contDiffAt (((isOpen_univ.prod (Flow.open_pairs R)).prod isOpen_univ).mem_nhds
    (show g p ∈ _ from ⟨⟨mem_univ _,B_open (s.hd.trans s.hb) hr _⟩,mem_univ _⟩))).comp
      p hg.contDiffAt

theorem launches (hr : s.b < R) :
    ContDiff ℝ 3 (fun z : ℝ × EndsE => vel (l.medium z.1) (B s.b z.2)) := by
  let g := fun z : ℝ × EndsE => (z.1,B s.b z.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((B_smooth _).comp contDiff_snd)
  have ht := velocity_line «σ».floor l.coeff l.medium l.smooth
    (fun t => (l.valid t).agree) (fun t => (l.valid t).simple)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (ht.contDiffAt ((isOpen_univ.prod (Flow.open_pairs R)).mem_nhds
    (show g z ∈ _ from ⟨mem_univ _,B_open (s.hd.trans s.hb) hr _⟩))).comp (f:=g) z hg.contDiffAt

theorem trajectories (hr : s.b < R) :
    ContDiff ℝ 3 (fun z : ℝ × EndsE => joined (l.valid z.1).simple (B s.b z.2)) := by
  let g := fun z : ℝ × EndsE => (z.1,B s.b z.2)
  have hg : ContDiff ℝ 3 g := contDiff_fst.prodMk ((B_smooth _).comp contDiff_snd)
  have ht := joined_line «σ».floor l.coeff l.medium l.smooth
    (fun t => (l.valid t).agree) (fun t => (l.valid t).simple)
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (ht.contDiffAt ((isOpen_univ.prod (Flow.open_pairs R)).mem_nhds
    (show g z ∈ _ from ⟨mem_univ _,B_open (s.hd.trans s.hb) hr _⟩))).comp (f:=g) z hg.contDiffAt

def segment (hr : s.b < R) : Segment s a b R where
  radius := hr
  N := l.medium
  start := l.first
  stop := l.last
  disk := fun t => (l.valid t).disk
  linear := fun _ h => l.linear h
  position := (l.positions hr).of_le (by norm_num)
  weight := by
    let z := fun p : Point × ℝ => (p.1.2,p.1.1)
    let A := fun p : Point × ℝ => speed s (vel (l.medium p.1.2) (B s.b p.1.1))
    let D := fun p : Point × ℝ =>
      readout (l.coeff p.1.2) (tube (arcs s.b (l.medium p.1.2)) (p.1.1,p.2))
    have hz : ContDiff ℝ 3 z := (contDiff_snd.comp contDiff_fst).prodMk
      (contDiff_fst.comp contDiff_fst)
    have hv := (l.launches hr).comp hz
    have hA : ContDiff ℝ 3 A := (speed_smooth s).comp hv
    have hD : ContDiff ℝ 3 D :=
      (readout_smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ 4)).comp
        ((l.smooth.comp (contDiff_snd.comp contDiff_fst)).prodMk (l.positions hr))
    have hne (p : Point × ℝ) : D p ≠ 0 := by
      unfold D
      rw [(l.valid p.1.2).read]
      exact ((l.medium p.1.2).pos _).ne'
    convert! (hA.div hD hne).of_le (by norm_num : (1:ℕ∞ω) ≤ 3) using 1
    funext p
    change clock (s.hd.trans s.hb) (arcs s.b (l.medium p.1.2)) p.1.1 /
      (l.medium p.1.2).n (tube (arcs s.b (l.medium p.1.2)) (p.1.1,p.2)) = A p / D p
    unfold D
    rw [clock,(l.valid p.1.2).disk.velocity (s.hd.trans s.hb) hr,(l.valid p.1.2).read] <;> rfl
end Chord

#print axioms Chord.segment
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end

import NextB2Track
import NextB1Nondegenerate
import OpticalDerivative

/-! Use the affine path on the unit parameter interval and smooth
the length only for rays contained in the exterior collar. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.OpticalVariation (Admissible constantSpeed seg disk)
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2700000

variable {s : Survey} {a b : Medium} {R A : ℝ} {X : Cylinder}

def actual (d : SmoothDisk a R) (hr : s.b < R) : Cylinder :=
  let h := d.actual (s.hd.trans s.hb) hr
  { P := tube (arcs s.b a)
    W := fun p => clock h.radius (arcs s.b a) p.1 / a.n (tube (arcs s.b a) p)
    position := h.position
    density := ((clock_c1 h.radius h.initial).comp contDiff_fst).div
      ((h.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp h.position)
      (fun _ => (a.pos _).ne') }

def active (s : Survey) (a : Medium) (z : EndsE) (t : ℝ) :=
  arcs s.b a z.1 z.2 t

def chordTest (s : Survey) (a : Medium) (f : Plane → ℝ) (z : EndsE) :=
  ∫ t in (0:ℝ)..1, f (active s a z t) / a.n (active s a z t)

theorem actual_sample_difference (d : SmoothDisk a R) (hr : s.b < R)
    (c b : Medium) (z : EndsE) :
    sample (actual d hr) (perturbE c b) z.1 z.2 =
      times s a z.1 z.2*chordTest s a (perturbE c b) z := by
  have h := d.actual (s.hd.trans s.hb) hr
  have he : times s a z.1 z.2 = L (arcs s.b a) z := by
    rw [← h.length,d.travel (s.hd.trans s.hb) hr]
    rfl
  rw [he,sample,primitive,timeRow,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,chordTest,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change clock h.radius (arcs s.b a) z / a.n (active s a z t) *
    perturbE c b (active s a z t) = _
  rcases lt_or_ge (L (arcs s.b a) z) (s.b-1) with hl|hl
  · have hn : 1 ≤ ‖active s a z t‖ := h.short hl ht.1
    simp only [perturbE,c.exterior _ hn,b.exterior _ hn,sub_self,zero_div,mul_zero]
  rw [clock_exact h.radius hl]
  ring

theorem actual_sample (d : SmoothDisk a R) (hr : s.b < R) (b : Medium) (z : EndsE) :
    sample (actual d hr) (perturbE a b) z.1 z.2 =
      times s a z.1 z.2*chordTest s a (perturbE a b) z :=
  actual_sample_difference d hr a b z

theorem actual_period (d : SmoothDisk a R) (hr : s.b < R) (b : Medium) :
    periodic2 (sample (actual d hr) (perturbE a b)) (period s.b) := by
  have he (x y : ℝ) : sample (actual d hr) (perturbE a b) x y =
      times s a x y * chordTest s a (perturbE a b) (x,y) := actual_sample d hr b (x,y)
  constructor <;> intro x y <;> simp only [he] <;>
    simp only [times,Rigidity.time,chordTest,active,arcs,period_point]

theorem actual_row (d : SmoothDisk a R) (hr : s.b < R) (b : Medium)
    {q z : EndsE} (hq : q ∈ incomingWindow s.b) (hz : Hits s.b a q z) :
    travelRowE s a b q = sample (actual d hr) (perturbE a b) z.1 z.2 := by
  have hb := s.hd.trans s.hb
  have h := d.actual hb hr
  have hs := smaller d.simple hb.le hr.le
  have hf : flight a s.b q := all_flights hb hs q.1 hq.2
  obtain ⟨hp,hl⟩ := h.same hs hq hz
  have he : times s a z.1 z.2 = actualExit s.b a q := by
    rw [← hl,← h.length,d.travel hb hr]; rfl
  let f := fun t => perturbE a b (rayE s a q t) / a.n (rayE s a q t)
  have hv := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) f (actualExit s.b a q)
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le hf.positive.le,
    ← integral_Icc_eq_integral_Ioc,smul_eq_mul] at hv
  rw [actual_sample d hr b z,he,chordTest]
  simp_rw [active_forall hp]
  exact hv.symm
where
  active_forall (hp : arcs s.b a z.1 z.2 = normalized s.b a q.1 q.2) :
      active s a z = fun t => rayE s a q (actualExit s.b a q*t) := by
    funext t
    rw [active,hp] <;> rfl

theorem optimal (d : SmoothDisk a R) (hr : s.b < R) (z : EndsE) :
    Admissible s.b (boundaryPoint s.b z.1) (boundaryPoint s.b z.2) (active s a z) ∧
    OpticalVariation.length a.n (active s a z) = times s a z.1 z.2 ∧
    constantSpeed a.n (active s a z) := by
  have hb := s.hd.trans s.hb
  have h := d.between hb hr z.1 z.2
  refine ⟨⟨h.c1.contDiffOn,h.start,h.stop,fun _ ht => mem_closedBall_zero_iff.mpr (h.inside ht)⟩,
    ?_,h.constant⟩
  exact (length_identity a h.c1).trans (h.length.trans
    (d.minimum hb.le hr (on_boundary hb _) (on_boundary hb _)).symm)

end Helmholtz.Simple.Upper.HalfOrder.Variation
end

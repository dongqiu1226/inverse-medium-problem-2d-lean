import FinishB3Axis

/-! Uniform regularity of boundary travel times, §5, lines 1478–1504.
Use one smooth function of squared length in both metrics. On the
diagonal collar their lengths agree, so the modification disappears
from the difference. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Incoming Incoming.Boundary Incoming.Boundary.Flow
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R r c : ℝ}
  {β : ℝ} {n : ℕ}

def collarBump (hr : 0 < r) : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def clipped (hr : 0 < r) (t : ℝ) := Real.sqrt (t + collarBump hr t)

theorem clipped_smooth (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (clipped hr) t := by
  apply (contDiffAt_id.add (collarBump hr).contDiff.contDiffAt).sqrt
  rcases ht.eq_or_lt with he|he
  · subst t
    rw [(collarBump hr).one_of_mem_closedBall (mem_closedBall_self (collarBump hr).rIn_pos.le)]
    norm_num
  exact (add_pos_of_pos_of_nonneg he (collarBump hr).nonneg).ne'

theorem clipped_square (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (hd : r ≤ t^2) :
    clipped hr (t^2) = t := by
  rw [clipped,(collarBump hr).zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    exact hd),add_zero,Real.sqrt_sq ht]

def euclidean (p : Joint) := ‖p.1 - p.2‖^2

theorem collar_formula (h : Geometry hs R) (hR : s.b < R) (hc : 0 < c)
    (hu : c ≤ 1) (hn : ∀ i : S, ∀ x, c ≤ i.val.n x)
    (ht : 0 < c * (s.b - 1)^2) (i : S) (p : PhaseLift.Pair) :
    Function.uncurry (regularTime s i.val) p =
      clipped ht (Function.uncurry (energy i.val) (B s.b p)) - clipped ht (euclidean (B s.b p)) := by
  let x := boundaryPoint s.b p.1
  let y := boundaryPoint s.b p.2
  have hb := s.hd.trans s.hb
  have hm : times s i.val p.1 p.2 = distance i.val x y :=
    (h.disk i).minimum hb.le hR (on_boundary hb p.1) (on_boundary hb p.2)
  change times s i.val p.1 p.2 - dist x y =
    clipped ht (energy i.val x y) - clipped ht (‖x-y‖^2)
  by_cases he : dist x y < 2*(s.b-1)
  · have heq : times s i.val p.1 p.2 = dist x y := common_strip hb i.val le_rfl _ _ he
    rw [heq,← distance_sq,← hm,heq,dist_eq_norm,sub_self,sub_self]
  have hd : s.b-1 ≤ ‖x-y‖ := by rw [dist_eq_norm] at he; linarith
  have hl := pow_le_pow_left₀ (sub_pos.mpr hb).le hd 2
  have h₁ : c*(s.b-1)^2 ≤ ‖x-y‖^2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hu).trans hl
  have h₂ : c*(s.b-1)^2 ≤ distance i.val x y ^ 2 := by
    rw [distance_sq]
    exact (mul_le_mul_of_nonneg_left hl hc.le).trans
      (lower_energy ((h.disk i).between hb hR _ _) hc (hn i))
  have hd' : 0 ≤ distance i.val x y :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [hm,← distance_sq,clipped_square ht hd' h₂,clipped_square ht (norm_nonneg _) h₁,
    dist_eq_norm]

theorem Geometry.clock (h : Geometry hs R) (hR : s.b < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+2) β univ (fun i : S => Function.uncurry (regularTime s i.val)) := by
  obtain ⟨r,h₁,h₂⟩ := exists_between hR
  obtain ⟨c,hc,hc',hn⟩ := h.positive
  have hs' := s.hd.trans s.hb
  have ht : 0 < c*(s.b-1)^2 := mul_pos hc (sq_pos_of_pos (sub_pos.mpr hs'))
  have hv := ends_jets (n:=n+2) (ι:=↥S) (zero_lt_one.trans hs') hb hu
  have hx := (h.energy_jets h₂ hm hb hu).compose isOpen_univ hb hv
    (hv.lip convex_univ) (fun _ p _ => by rw [← openPairs_eq]; exact B_open hs' h₁ p)
  have hy := hv.finite_smooth (g:=euclidean) isOpen_univ
    ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)
  have ha := hx.separated (g:=clipped ht) isOpen_univ (isClosed_Ici (a:=(0:ℝ)))
    (fun i p _ => mul_nonneg (i.val.pos _).le (sq_nonneg _)) (fun _ => clipped_smooth ht)
  have hb' := hy.separated (g:=clipped ht) isOpen_univ (isClosed_Ici (a:=(0:ℝ)))
    (fun _ p _ => sq_nonneg ‖(B s.b p).1 - (B s.b p).2‖) (fun _ => clipped_smooth ht)
  exact (ha.sub isOpen_univ hb').congr fun i x _ =>
    Eventually.of_forall (collar_formula h hR hc hc' hn ht i)

#print axioms Geometry.clock
end Helmholtz.Simple.Upper.Uniform
end

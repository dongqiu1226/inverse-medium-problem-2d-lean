import FinishB3Ready

/-! Joint off-diagonal regularity in both endpoints, main.tex 1500.
A single positive threshold applies to all members of the family.
Using the same smooth function of the squared distance retains the
top Hölder seminorm, including when its exponent is one. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.P1S5Polar (Joint)
open Incoming.Boundary Defect Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {n : ℕ}
  {β r D R γ : ℝ}

theorem Geometry.separated_distance (h : Geometry hs R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hr : 0 < r) (hD : D < R) :
    ∃ f : ↥S → Joint → ℝ, Jets (n+2) β (ball 0 D) f ∧
      ∀ (i : S) (x y : Plane), ‖x‖ < D → ‖y‖ < D → r ≤ ‖x-y‖ →
        f i (x,y) = distance i.val x y := by
  obtain ⟨a,ha,_,hl⟩ := h.positive
  have ht : 0 < a*r^2 := by positivity
  have he := h.energy_jets hD hm hb hu
  have hf := he.separated (g:=clipped ht) isOpen_ball (isClosed_Ici (a:=(0:ℝ)))
    (fun i p _ => mul_nonneg (i.val.pos _).le (sq_nonneg _)) (fun _ => clipped_smooth ht)
  refine ⟨_,hf,?_⟩
  intro i x y hx hy hxy
  have hp : ValidPair i.val R x y :=
    ⟨(h.disk i).simple,(hx.trans hD).le,(hy.trans hD).le⟩
  have hlow : a*r^2 ≤ distance i.val x y ^ 2 := by
    rw [distance_sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hxy 2) ha.le).trans
      (lower_energy hp ha (hl i))
  change clipped ht (energy i.val x y) = _
  rw [← distance_sq]
  exact clipped_square ht (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hlow

/-- The chosen threshold is precisely 2d.r for d.r = 2g.r in the
matched parametrix. It also separates every interior point of B₁. -/
def ObservationPair (d : Collar hs γ) (x : Plane) (t : ℝ) :=
  ‖x‖ ≤ 1 ∨ (‖x‖ = (reference d).b ∧
    4*(layout d).r ≤ ‖x-pole (reference d) t‖)

theorem observed_region (d : Collar hs γ) {x : Plane} {t : ℝ}
    (hp : ObservationPair d x t) :
    ‖x‖ ≤ (reference d).b ∧
    x ∈ field (pole (reference d) t) (layout d).r (layout d).Z := by
  let s := reference d
  let g := layout d
  have hb := s.hd.trans s.hb
  have hz : s.b < g.Z := by linarith [g.collar]
  rcases hp with hx|⟨hx,ht⟩
  · have hy := norm_sub_norm_le (pole s t) x
    rw [pole_norm,norm_sub_rev] at hy
    have ha := g.patch
    have hl : g.r < ‖x-pole s t‖ := by linarith [g.small]
    exact ⟨hx.trans hb.le,hl,hx.trans_lt (hb.trans hz)⟩
  have hl : g.r < 4*g.r := by linarith [g.small]
  exact ⟨hx.le,hl.trans_le ht,hx.trans_lt hz⟩

#print axioms Geometry.separated_distance
end Helmholtz.Simple.Upper.Uniform
end

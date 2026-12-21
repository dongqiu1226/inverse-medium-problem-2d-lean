import FinishB3Energy

/-! Uniform jets of the arclength parametrisation on the whole
arclength line. The argument, unlike the point itself, is unbounded. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary.Critical (radial_position inward)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.Rigidity (arc_derivative arcTangent)
open Helmholtz.Paper.WKB (quarter quarter_twice)
open Helmholtz.P1S5Polar (Joint)
open Incoming.Boundary Incoming.Boundary.Flow
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b R D r : ℝ} {n : ℕ} {β : ℝ}

def rot (b : ℝ) : Plane →L[ℝ] Plane := b⁻¹ • quarter

theorem rot_value (hb : 0 < b) (s : ℝ) :
    rot b (boundaryPoint b s) = arcTangent b s := by
  change b⁻¹ • quarter (boundaryPoint b s) = _
  rw [radial_position,map_smul,inward,quarter_twice,smul_neg,← neg_smul,
    neg_neg,inv_smul_smul₀ hb.ne']

theorem arc_jets (L : E →L[ℝ] ℝ) (h : 0 < b) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets n β univ (fun _ : ι => fun x => boundaryPoint b (L x)) := by
  let f : ι → E → Plane := fun _ x => boundaryPoint b (L x)
  let T := (ContinuousLinearMap.smulRightL ℝ E Plane L).comp (rot b)
  have hd (i : ι) (x : E) : HasFDerivAt (f i) (T (f i x)) x := by
    have hw := (arc_derivative h (L x)).hasFDerivAt.comp x L.hasFDerivAt
    convert! hw using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    change (L v) • rot b (boundaryPoint b (L x)) = (L v) • arcTangent b (L x)
    rw [rot_value h]
  have h₁ : Size univ f := ⟨b,h.le,fun _ x _ => (boundary_radius h _).le⟩
  have h₂ : Size univ (first f) := by
    refine ⟨‖T‖*b,by positivity,?_⟩
    intro i x _
    rw [first,(hd i x).fderiv]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (boundary_radius h _).le
      (norm_nonneg _))
  have h₀ := h₁.weaken (Lips_of_size convex_univ
    (fun i x _ => (hd i x).differentiableAt) h₂) hb hu
  change Jets n β univ f
  induction n with
  | zero =>
    apply Jets.base _ h₀
    intro i x _
    rw [contDiffAt_zero]
    exact ⟨univ,univ_mem,fun y _ => (hd i y).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    exact Jets.raise isOpen_univ h₀ (ih.linear isOpen_univ T) (fun i x _ => hd i x)

theorem ends_jets (h : 0 < b) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets n β univ (fun _ : ι => B b) :=
  (arc_jets (ContinuousLinearMap.fst ℝ ℝ ℝ) h hb hu).prod isOpen_univ
    (arc_jets (ContinuousLinearMap.snd ℝ ℝ ℝ) h hb hu)

abbrev Site := Plane × ℝ

def cylinder (D : ℝ) := ball (0:Plane) D ×ˢ (univ : Set ℝ)
def endpoints (b : ℝ) (p : Site) := (p.1,boundaryPoint b p.2)

theorem cylinder_open (D : ℝ) : IsOpen (cylinder D) := isOpen_ball.prod isOpen_univ
theorem cylinder_convex (D : ℝ) : Convex ℝ (cylinder D) :=
  (convex_ball _ _).prod convex_univ

theorem cylinder_eq (D : ℝ) : cylinder D = Incoming.Boundary.interior D := by
  ext p
  simp [cylinder,Incoming.Boundary.interior,mem_ball_zero_iff]

theorem site_jets (D : ℝ) (h : 0 < b) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets n β (cylinder D) (fun _ : ι => endpoints b) := by
  let X := ContinuousLinearMap.fst ℝ Plane ℝ
  let T := ContinuousLinearMap.snd ℝ Plane ℝ
  have hX : Jets n β (cylinder D) (fun _ : ι => ⇑X) := by
    have h₁ : Size (cylinder D) (fun _ : ι => ⇑X) :=
      ⟨|D|,abs_nonneg _,fun _ _ hp => (mem_ball_zero_iff.mp hp.1).le.trans (le_abs_self _)⟩
    have h₀ := h₁.weaken (linear_modulus _ _) hb hu
    cases n with
    | zero => exact Jets.base (fun _ _ _ => X.contDiff.contDiffAt) h₀
    | succ n =>
      exact Jets.raise (cylinder_open D) h₀ (Jets.constant _ X)
        (fun _ _ _ => X.hasFDerivAt)
  exact hX.prod (cylinder_open D) ((arc_jets T h hb hu).mono (subset_univ _))

theorem site_maps (h : 0 < b) (hd : D < b) (hr : b < r) :
    MapsTo (endpoints b) (cylinder D) (ball (0:Joint) r) := by
  intro p hp
  rw [← openPairs_eq]
  exact ⟨ball_subset_ball (hd.trans hr).le hp.1,
    mem_ball_zero_iff.mpr ((boundary_radius h _).trans_lt hr)⟩

theorem gap {p : Site} (h : 0 < b) (hp : p ∈ cylinder D) :
    b-D ≤ ‖(endpoints b p).1 - (endpoints b p).2‖ := by
  have hh := norm_sub_norm_le (boundaryPoint b p.2) p.1
  rw [boundary_radius h,norm_sub_rev] at hh
  exact (sub_le_sub_left (mem_ball_zero_iff.mp hp.1).le b).trans hh

end Helmholtz.Simple.Upper.Uniform
end

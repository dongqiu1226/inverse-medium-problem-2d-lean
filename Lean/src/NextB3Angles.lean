import NextB3Speed

/-! Use the same lower bound and lifted angular derivative estimates
for all secants. The constants are chosen before the endpoints and
the arc centre are selected. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Paper.Stationary.Critical
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms.OpticalPath (velocityDerivative)
open Helmholtz.P1S5Prior (Param media covers uniform_positive)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Defect (pole pole_norm)
open Helmholtz.Concentration.BTwo (grad grad_eval)
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 3000000

variable {s : Survey} {R D H t M U : ℝ} {x : Plane}
  {S : Set Medium} {hs : SimpleFamily S} {a : Param S} {n : Medium}

structure Lens (s : Survey) (hs : SimpleFamily S) (R D H : ℝ) where
  V : Param S → Directions
  physical : ∀ a, Geodesics s (media hs a) (V a) D
  upper : s.b < R
  wider : s.D < D
  positive : 0 < H
  disk : ∀ a, SmoothDisk (media hs a) R
  mixed : ∀ n ∈ S, Mixed (s.model n) D H
  coordinates : ∀ n ∈ S, InitialJets (s.model n) D H
  joint : JointSlab (fun a => s.model (media hs a)) s.D (arclength s.b)

theorem Inside.bound (h : Inside s n R x) (hm : Mixed (s.model n) D H)
    (hx : x ∈ InDisk D) : scaleIndex n x ≤ H := by
  let v := compass s n x 0
  let f := slab (s.model n) 0 0
  have he : grad f x = scaleIndex n x • v :=
    (smul_inv_smul₀ (index_pos n x).ne' (grad f x)).symm
  have hv : ‖v‖ = 1 := h.unit 0
  have hd : fderiv ℝ f x v = scaleIndex n x := by
    rw [← grad_eval,he,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  have hu := (fderiv ℝ f x).le_opNorm v
  rw [hd,hv,mul_one,Real.norm_eq_abs,abs_of_pos (index_pos _ _)] at hu
  exact hu.trans (hm.one 0 (by decide) 0 _ hx).2

theorem Inside.radius (h : Inside s n R x) (hm : Mixed (s.model n) D H)
    (hx : x ∈ InDisk D) (hU : 0 < U) (hu : U ≤ scaleIndex n x) (t : ℝ) :
    ‖velocity n x (pole s t)‖ ≤ H/U := by
  have ht : timeAt s n x t ≤ H := (le_abs_self _).trans ((hm.travel _ hx).value t)
  have he : scaleIndex n x * ‖velocity n x (pole s t)‖ = timeAt s n x t :=
    (h.measured t).symm
  rw [le_div_iff₀ hU,mul_comm]
  exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (he.le.trans ht)

namespace Lens
variable (h : Lens s hs R D H)
include h

theorem angles (hne : S.Nonempty) :
    ∃ m W, 0 < m ∧ m ≤ 1 ∧ 1 ≤ W ∧ ∀ n ∈ S, ∀ q, Distinct s.D q →
      AngleLaw (s.model n) q m W H := by
  obtain ⟨d,hd,_,hd'⟩ := uniform_positive hs hne
  let U := Real.sqrt d
  have hU : 0 < U := Real.sqrt_pos.mpr hd
  have hH := h.positive
  have hV := div_pos hH hU
  obtain ⟨M,hM,hb⟩ := exp_cap hs hne s.D (H/U)
  let k := (s.c^2/2)/(M*(H/U))
  let B := turnCap (U⁻¹*H)
  have hk : 0 < k := div_pos (half_pos (sq_pos_of_pos s.hc)) (mul_pos hM hV)
  have hB : 0 < B := by unfold B turnCap; positivity
  let m := min 1 (min U B⁻¹)
  have hm : 0 < m := lt_min zero_lt_one (lt_min hU (inv_pos.mpr hB))
  refine ⟨m,speedCost k B,hm,min_le_left _ _,le_max_left _ _,?_⟩
  intro n hn q hq
  obtain ⟨a,rfl⟩ := covers hs hn
  let N := media hs a
  let x := q.1
  have hx : ‖x‖ < s.D := mem_ball_zero_iff.mp hq.1
  have hx' : x ∈ InDisk D := ball_subset_ball h.wider.le hq.1
  have hN : U ≤ scaleIndex N x := Real.sqrt_le_sqrt (hd' a x)
  have hJ := h.mixed _ hn
  have hp : Inside s N R x :=
    ⟨h.upper,h.disk a,hx.trans s.hb,fun t => (hJ.one 0 (by decide) t x hx').1⟩
  let V := compass s N x
  have hC : Components (U⁻¹*H) V := (h.coordinates _ hn).components hx' hU hN
  have hl (t : ℝ) : k ≤ |speedOf V t| := by
    let v := velocity N x (pole s t)
    let L := velocityDerivative hs a x v
    have h₀ : ‖v‖ ≤ H/U := hp.radius hJ hx' hU hN t
    have h₁ : ‖L‖ ≤ M := hb a x v hx.le h₀
    have h₂ := transverse_speed hne hp t (ctrl_diff (hJ.travel x hx')) hC.diff
    have h₃ := incidence_gap (h.physical a) hq.1 t
    have h₄ : s.c^2/2 ≤ ‖L‖*(‖v‖*|speedOf V t|) := by
      change 1 ≤ |deriv (timeAt s N x) t| + ‖L‖ * (‖v‖ * |speedOf V t|) at h₂
      change |deriv (timeAt s N x) t| + s.c^2/2 ≤ 1 at h₃
      linarith
    unfold k
    rw [div_le_iff₀ (mul_pos hM hV),mul_comm, mul_assoc]
    exact h₄.trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))
      (by positivity) hM.le)
  have hlow : m ≤ U := (min_le_right _ _).trans (min_le_left _ _)
  have hlow' : m ≤ B⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  apply angle_from_spin hk hp.unit (secant_norm hq) (spin_derivative hC.diff hp.unit)
    hC.turn hl le_rfl hlow' _ _ (projection_cursor _ (index_pos N x))
  · rw [abs_of_pos (index_pos _ _)]
    exact hlow.trans hN
  rw [abs_of_pos (index_pos _ _)]
  exact hp.bound hJ hx'

theorem family (hne : S.Nonempty) : ∃ m W, Nonempty (Family s hs D H m W) := by
  obtain ⟨m,W,h₁,h₂,h₃,h₄⟩ := h.angles hne
  exact ⟨m,W,⟨⟨h.V,h.physical,h.wider,h.positive,h₁,h₂,h₃,h.mixed,h.joint,h₄⟩⟩⟩
end Lens

#print axioms Lens.angles
#print axioms Lens.family
end Helmholtz.Simple.Upper.Adaptive
end

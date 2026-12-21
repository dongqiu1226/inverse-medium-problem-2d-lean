import FinishB2Column
import FinishB3Compact

/-! The initial Euclidean direction as a function of the interior
point and an arclength label. Differentiate once in this pair of
variables, then take the scalar quotient on a compact subset of
the space of linear maps. Only three spatial derivatives remain. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.P1S5Prior
open Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 2048

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R b : ℝ}

def AxisJets (s : Survey) (S : Set Medium) :=
  Uniform.Jets 4 0 (Boundary.interior s.D) (fun n : S => optical s.b n.val)

theorem cylinder_convex (D : ℝ) : Convex ℝ (Boundary.interior D) := by
  intro x hx y hy a b ha hb hab
  change ‖a • x.1 + b • y.1‖ < D
  exact mem_ball_zero_iff.mp ((convex_ball (0:Plane) D) (mem_ball_zero_iff.mpr hx)
    (mem_ball_zero_iff.mpr hy) ha hb hab)

theorem optical_range (h : RegularPolar hs R) (hne : S.Nonempty)
    (hr : s.b < R) (hj : AxisJets s S) :
    ∃ K : Set Plane, IsCompact K ∧ (∀ v ∈ K, v ≠ 0) ∧
      ∀ n : S, MapsTo (optical s.b n.val) (Boundary.interior s.D) K := by
  obtain ⟨c,U,B,hc,hu,_,hf⟩ := regular_prior hs hne
  have hp := Real.sqrt_pos.mpr (hc.trans hu)
  obtain ⟨C,_,hC⟩ := (Uniform.Jets.step hj).1
  let K := closedBall (0:Plane) C ∩ {v | (Real.sqrt U)⁻¹ ≤ ‖v‖}
  refine ⟨K,(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm),?_,?_⟩
  · exact fun _ hv => norm_pos_iff.mp ((inv_pos.mpr hp).trans_le hv.2)
  intro n q hq
  refine ⟨mem_closedBall_zero_iff.mpr (hC n q hq),?_⟩
  obtain ⟨k,hk⟩ := covers hs n.property
  have hd : SimpleDisc n.val s.b := hk ▸ smaller (h.simple k) (s.hd.trans s.hb).le hr.le
  obtain ⟨hv,he⟩ := interior_pair (p:=q) (s.hd.trans s.hb) hd ((show ‖q.1‖ < s.D from hq).trans s.hb)
  have hh : Real.sqrt (n.val.n q.1) * ‖optical s.b n.val q‖ = 1 := hv.axis_unit he
  rw [Set.mem_setOf_eq,inv_le_iff_one_le_mul₀ hp,mul_comm]
  exact hh.symm.trans_le
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (((hf n.val n.property).2.1 q.1).2))
      (norm_nonneg _))

theorem view_jets (h : RegularPolar hs R) (hne : S.Nonempty) (hr : s.b < R)
    (hj : AxisJets s S) :
    Uniform.Jets 4 0 (Boundary.interior s.D) (fun n : S => view s.b n.val) := by
  obtain ⟨K,hK,hv,hm⟩ := optical_range h hne hr hj
  have hg (v : Plane) (h : v ∈ K) : ContDiffAt ℝ ∞ normalize v :=
    ((contDiffAt_id.norm ℝ (hv v h)).inv (norm_ne_zero_iff.mpr (hv v h))).smul contDiffAt_id
  have hi := interior_open s.D
  unfold AxisJets at hj
  apply (hj.transform hi le_rfl zero_le_one (hj.lip (cylinder_convex _)) hK hm hg).congr
  intro n q hq
  obtain ⟨k,hk⟩ := covers hs n.property
  have hd : SimpleDisc n.val s.b := hk ▸ smaller (h.simple k) (s.hd.trans s.hb).le hr.le
  filter_upwards [hi.mem_nhds hq] with z hz
  exact view_optical (s.hd.trans s.hb) hd ((show ‖z.1‖ < s.D from hz).trans s.hb)

abbrev LinearView := Face →L[ℝ] Plane

def quotient (j : Fin 2) (L : LinearView) :=
  -inner ℝ (L up) (L (across j)) / ‖L up‖^2

theorem quotient_smooth (j : Fin 2) {L : LinearView} (hl : L up ≠ 0) :
    ContDiffAt ℝ ∞ (quotient j) L := by
  have hu : ContDiffAt ℝ ∞ (fun T : LinearView => T up) L :=
    contDiffAt_id.clm_apply contDiffAt_const
  have hw : ContDiffAt ℝ ∞ (fun T : LinearView => T (across j)) L :=
    contDiffAt_id.clm_apply contDiffAt_const
  exact ((hu.inner ℝ hw).neg).div ((hu.norm ℝ hl).pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hl))

theorem slope_jets (h : RegularPolar hs R) (hne : S.Nonempty) (hr : s.b < R)
    (hj : AxisJets s S) (hc : ColumnJoint hs R) (j : Fin 2) :
    Uniform.Jets 3 0 (Boundary.interior s.D)
      (fun n : S => fun q => slopeAt (view s.b n.val) q j) := by
  have hf := (view_jets h hne hr hj).derivative
  obtain ⟨C,_,hC⟩ := hf.step.1
  obtain ⟨d,hd,hd'⟩ := col_floor h hne hr hc
  let K := closedBall (0:LinearView) C ∩ {L | d ≤ ‖L up‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.clm_apply continuous_const).norm)
  have hm (a : S) : MapsTo (Uniform.first (fun n : S => view s.b n.val) a)
      (Boundary.interior s.D) K :=
    fun q hq => ⟨mem_closedBall_zero_iff.mpr (hC a q hq),hd' _ a.property q hq⟩
  exact hf.transform (interior_open _) le_rfl zero_le_one (hf.lip (cylinder_convex _))
    hk hm (fun L hL => quotient_smooth j (norm_pos_iff.mp (hd.trans_le hL.2)))

end Helmholtz.Simple.Upper.HalfOrder.Variation
end

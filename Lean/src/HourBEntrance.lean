import HourBGenerated
import P1S5GeometryControl

/-! The endpoint angle in the rigid lens is unwrapped, whereas the
physical incoming measure uses a half-open interval. Extend the flight
law to all entry arclengths, and compute the initial tangent by the
actual geodesic differential equation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary.Polar (EntranceLaw entryVector)
open Helmholtz.Paper.WKB (quarter quarter_formula)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Rigidity (arcTangent momentum)
open Helmholtz.Convexity (components)
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1300000

variable {b s p : ℝ} {n : Medium} {S : Set Medium} {u : Rays} {τ : ExitTimes}

theorem position_eq (b s : ℝ) :
    b • radial (s/b) = boundaryPoint b s := by
  ext i
  fin_cases i <;> simp [boundaryPoint,radial,PiLp.single_apply]

theorem tangent_eq (b s : ℝ) : radial (s/b+π/2) = arcTangent b s := by
  ext i
  fin_cases i <;> simp [arcTangent,radial,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,
    PiLp.single_apply]

theorem quarter_eq (b s : ℝ) :
    quarter (Helmholtz.Concentration.direction (s/b)) = arcTangent b s := by
  rw [quarter_formula]
  ext i
  fin_cases i <;> simp [Helmholtz.Concentration.direction,arcTangent,
    Helmholtz.Concentration.basisVec]

theorem momentum_eq (b : ℝ) (q : ℝ × ℝ) :
    inner ℝ (entryVelocity b q) (arcTangent b q.1) = q.2 := by
  rw [← tangent_eq,entryVelocity,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,radial_unit,radial_orthogonal]
  ring

theorem entrance (h : OpticalRays S b u τ) (hn : n ∈ S) : EntranceLaw n b u := by
  have hm : MeasurableSet (incomingWindow b) := measurableSet_Ico.prod measurableSet_Ioo
  filter_upwards [ae_restrict_mem hm] with q hq
  have hv := ((h.2 n hn).2 q hq).1
  have he : entryVector n u q = entryVelocity b q := by
    rw [entryVector,(components hv 0).1.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici (0:ℝ)),hv.1]
  rw [he,Helmholtz.Paper.Stationary.Polar.radial,quarter_eq]
  refine ⟨?_,momentum_eq b q⟩
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((entry_laws h.1 hq).2.1.trans (one_pow 2).symm)

theorem representative (hb : 1 < b) (s : ℝ) :
    ∃ t ∈ Ico (0:ℝ) (period b), radial (t/b) = radial (s/b) ∧
      radial (t/b+π/2) = radial (s/b+π/2) := by
  have hb' := zero_lt_one.trans hb
  have hL : 0 < period b := by unfold period; positivity
  let j : ℤ := ⌊s / period b⌋
  let t := s-(j:ℝ)*period b
  have ht : t ∈ Ico (0:ℝ) (period b) := by
    have h₁ : (j:ℝ) ≤ s/period b := Int.floor_le _
    have h₂ : s/period b < (j:ℝ)+1 := Int.lt_floor_add_one _
    unfold t
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hL).mp h₁),by linarith [(div_lt_iff₀ hL).mp h₂]⟩
  have hper (r : ℝ) : Function.Periodic (fun v ↦ radial (v/b+r)) (period b) := by
    intro v
    have he : (v+period b)/b+r = v/b+r+2*π := by
      rw [add_div,period,mul_div_cancel_right₀ _ hb'.ne']
      ring
    simp only [he,radial,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have hs (r : ℝ) : radial (t/b+r) = radial (s/b+r) := by
    have hx := (hper r).zsmul j t
    rw [zsmul_eq_mul,show t+(j:ℝ)*period b = s by unfold t; ring] at hx
    exact hx.symm
  exact ⟨t,ht,by simpa using hs 0,hs (π/2)⟩

theorem all_flights (hb : 1 < b) (hn : SimpleDisc n b) (s : ℝ) (hp : p ∈ momentum) :
    incomingPath n b (s,p) (selected n b (s,p)) := by
  obtain ⟨t,ht,he,hv⟩ := representative hb s
  have hq : (t,p) ∈ incomingWindow b := ⟨ht,hp⟩
  obtain ⟨x,T,hx,hrest⟩ := one_ray hb hn hq
  have h : ∃ q, incomingPath n b (s,p) q := by
    refine ⟨(x,T),?_,hrest⟩
    simpa only [entryVelocity,he,hv] using hx
  rw [selected,dif_pos h]
  exact Classical.choose_spec h

#print axioms entrance
#print axioms all_flights
end Helmholtz.Simple.Upper.Incoming
end

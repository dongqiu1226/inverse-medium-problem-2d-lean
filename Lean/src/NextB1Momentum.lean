import NextB1Transverse

/-! Recover the signed tangential momentum of an affine minimizer.
The radial sign is fixed by strict inwardness, not by taking an
arbitrary square root of the conserved energy. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (components)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.OpticalVariation (Admissible constantSpeed seg)
open Helmholtz.Simple.Rigidity (arcTangent tangential time momentum entry_variation)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2900000

variable {b s t R : ℝ} {n : Medium} {x y v : Plane}

theorem frame (θ : ℝ) (v : Plane) :
    v = inner ℝ v (radial θ) • radial θ +
      inner ℝ v (radial (θ+π/2)) • radial (θ+π/2) := by
  ext i
  fin_cases i <;> simp [radial,PiLp.inner_apply,Fin.sum_univ_two,PiLp.single_apply,
    Real.sin_add_pi_div_two,Real.cos_add_pi_div_two]
  · linear_combination -(v 0) * Real.sin_sq_add_cos_sq θ
  · linear_combination -(v 1) * Real.sin_sq_add_cos_sq θ

theorem frame_energy (θ : ℝ) (v : Plane) :
    (inner ℝ v (radial θ))^2 + (inner ℝ v (radial (θ+π/2)))^2 = ‖v‖^2 := by
  have h := congrArg (fun w => inner ℝ v w) (frame θ v)
  simp only [real_inner_self_eq_norm_sq,inner_add_right,real_inner_smul_right] at h
  simpa only [sq] using h.symm

theorem incoming_frame (hb : 1 < b) (hv : ‖v‖ = 1)
    (hi : inner ℝ (boundaryPoint b s) v < 0) :
    inner ℝ v (arcTangent b s) ∈ momentum ∧
    entryVelocity b (s,inner ℝ v (arcTangent b s)) = v := by
  have hr := zero_lt_one.trans hb
  rw [← position_eq,real_inner_smul_left,real_inner_comm] at hi
  have ha := neg_of_mul_neg_right hi hr.le
  have he := frame_energy (s/b) v
  rw [hv,one_pow] at he
  rw [← tangent_eq]
  constructor
  · exact ⟨by nlinarith [sq_pos_of_neg ha],by nlinarith [sq_pos_of_neg ha]⟩
  have hsq : Real.sqrt (1-(inner ℝ v (radial (s/b+π/2)))^2) =
      -inner ℝ v (radial (s/b)) := by
    rw [show 1-(inner ℝ v (radial (s/b+π/2)))^2 = (inner ℝ v (radial (s/b)))^2 by
      linarith,Real.sqrt_sq_eq_abs,abs_of_neg ha]
  simp only [entryVelocity,hsq,neg_smul,sub_neg_eq_add]
  rw [add_comm]
  exact (frame _ _).symm

theorem ValidPair.constant (h : ValidPair n b x y) :
    constantSpeed n.n (Boundary.path n x y) := by
  intro t ht
  have hd := (components h.sol t).1.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ ht)
  rw [OpticalVariation.spd,show derivWithin (Boundary.path n x y) seg t = _ from hd,
    length_identity n h.c1,h.length]
  exact h.speed t

theorem SmoothDisk.arclength_derivative (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    inner ℝ (Boundary.velocity n (boundaryPoint b s) (boundaryPoint b t)) (arcTangent b s) =
      distance n (boundaryPoint b s) (boundaryPoint b t) * parameter b n s t := by
  have hv := h.between hb hR s t
  have hγ : Admissible b (boundaryPoint b s) (boundaryPoint b t)
      (Boundary.path n (boundaryPoint b s) (boundaryPoint b t)) :=
    allowed_admissible (h.allowed hb hR s t)
  have heq : time b n.n s t = OpticalVariation.length n.n
      (Boundary.path n (boundaryPoint b s) (boundaryPoint b t)) :=
    (h.minimum hb.le hR (on_boundary hb s) (on_boundary hb t)).trans
      ((length_identity n hv.c1).trans hv.length).symm
  have hr := entry_variation hb (collar _ _) hγ hv.constant heq (h.away hb hR) he
  have hd : derivWithin (Boundary.path n (boundaryPoint b s) (boundaryPoint b t)) seg 0 =
      Boundary.velocity n (boundaryPoint b s) (boundaryPoint b t) :=
    (components hv.sol 0).1.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,zero_le_one⟩)
  rw [tangential,hd,real_inner_comm,length_identity n hv.c1,hv.length] at hr
  rw [parameter,mul_neg]
  exact eq_neg_of_add_eq_zero_left hr

theorem SmoothDisk.incident (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    let d := distance n (boundaryPoint b s) (boundaryPoint b t)
    parameter b n s t ∈ momentum ∧
    d • entryVelocity b (s,parameter b n s t) =
      Boundary.velocity n (boundaryPoint b s) (boundaryPoint b t) := by
  let x := boundaryPoint b s
  let y := boundaryPoint b t
  let d := distance n x y
  have hv := h.between hb hR s t
  have hd : 0 < d := hv.positive he
  have hx : ‖x‖ = b := PhaseLift.Single.boundary_radius (zero_lt_one.trans hb) _
  have hu : ‖Boundary.velocity n x y‖ = d := by
    unfold d distance initialSpeed
    rw [n.exterior x (hb.le.trans_eq hx.symm),Real.sqrt_one,one_mul]
  have hunit : ‖d⁻¹ • Boundary.velocity n x y‖ = 1 := by
    rw [norm_smul,hu,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_cancel₀ hd.ne']
  have hi : inner ℝ (boundaryPoint b s) (d⁻¹ • Boundary.velocity n x y) < 0 := by
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hd) (hv.inward hb he hx)
  have hp := incoming_frame hb hunit hi
  have hj : inner ℝ (d⁻¹ • Boundary.velocity n x y) (arcTangent b s) = parameter b n s t := by
    rw [real_inner_smul_left,h.arclength_derivative hb hR he,inv_mul_cancel_left₀ hd.ne']
  rw [hj] at hp
  exact ⟨hp.1,by rw [hp.2]; exact smul_inv_smul₀ hd.ne' _⟩

#print axioms incoming_frame
#print axioms SmoothDisk.incident
end Helmholtz.Simple.Upper.Incoming.Boundary
end

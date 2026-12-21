import NextB1Remainder

/-! Factor the normalized launch defect before dividing the distance.
At zero separation the defect equals half the Christoffel term.
The exact square-root identity is applied to unit directions only, so
no extension of that identity to an open set of directions is assumed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Jets
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (accelerationTerm)
open Helmholtz.P1S5Polar (Polar Coeffs)
open Helmholtz.WFB1.Rays (distanceSlope distance_split slope_at_zero)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2400000

variable {n : Medium} {p : Polar} {R : ℝ}

def defect (n : Medium) (p : Polar) :=
  if p.2.1 = 0 then (1/2:ℝ) • accelerationTerm n p.1 p.2.2
    else p.2.1⁻¹ • (p.2.1⁻¹ • velocity n p.1 (endPoint p) - p.2.2)

def normalizedV (n : Medium) (p : Polar) := p.2.2 + p.2.1 • defect n p

def slope (n : Medium) (p : Polar) :=
  distanceSlope (a n p) p.2.1 p.2.2 (defect n p)

def g (n : Medium) : Coeffs := ⟨a n,ell n,divided (slope n),fun _ => 0,b₂ n⟩

theorem defect_initial (n : Medium) (p : Polar) :
    defect n (face p) = (1/2:ℝ) • accelerationTerm n p.1 p.2.2 := by
  simp [defect,face]

theorem normalizedV_eq (n : Medium) (hp : p.2.1 ≠ 0) :
    p.2.1 • normalizedV n p = velocity n p.1 (endPoint p) := by
  rw [normalizedV,defect,if_neg hp,smul_inv_smul₀ hp,
    show p.2.2 + (p.2.1⁻¹ • velocity n p.1 (endPoint p)-p.2.2) =
      p.2.1⁻¹ • velocity n p.1 (endPoint p) by abel,smul_inv_smul₀ hp]

theorem slope_initial (n : Medium) (hp : ‖p.2.2‖ = 1) :
    slope n (face p) = ell n p := by
  rw [slope,defect_initial]
  exact slope_at_zero n p.1 hp

theorem exact_distance (n : Medium) (hp : ‖p.2.2‖ = 1) :
    (g n).D p = a n p * ‖normalizedV n p‖ := by
  have hs := distance_split (a n p) p.2.1 hp (defect n p)
  change a n p * ‖normalizedV n p‖ = a n p + p.2.1 * slope n p at hs
  have he := divided_eq (slope n) p
  rw [slope_initial n hp] at he
  rw [hs,he]
  change a n p + p.2.1 * ell n p + p.2.1 * p.2.1 * divided (slope n) p = _
  ring

theorem expansion (hn : ContDiff ℝ 4 n.n) (R : ℝ) : Expansion n R (g n) := by
  constructor
  · intro p hp hr
    rw [exact_distance n (sector_unit hp),distance,initialSpeed,
      ← normalizedV_eq n hr.ne',norm_smul,Real.norm_of_nonneg hr.le,a]
    ring
  intro p _
  exact weight_formula hn p

theorem normalizedV_ne (hs : SimpleDisc n R) (hp : p ∈ sector R) : normalizedV n p ≠ 0 := by
  rcases hp.1.2.1.1.eq_or_lt with hz|hr
  · have hu : p.2.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq (sector_unit hp).symm)
    simpa only [normalizedV,← hz,zero_smul,add_zero] using hu
  have h : ValidPair n R p.1 (endPoint p) := ⟨hs,hp.2.1,hp.2.2⟩
  have hd := h.positive (sector_distinct hp hr)
  intro h₀
  rw [distance,initialSpeed,← normalizedV_eq n hr.ne',h₀,smul_zero,norm_zero,mul_zero] at hd
  exact lt_irrefl _ hd

theorem distance_positive (hs : SimpleDisc n R) (hp : p ∈ sector R) :
    0 < (g n).D p := by
  rw [exact_distance n (sector_unit hp)]
  exact mul_pos (a_pos n _) (norm_pos_iff.mpr (normalizedV_ne hs hp))

theorem face_sector (hp : p ∈ sector R) : face p ∈ sector R := by
  have he : endPoint (face p) = p.1 := by simp [face,endPoint,Helmholtz.P1S5Polar.endpoint]
  exact ⟨⟨hp.1.1,⟨le_rfl,hp.1.2.1.1.trans hp.1.2.1.2⟩,hp.1.2.2⟩,
    hp.2.1,by rw [he]; exact hp.2.1⟩

theorem slope_regular (hn : ContDiff ℝ 4 n.n) (hs : SimpleDisc n R) (hp : p ∈ sector R)
    (hf : ContDiffAt ℝ 3 (defect n) p) : ContDiffAt ℝ 3 (slope n) p := by
  have hv : ContDiffAt ℝ 3 (fun q : Polar => q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hr : ContDiffAt ℝ 3 (fun q : Polar => q.2.1) p := r.contDiff.contDiffAt
  have hu : ContDiffAt ℝ 3 (normalizedV n) p := hv.add (hr.smul hf)
  have hh := hu.norm ℝ (normalizedV_ne hs hp)
  exact (((a_regular hn).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).contDiffAt.mul
    ((contDiffAt_const.mul (hv.inner ℝ hf)).add (hr.mul (hf.norm_sq ℝ)))).div
    (contDiffAt_const.add hh) (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'

theorem remainder_regular (hn : ContDiff ℝ 4 n.n) (hs : SimpleDisc n R)
    (hf : ∀ q ∈ sector R, ContDiffAt ℝ 3 (defect n) q) (hp : p ∈ sector R) :
    ContDiffAt ℝ 2 (g n).b₀ p :=
  divided_regular (slope_regular hn hs hp (hf p hp))
    (slope_regular hn hs (face_sector hp) (hf _ (face_sector hp)))

#print axioms expansion
#print axioms distance_positive
#print axioms remainder_regular
end Helmholtz.Simple.Upper.Incoming.Boundary.Jets
end

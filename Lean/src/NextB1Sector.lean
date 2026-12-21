import RealRay
import NextB1Aggregate

/-! Use a polar compactification with both endpoints in the specified
closed disk. In particular the zero face has all unit directions;
it is not collapsed to one point in the topology of the jets. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.P1S5Polar (Polar Joint Coeffs coords radius coords_mem domain domain_compact
  coords_norm radius_pos endpoint_coords endpoint_smooth Bounded)
open Helmholtz.WFB1.Jacobi (Path FieldAt field_value scaled solve coeff coeff_area)
open scoped Topology Real ContDiff unitInterval

set_option maxHeartbeats 2000000
variable {R : ℝ} {p : Polar} {x y : Plane}

abbrev endPoint := Helmholtz.P1S5Polar.endpoint

def sector (R : ℝ) : Set Polar :=
  domain (2*R) ∩ {p | ‖p.1‖ ≤ R ∧ ‖endPoint p‖ ≤ R}

theorem compact_sector (R : ℝ) : IsCompact (sector R) :=
  (domain_compact _).inter_right
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le endpoint_smooth.continuous.norm continuous_const))

theorem sector_pair (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (he : x ≠ y) :
    coords (x,y) ∈ sector R := by
  have hr : radius (x,y) ≤ 2*R :=
    (norm_sub_le y x).trans (by linarith)
  have hx' : ‖x‖ ≤ 2*R := by linarith [norm_nonneg x]
  exact ⟨coords_mem (p:=(x,y)) he hx' hr,hx,by
    rw [endPoint,endpoint_coords (x,y) he]; exact hy⟩

theorem sector_unit (hp : p ∈ sector R) : ‖p.2.2‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using hp.1.2.2

theorem sector_radius (hp : p ∈ sector R) :
    radius (p.1,endPoint p) = p.2.1 := by
  change ‖p.1+p.2.1 • p.2.2-p.1‖ = _
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.1.2.1.1,sector_unit hp,mul_one]

theorem sector_distinct (hp : p ∈ sector R) (hr : 0 < p.2.1) : p.1 ≠ endPoint p := by
  have he : 0 < radius (p.1,endPoint p) := (sector_radius hp).symm ▸ hr
  exact (sub_ne_zero.mp (norm_pos_iff.mp he)).symm

theorem sector_coords (hp : p ∈ sector R) (hr : 0 < p.2.1) :
    coords (p.1,endPoint p) = p := by
  rw [coords,sector_radius hp]
  change (p.1,p.2.1,p.2.1⁻¹ • (p.1+p.2.1 • p.2.2-p.1)) = _
  rw [add_sub_cancel_left,inv_smul_smul₀ hr.ne']

theorem jacobi_on_face (g : Coeffs) (K : Polar → Path) (hr : p.2.1 = 0) :
    (coeff g K).J p = 1 := by
  simp [Coeffs.J,hr]

theorem jacobi_lower (g : Coeffs) (K : Polar → Path)
    (hp : p ∈ sector R) (hd : 0 < g.D p)
    (hj : 0 < p.2.1 → ∃ j, 0 < j ∧ FieldAt (p.2.1*g.D p) (K p) j) :
    0 < (coeff g K).J p := by
  rcases hp.1.2.1.1.eq_or_lt with hz|hr
  · rw [jacobi_on_face _ _ hz.symm]
    exact one_pos
  obtain ⟨j,hj',hf⟩ := hj hr
  rw [field_value hf] at hj'
  rw [coeff_area]
  exact pos_of_mul_pos_right hj' (mul_pos hr hd).le

theorem sector_pair_flip (hp : p ∈ sector R) (hr : 0 < p.2.1) :
    coords (endPoint p,p.1) ∈ sector R ∧
    radius (endPoint p,p.1) = p.2.1 := by
  refine ⟨sector_pair hp.2.2 hp.2.1 (sector_distinct hp hr).symm,?_⟩
  exact (norm_sub_rev _ _).trans (sector_radius hp)

#print axioms compact_sector
#print axioms sector_coords
#print axioms jacobi_lower
end Helmholtz.Simple.Upper.Incoming.Boundary
end

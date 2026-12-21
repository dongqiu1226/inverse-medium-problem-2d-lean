import HourBJoint

/-! A uniform bound for point sources on a bounded frequency interval.
The pole is kept away from the integration disk. For bounded receivers
outside the disk only the incident wave needs separation, since the
scattered part is tested against the global disk Green row. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Data (Medium)
open Helmholtz.Simple.Upper
open Helmholtz.Paper.WKB (freesource freeRay hankelScale TwoOrders hankel_scale_norm)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open Helmholtz.Direct.Comparison (InUnit freeField freeKernel)
open Helmholtz.Concentration.LocalResolvent (errorSource)
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
local notation "Pt" => Helmholtz.Data.Plane
variable {H : Profile} {k K C M r : ℝ} {n : Medium} {R : WholeMap} {S : Set Medium}

def incidentPrice (r : ℝ) := 1/(2*Real.sqrt r)
def columnPrice (r : ℝ) := Real.sqrt (unitDisk.real univ * incidentPrice r ^ 2)

theorem free_separated (c : ClassicalFacts H) (hk : 0 < k) (hr : 0 < r)
    {x y : Pt} (hx : r ≤ ‖x-y‖) :
    ‖freesource H y k x‖ ≤ incidentPrice r := by
  have hh := hr.trans_le hx
  rw [freesource,freeRay,norm_mul,hankel_scale_norm]
  refine (mul_le_mul_of_nonneg_left (zero_decay c.nicholson (mul_pos hk hh))
    (by positivity : 0 ≤ Real.sqrt k/4)).trans ?_
  rw [Real.sqrt_mul hk.le]
  have h₀ := Real.sqrt_pos.mpr hk
  have h₁ := Real.sqrt_pos.mpr hr
  have h₂ := Real.sqrt_le_sqrt hx
  unfold incidentPrice
  calc
    _ = 1/(2*Real.sqrt ‖x-y‖) := by field_simp <;> ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem incident_column (c : ClassicalFacts H) (s : Survey) (hk : 0 < k) (t : ℝ) :
    ∃ p : Bulk, ‖p‖ ≤ columnPrice (s.b-1) ∧
      ∀ᵐ x ∂unitDisk, freesource H (boundaryPoint s.b t) k x = 1*p x := by
  have hb := s.hd.trans s.hb
  have hb' := zero_lt_one.trans hb
  have hi := inv_lt_one_of_one_lt₀ hb
  let q := source c.relations c.nicholson hi hk hb' (full_geometry hb) (t/s.b)
  let p : Bulk := (Real.sqrt k:ℂ) • q
  have hp := source_value c.relations c.nicholson hi hk hb' (full_geometry hb) (t/s.b)
  have he : ∀ᵐ x ∂unitDisk, freesource H (boundaryPoint s.b t) k x = 1*p x := by
    filter_upwards [hp,Lp.coeFn_smul (Real.sqrt k:ℂ) q] with x hx hy
    change q x = _ at hx
    rw [one_mul,freeKernelE]
    change _ = ((Real.sqrt k:ℂ) • q) x
    rw [hy,Pi.smul_apply,smul_eq_mul,hx]
  refine ⟨p,?_,he⟩
  have h : Integrable (fun x => ‖p x‖^2) unitDisk :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)
  apply Real.le_sqrt_of_sq_le
  rw [Columns.energy_id]
  refine (integral_mono_ae h (integrable_const (incidentPrice (s.b-1)^2)) ?_).trans_eq ?_
  · filter_upwards [he,unit_ae] with x hx hy
    rw [one_mul] at hx
    rw [← hx]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply free_separated c hk (sub_pos.mpr hb)
    rw [norm_sub_rev]
    exact (show s.b-1 ≤ ‖boundaryPoint s.b t‖ - ‖x‖ by
      rw [boundary_radius hb']; linarith).trans (norm_sub_norm_le _ _)
  rw [integral_const,smul_eq_mul]

theorem column_growth (hm : 0 ≤ M) (hn : MaterialBound M n.n)
    (hc : 0 ≤ C) (hr : CutAt H n k C R) (hk : 1 ≤ k) (hK : k ≤ K)
    {p : Bulk} {B : ℝ} (hp : ‖p‖ ≤ B) :
    ‖multiply hm hn (incidentSolve hm hn k (compress R) p)‖ ≤
      M * (B+K^2*(C*(M*B))) := by
  have hk' := zero_lt_one.trans_le hk
  have he := (density_spec hm hn).2.2.2
  have hf (u : Bulk) : ‖multiply hm hn u‖ ≤ M*‖u‖ :=
    ((multiply hm hn).le_opNorm u).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hu := (compress_contract R).trans (hr.norm.trans (div_le_self hc hk))
  have hv := ((compress R).le_opNorm (multiply hm hn p)).trans
    ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((hf p).trans (mul_le_mul_of_nonneg_left hp hm)) hc))
  refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hm)
  rw [incidentSolve]
  refine (norm_add_le _ _).trans (add_le_add hp ?_)
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk'.le]
  exact mul_le_mul (pow_le_pow_left₀ hk'.le hK 2) hv (norm_nonneg _) (sq_nonneg _)

theorem scattered_identity (c : ClassicalFacts H) (h : TwoOrders H)
    (hm : 0 ≤ M) (hn : MaterialBound M n.n) (hd : ContDiff ℝ 1 n.n)
    (hk : 0 < k) (s : Survey) (o : Observation) (t : ℝ) {p : Bulk}
    (he : ∀ᵐ x ∂unitDisk, pointField s (canonicalObservationE c h o) n k t x = 1*p x)
    (x : Pt) :
    ∃ w : Bulk, ‖w‖ ≤ Real.sqrt (strength k^2*diskMass) ∧
      scatteredColumn s (canonicalObservationE c h o) H n k x t =
        inner ℂ w (multiply hm hn p) := by
  obtain ⟨w,hw,hv⟩ := joint_kernel_row c hk x
  refine ⟨w,hw,?_⟩
  let U := pointField s (canonicalObservationE c h o) n k t
  let B := freesource H (boundaryPoint s.b t) k
  obtain ⟨h₁,h₂,h₃⟩ := canonicalFieldE c h s o hd hk t
  have h₄ := sourceE_free c hm hn hk h₁ h₂ (freePointE c s hk t)
    (freeRadiatesE h hk _) h₃ he
  let f := fun z ↦ freeKernel H k x z*((k:ℂ)^2*errorSource 1 n.n U z)
  have h₅ : InUnit f := by
    intro z hz
    simp [f,errorSource,n.exterior z hz]
  change (U-B) x = inner ℂ w (multiply hm hn p)
  rw [h₄,← hv]
  change (∫ z, f z) = _
  rw [h₅.integral]
  obtain ⟨hden,_,hact,_⟩ := density_spec hm hn
  have hnz : ∀ᵐ z ∂unitDisk, z ≠ x := ae_restrict_of_ae (by apply ae_iff.mpr; simp)
  refine integral_congr_ae ?_
  filter_upwards [he,hden,hact p,hnz] with z hz hu ha hx
  have hz' : ‖x-z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm)
  simp only [f,U,green,if_neg hz',abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _)),
    freeKernel,norm_sub_rev z x,errorSource,Pi.one_apply,Complex.ofReal_one,hz,ha,hu,material,
    Complex.ofReal_sub]
  push_cast
  ring

def scatteringPrice (b C M K : ℝ) :=
  let B := columnPrice (b-1)
  Real.sqrt (strength K^2*diskMass) * (M * (B+K^2*(C*(M*B))))

theorem scattered_bound (c : ClassicalFacts H) (h : TwoOrders H)
    (hm : 0 ≤ M) (hn : MaterialBound M n.n) (hd : ContDiff ℝ 1 n.n)
    (hc : 0 ≤ C) (hr : CutAt H n k C R) (hk : 1 ≤ k) (hK : k ≤ K)
    (s : Survey) (o : Observation) (t : ℝ) (x : Pt) :
    ‖scatteredColumn s (canonicalObservationE c h o) H n k x t‖ ≤
      scatteringPrice s.b C M K := by
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨p,hp,he⟩ := incident_column c s hk' t
  obtain ⟨h₁,h₂,h₃⟩ := canonicalFieldE c h s o hd hk' t
  have h₄ := sourceE_disk hm hn hk' hr.cut h₁ h₂ (freePointE c s hk' t)
    (freeRadiatesE h hk' _) h₃ he
  obtain ⟨w,hw,hv⟩ := scattered_identity c h hm hn hd hk' s o t h₄ x
  have hh : strength k ≤ strength K :=
    div_le_div_of_nonneg_right (mul_le_mul hK (Real.sqrt_le_sqrt hK)
      (Real.sqrt_nonneg _) (hk'.le.trans hK)) (by norm_num)
  have hg := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ strength k by unfold strength; positivity) hh 2) mass_positive)
  rw [hv]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hw.trans hg)
    (column_growth hm hn hc hr hk hK hp) (norm_nonneg _) (Real.sqrt_nonneg _))

theorem finite_field (c : ClassicalFacts H) (h : TwoOrders H) (g : Geometry S)
    (s : Survey) (o : Observation) (K : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → k ≤ K → ∀ t : ℝ,
      ∀ x : Pt, r ≤ ‖x-boundaryPoint s.b t‖ →
        ‖pointField s (canonicalObservationE c h o) n k t x‖ ≤ B := by
  obtain ⟨M,C,hm,hc,hu⟩ := all_cuts c g
  let U := scatteringPrice s.b C M K + incidentPrice r
  refine ⟨1+|U|,by positivity,?_⟩
  intro n hn k hk hk' t x hx
  obtain ⟨ha,hb,hv⟩ := hu n hn
  obtain ⟨R,hR⟩ := hv k hk
  have he := scattered_bound c h hm ha hb hc hR hk hk' s o t x
  have hf := free_separated c (zero_lt_one.trans_le hk) hr hx
  refine (norm_le_norm_sub_add _ (freesource H (boundaryPoint s.b t) k x)).trans ?_
  exact (add_le_add he hf).trans ((le_abs_self U).trans (le_add_of_nonneg_left zero_le_one))

#print axioms scattered_bound
#print axioms finite_field
end Helmholtz.Optimality.AngularParity.Disk.Wide
end

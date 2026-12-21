import HourEReverse
import CircularArclength

/-! Lemmas 5.1 and 5.7. Identify the arclength columns of the
point-source Green field as elements of the physical disk L² space.
All evaluations of elements of L² are made under an a.e. quantifier. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Simple.Upper
open Helmholtz.Simple.PhaseLift (edgeMeasure)
open Helmholtz.Simple.ContinuousBand (endpoints)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.Data (Medium)
open Helmholtz.Instability.FirstBorn.Kernels (complex_pair)
set_option maxHeartbeats 1400000
local notation "Pt" => Helmholtz.Data.Plane

variable {s : Survey} {o : Observation} {S : Set Medium} {H : Profile}
  {k C M : ℝ} {a b : Medium} {R T : WholeMap} {p : ℝ → Bulk}

theorem angular_integral (s : Survey) (f : ℝ → ℝ) :
    (∫ t, f (t/s.b) ∂perimeter s) = ∫ t, f t ∂radiusArc s.b := by
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  have he : arclength s.b = boundaryLength s.b := mul_comm _ _
  have hc := arclength_change hb f
  rw [intervalIntegral.integral_of_le (by unfold boundaryLength periodR; positivity),
    intervalIntegral.integral_of_le (by positivity)] at hc
  rw [perimeter,he,radiusArc,integral_smul_measure,ENNReal.toReal_ofReal hb.le,smul_eq_mul]
  exact hc

theorem angular_integral_pair (s : Survey) (f : ℝ × ℝ → ℝ) :
    (∫ t, f (t.1/s.b,t.2/s.b) ∂(perimeter s).prod (perimeter s)) =
      ∫ t, f t ∂(radiusArc s.b).prod (radiusArc s.b) := by
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  change (∫ t, f (t.1/s.b,t.2/s.b) ∂endpoints (period s.b)) = _
  rw [endpointE_eq,angleE_integral hb f,arcE_eq,boundary_pair hb.le,
    integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] <;> rfl

theorem physical_column (hm : 0 ≤ M) (hn : MaterialBound M a.n)
    (hk : 0 < k) (hR : cutResolvent R a.n k 7 7)
    (hs : pointSourcesE H s o S k) (ha : a ∈ S)
    (hp : ∀ t, ∀ᵐ x ∂unitDisk, p t x = pointKernel H k s.b t x) (t : ℝ) :
    ∀ᵐ x ∂unitDisk, bulk s o a k x t =
      Wcol k (correction k (compress R) (multiply hm hn)) p (t/s.b) x := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw t
  obtain ⟨hu,hv,hc⟩ := h₄ a ha
  have hh : ∀ᵐ x ∂unitDisk, w t x = (Real.sqrt k:ℂ)*p (t/s.b) x := by
    filter_upwards [h₃,hp (t/s.b)] with x hx hy
    rw [hx,hy]
  have he := sourceE_disk hm hn hk hR hu hv h₁ h₂ hc hh
  let y := incidentSolve hm hn k (compress R) (p (t/s.b))
  filter_upwards [he,Lp.coeFn_smul (Real.sqrt k:ℂ) y,ae_restrict_mem ball_meas] with x hx hy hz
  rw [bulk,if_pos (show x ∈ ball (0:Pt) 1 from hz)]
  change pointField s o a k t x = ((Real.sqrt k:ℂ) • y) x
  rw [hy,Pi.smul_apply,smul_eq_mul]
  exact hx

theorem op_from_columns {P : Probe} {w : ℝ → Bulk} {W : CircleSpace s.b →L[ℂ] Bulk}
    (hc : 0 ≤ C) (hw : Continuous w) (hW : Synthesizes s.b w W) (ht : ‖W‖ ≤ C)
    (he : ∀ t, ∀ᵐ x ∂unitDisk, P x t = w (t/s.b) x) :
    Columns.op (interior 1) (perimeter s) P C := by
  intro f hf
  let y : Bulk := hf.toLp f
  have hy (t : ℝ) : (∫ x, conj (P x t)*f x ∂interior 1) = inner ℂ (w (t/s.b)) y := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he t,hf.coeFn_toLp] with x hx hfx
    rw [complex_pair,hx]
    exact congrArg (conj (w (t/s.b) x) * ·) hfx.symm
  let z := ContinuousLinearMap.adjoint W y
  have hz : ‖z‖ ≤ C*‖y‖ := by
    refine ((ContinuousLinearMap.adjoint W).le_opNorm y).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow,Columns.energy_id z,show ‖y‖^2 = _ from Columns.energy_repr hf] at hz'
  simp_rw [hy]
  rw [angular_integral s (fun u ↦ ‖inner ℂ (w u) y‖^2)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hz'
  filter_upwards [adjoint_value hw hW y] with t ht'
  simp only [z,ht']

theorem cross_from_columns (hm : 0 ≤ M) (ha : MaterialBound M a.n) (hb : MaterialBound M b.n)
    {A B : MapB}
    (h₁ : ∀ t, ∀ᵐ x ∂unitDisk, bulk s o a k x t = Wcol k A p (t/s.b) x)
    (h₂ : ∀ t, ∀ᵐ x ∂unitDisk, bulk s o b k x t = Wcol k B p (t/s.b) x) :
    Columns.cross (interior 1) (perimeter s)
      (Columns.wt (delta a b) (bulk s o a k)) (bulk s o b k) =
      Real.sqrt (starEnergy k s.b (multiply hm ha - multiply hm hb) A B p) := by
  let G := starKernel k (multiply hm ha - multiply hm hb) A B p
  have hi (t : ℝ × ℝ) : Columns.bilinear (interior 1)
      (Columns.wt (delta a b) (bulk s o a k)) (bulk s o b k) t =
        G (t.1/s.b) (t.2/s.b) := by
    let y := Wcol k A p (t.1/s.b)
    let z := Wcol k B p (t.2/s.b)
    change _ = inner ℂ y (contrastMultiplication hm ha hb z)
    rw [MeasureTheory.L2.inner_def,Columns.bilinear]
    refine integral_congr_ae ?_
    filter_upwards [h₁ t.1,h₂ t.2,contrast_evaluation hm ha hb z] with x hx hy hz
    rw [Columns.wt,hx,hy,complex_pair,hz,map_mul,Complex.conj_ofReal]
    unfold delta y z
    ring
  rw [Columns.cross,Columns.size]
  simp_rw [hi]
  exact congrArg Real.sqrt (angular_integral_pair s (fun t ↦ ‖G t.1 t.2‖^2))

#print axioms physical_column
#print axioms op_from_columns
#print axioms cross_from_columns
end Helmholtz.Optimality.AngularParity.Disk.Wide
end

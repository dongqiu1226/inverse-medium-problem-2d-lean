import InxColumns
import CircularVector

/-!
Lemma 5.1, TeX 1447–1473. Both incident wave fields in L² of a finite
spatial measure. First expand on every point of the plane. Then use a
uniform tail only on the actual support. No bound on the norm of the
Fourier argument is required for the pointwise series.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Simple.CircularData Helmholtz.Concentration

theorem wave_cells_norm {k : ℝ} (hk : 0 ≤ k) (p : ℂ) (t : ℝ) :
    Summable (fun z => ‖scalarCell k p t z‖) := by
  have hs := major_pair (show 0 ≤ 4*k*‖p‖ by positivity)
  apply hs.congr
  intro z
  obtain ⟨h₁,h₂⟩ := argument_size hk p t
  rw [scalarCell,monomial,norm_mul,term_norm,term_norm,h₁,h₂,major,major,
    show 4*k*‖p‖/8 = k/2*‖p‖ by ring]

theorem wave_cells_sum {k : ℝ} (hk : 0 ≤ k) (p : ℂ) (t : ℝ) :
    HasSum (scalarCell k p t) (turn (k*ray p t)) := by
  have hs := (wave_cells_norm hk p t).of_norm.hasSum
  have ht : Tendsto (fun L => ∑ z ∈ box L, scalarCell k p t z) atTop
      (𝓝 (∑' z, scalarCell k p t z)) := by
    have hbox : Tendsto (fun F : Finset (ℕ × ℕ) => ∑ z ∈ F, scalarCell k p t z) atTop
        (𝓝 (∑' z, scalarCell k p t z)) := hs
    exact hbox.comp box_exhaustive
  have hz := (exp_series (positiveArg k p t)).tendsto_sum_nat
  have hw := (exp_series (negativeArg k p t)).tendsto_sum_nat
  have he (L : ℕ) : (∑ z ∈ box L, scalarCell k p t z) =
      taylor (positiveArg k p t) L * taylor (negativeArg k p t) L := by
    rw [box,Finset.sum_product]
    simp only [scalarCell,monomial,taylor,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hm : Tendsto (fun L => ∑ z ∈ box L, scalarCell k p t z) atTop
      (𝓝 (turn (k*ray p t))) := by
    simp_rw [he]
    rw [wave_split]
    exact hz.mul hw
  rw [← tendsto_nhds_unique ht hm]
  exact hs

theorem wave_groups_sum {k : ℝ} (hk : 0 ≤ k) (p : ℂ) (t : ℝ) :
    HasSum (fun n => sectionMode (scalarGrouped k p) n t) (turn (k*ray p t)) := by
  have hs : HasSum (fun z : Σ n : ℤ, Fiber n => scalarCell k p t z.2.val)
      (turn (k*ray p t)) :=
    (Equiv.sigmaFiberEquiv winding).hasSum_iff.mpr (wave_cells_sum hk p t)
  refine hs.sigma ?_
  intro n
  have he : (fun z : Fiber n => scalarCell k p t z.val) =
      fun z : Fiber n => character (-n) t • scalarCell k p 0 z.val := by
    funext z
    have hm : winding (z.val.1,z.val.2) = n := z.property
    rw [scalarCell,monomial_angle,hm,same_character,smul_eq_mul] <;> rfl
  change HasSum (fun z : Fiber n => scalarCell k p t z.val)
    (sectionMode (scalarGrouped k p) n t)
  rw [he]
  have hf : Summable (fun z : Fiber n => ‖scalarCell k p 0 z.val‖) :=
    (wave_cells_norm hk p 0).comp_injective Subtype.val_injective
  exact hf.of_norm.hasSum.const_smul (character (-n) t)

def dualCoord (z : Plane) := conj (Angular.coord z)

theorem dual_measurable : Measurable dualCoord := by
  exact (Complex.continuous_conj.comp wide_coord_continuous).measurable

theorem dual_projection (z : Plane) (t : ℝ) :
    ray (dualCoord z) t = projection t z := by
  rw [ray_eq,dualCoord,projection]
  simp [Angular.coord]
  <;> ring

theorem complex_phase (n : ℕ) : Complex.I^(-(n:ℤ)) * (-1:ℂ)^n = Complex.I^n := by
  have he : (-1:ℂ)^n = Complex.I^n * Complex.I^n := by rw [← mul_pow,← sq,Complex.I_sq]
  rw [zpow_neg,zpow_natCast,he,inv_mul_cancel_left₀ (pow_ne_zero _ Complex.I_ne_zero)]

theorem wave_mode (k : ℝ) (z : Plane) (i : ℤ) :
    scalarGrouped k (dualCoord z) i = Complex.I^i * cylindrical k i z := by
  cases i with
  | ofNat j =>
    change scalarGrouped k (dualCoord z) (j:ℤ) =
      Complex.I^(j:ℤ) * ((Angular.unitCoord z)^j * bessel j (k*‖z‖))
    have hc : conj (conj (Angular.coord z)) = Angular.coord z := by simp
    rw [scalar_positive,zpow_natCast,dualCoord,Complex.norm_conj,
      hc,Angular.coord_norm,Angular.unitCoord,mul_assoc]
  | negSucc j =>
    change scalarGrouped k (dualCoord z) (-((j+1:ℕ):ℤ)) =
      Complex.I^(-((j+1:ℕ):ℤ)) * ((-1:ℂ)^(j+1) * (conj (Angular.unitCoord z))^(j+1) *
        bessel (j+1) (k*‖z‖))
    rw [scalar_negative,dualCoord,Complex.norm_conj,Angular.coord_norm,Angular.unitCoord,
      map_div₀,Complex.conj_ofReal,← mul_assoc,← mul_assoc,complex_phase]

theorem incident_series {k : ℝ} (hk : 0 ≤ k) (z : Plane) (t : ℝ) :
    HasSum (fun i : ℤ => character (-i) t * (Complex.I^i * cylindrical k i z))
      (turn (k*ray (dualCoord z) t)) := by
  have h := wave_groups_sum hk (dualCoord z) t
  simpa only [sectionMode,wave_mode,smul_eq_mul] using h

theorem outgoing_series {k : ℝ} (hk : 0 ≤ k) (z : Plane) (t : ℝ) :
    HasSum (fun i : ℤ => character (-i) t * ((-Complex.I)^i * cylindrical k i z))
      (turn (-k*ray (dualCoord z) t)) := by
  have he : -k*ray (dualCoord z) t = k*ray (dualCoord z) (t-π) := by
    rw [dual_projection,dual_projection,projection,projection,Real.cos_sub,Real.sin_sub,
      Real.cos_pi,Real.sin_pi]
    ring
  rw [he]
  have he' : (fun i : ℤ => character (-i) t * ((-Complex.I)^i * cylindrical k i z)) =
      fun i : ℤ => character (-i) (t-π) * (Complex.I^i * cylindrical k i z) := by
    funext i
    rw [character_half,show -Complex.I = (-1:ℂ)*Complex.I by ring,mul_zpow]
    ring
  rw [he']
  exact incident_series hk z (t-π)

theorem plane_rapid {k r : ℝ} (hk : 0 ≤ k) {z : Plane} (h : ‖z‖ ≤ r) (i : ℤ) :
    ‖cylindrical k i z‖ ≤ Real.exp (k*r*Real.sinh 1) * Real.exp (-1) ^ i.natAbs := by
  have hu : 0 ≤ Real.sinh 1 := by
    exact zero_le_one.trans (Helmholtz.Radial.ZeroOrder.sinh_lower zero_le_one)
  refine (cylindrical_abs k i z).trans
    ((bessel_tilt (mul_nonneg hk (norm_nonneg z)) zero_le_one _).trans ?_)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hk) hu
  linarith

variable (ν : Measure Plane) [IsFiniteMeasure ν]

def incoming (k : ℝ) := planeWave (μ := ν) dual_measurable k

def outgoing (k : ℝ) := planeWave (μ := ν) dual_measurable (-k)

theorem incoming_value (k t : ℝ) :
    ∀ᵐ z ∂ν, incoming ν k t z = turn (k*projection t z) := by
  filter_upwards [planeWave_value (μ := ν) dual_measurable k t] with z hz
  rw [incoming,hz,dual_projection]

theorem outgoing_value (k t : ℝ) :
    ∀ᵐ z ∂ν, outgoing ν k t z = turn (-k*projection t z) := by
  filter_upwards [planeWave_value (μ := ν) dual_measurable (-k) t] with z hz
  rw [outgoing,hz,dual_projection]

theorem plane_ae {k : ℝ} (hk : 0 ≤ k) (w : ℂ) (i : ℤ) :
    ∀ᵐ z ∂ν, planeMode w (columns ν hk) i z = w^i*cylindrical k i z := by
  filter_upwards [columns_value ν hk i,Lp.coeFn_smul (w^i) (columns ν hk i)] with z hz hs
  rw [planeMode,hs,Pi.smul_apply,smul_eq_mul,hz]

theorem expansion_both {k r : ℝ} (hk : 0 ≤ k) (hs : ∀ᵐ z ∂ν, ‖z‖ ≤ r) :
    Expansion (outgoing ν k) (planeMode (-Complex.I) (columns ν hk)) ∧
    Expansion (incoming ν k) (planeMode Complex.I (columns ν hk)) := by
  let b (i : ℤ) := Real.exp (k*r*Real.sinh 1) * Real.exp (-1)^i.natAbs
  have hb : Summable b :=
    (geometric_sum_int (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))).1.mul_left _
  have h₀ (i : ℤ) : 0 ≤ b i := by unfold b; positivity
  have ha (w : ℂ) (hw : ‖w‖ = 1) (i : ℤ) :
      ∀ᵐ z ∂ν, ‖planeMode w (columns ν hk) i z‖ ≤ b i := by
    filter_upwards [hs,plane_ae ν hk w i] with z hz he
    rw [he,norm_mul,norm_zpow,hw,one_zpow,one_mul]
    exact plane_rapid hk hz i
  have hw (w : ℂ) : ∀ᵐ z ∂ν, ∀ i : ℤ,
      planeMode w (columns ν hk) i z = w^i*cylindrical k i z :=
    ae_all_iff.mpr (plane_ae ν hk w)
  constructor
  · refine scalar_expansion hb h₀ (ha (-Complex.I) (by simp)) ?_
    intro t
    filter_upwards [hw (-Complex.I),planeWave_value (μ := ν) dual_measurable (-k) t]
      with z hz he
    unfold outgoing
    simp_rw [hz,he]
    exact outgoing_series hk z t
  · refine scalar_expansion hb h₀ (ha Complex.I (by simp)) ?_
    intro t
    filter_upwards [hw Complex.I,planeWave_value (μ := ν) dual_measurable k t]
      with z hz he
    unfold incoming
    simp_rw [hz,he]
    exact incident_series hk z t

#print axioms wave_cells_norm
#print axioms wave_cells_sum
#print axioms wave_groups_sum
#print axioms dual_measurable
#print axioms dual_projection
#print axioms complex_phase
#print axioms wave_mode
#print axioms incident_series
#print axioms outgoing_series
#print axioms plane_rapid
#print axioms incoming_value
#print axioms outgoing_value
#print axioms plane_ae
#print axioms expansion_both

end Helmholtz.Optimality.AngularParity.Disk.Wide
end

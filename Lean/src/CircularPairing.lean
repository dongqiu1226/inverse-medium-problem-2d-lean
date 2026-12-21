import CircularProjection

/-!
Lemma 5.1. Apply the two-variable projection to one bilinear response,
for the incident and outgoing plane waves and for the point source.
Jacobi–Anger and Graf series are explicit inputs, without assuming a
relation between the observed coefficients or a bound on them.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

abbrev Response (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E →L[ℂ] E →L[ℂ] ℂ

def measurement (B : Response E) (g f : ℝ → E) (c : ℂ) (β α : ℝ) :=
  c * B (g β) (f α)

def fourierEntry (F : Signal) (m n : ℤ) :=
  periodC⁻¹ * ∫ β, character (-m) β * (∫ α, character n α * F β α ∂angles) ∂angles

theorem weighted_mem {f : ℝ → E} (hf : Continuous f) (n : ℤ) :
    Integrable (fun t => character n t • f t) angles :=
  (((character_cont n).smul hf).continuousOn.integrableOn_compact
    (show IsCompact (Icc (0:ℝ) (2*π)) from isCompact_Icc)).mono_set Ioc_subset_Icc_self

theorem entry_measurement (B : Response E) {g f : ℝ → E}
    (hg : Continuous g) (hf : Continuous f) (c : ℂ) (m n : ℤ) :
    fourierEntry (measurement B g f c) m n =
      periodC⁻¹ * (c * B (moment g (-m)) (moment f n)) := by
  have hi (β : ℝ) : (∫ α, character n α * measurement B g f c β α ∂angles) =
      c * B (g β) (moment f n) := by
    rw [moment,← (B (g β)).integral_comp_comm (weighted_mem hf n),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with α
    rw [measurement,map_smul,smul_eq_mul]
    ring
  let L := (ContinuousLinearMap.apply ℂ ℂ (moment f n)).comp B
  have ho : B (moment g (-m)) (moment f n) =
      ∫ β, L (character (-m) β • g β) ∂angles :=
    (L.integral_comp_comm (weighted_mem hg (-m))).symm
  unfold fourierEntry
  congr 1
  rw [ho,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with β
  rw [hi,map_smul,smul_eq_mul]
  change _ = c * (character (-m) β * B (g β) (moment f n))
  ring

def Expansion (f : ℝ → E) (A : ℤ → E) : Prop :=
  Continuous f ∧ Summable (fun n => ‖A n‖) ∧
    ∀ t : ℝ, HasSum (fun n => sectionMode A n t) (f t)

def planeMode (z : ℂ) (V : ℤ → E) (n : ℤ) := z^n • V n
def pointMode (H : ℤ → ℂ) (V : ℤ → E) (n : ℤ) := (Complex.I/4 * H n) • V n

theorem entry_modes (B : Response E) {g f : ℝ → E}
    {G F : ℤ → E} (hg : Expansion g G) (hf : Expansion f F) (c : ℂ) (m n : ℤ) :
    fourierEntry (measurement B g f c) m n = periodC * c * B (G (-m)) (F n) := by
  rw [entry_measurement B hg.1 hf.1,
    series_projection G g hg.2.1 hg.2.2,series_projection F f hf.2.1 hf.2.2]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h := period_ne
  field_simp
  <;> ring

theorem far_mode (B : Response E) {V : ℤ → E} {g f : ℝ → E}
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V)) (c : ℂ) (m n : ℤ) :
    ‖fourierEntry (measurement B g f c) m n‖ =
      ‖c‖ * ‖periodC * B (V (-m)) (V n)‖ := by
  rw [entry_modes B hg hf,planeMode,planeMode]
  simp only [map_smul,ContinuousLinearMap.smul_apply]
  simp only [norm_mul,norm_smul,norm_zpow,norm_neg,Complex.norm_I,one_zpow,one_mul]
  ring

theorem point_mode (B : Response E) {V : ℤ → E} {H : ℤ → ℂ} {p : ℝ → E}
    (hp : Expansion p (pointMode H V)) (m n : ℤ) :
    ‖fourierEntry (measurement B p p 1) m n‖ =
      ‖H (-m)‖ * ‖H n‖ / 16 * ‖periodC * B (V (-m)) (V n)‖ := by
  rw [entry_modes B hp hp,pointMode,pointMode]
  simp only [map_smul,ContinuousLinearMap.smul_apply]
  simp only [norm_mul,norm_smul,norm_div,Complex.norm_I,norm_one]
  norm_num
  <;> ring

def farPrefactor (k : ℝ) := PhaseLift.wave (π/4) / (Real.sqrt (8*π*k) : ℂ)

theorem prefactor_sq {k : ℝ} (hk : 0 < k) : ‖farPrefactor k‖^2 = 1 / (8*π*k) := by
  rw [farPrefactor,norm_div,wave_norm,Complex.norm_real,Real.norm_eq_abs,div_pow,
    one_pow,sq_abs,Real.sq_sqrt (by positivity)]

theorem point_far_identity (B : Response E) {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    ‖fourierEntry (measurement B p p 1) m n‖^2 =
      π*k/32 * ‖H (-m)‖^2 * ‖H n‖^2 *
        ‖fourierEntry (measurement B g f (farPrefactor k)) m n‖^2 := by
  rw [point_mode B hp,far_mode B hg hf,mul_pow ‖farPrefactor k‖,prefactor_sq hk]
  field_simp [Real.pi_ne_zero,hk.ne']
  <;> ring

#print axioms weighted_mem
#print axioms entry_measurement
#print axioms entry_modes
#print axioms far_mode
#print axioms point_mode
#print axioms prefactor_sq
#print axioms point_far_identity
end Helmholtz.Simple.CircularData
end

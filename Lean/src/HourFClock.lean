import HourFAtlas

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Normalization of nearby covectors and the time change between
Hamilton flow and half-wave flow. Clamping the normalization away
from zero makes the auxiliary functions continuous on all phase
space, even though only the open annulus is used. -/

abbrev PhasePt := ℂ × ℂ

def radialNorm (M : Model ℂ) (x : PhasePt) := ‖x.2‖ / Real.sqrt (1+M.r x.1)
def magnitude (M : Model ℂ) (x : PhasePt) := max (1/2) (radialNorm M x)
def launch (M : Model ℂ) (x : PhasePt) : PhasePt :=
  (x.1, (magnitude M x)⁻¹ • (-x.2))

def phaseOpen (M : Model ℂ) (G : Set ℂ) :=
  {x : PhasePt | x.1 ∈ G ∧ 1/2 < radialNorm M x}

variable {M : Model ℂ} {«λ₀» : ℝ} {x : PhasePt} {G : Set ℂ}

theorem index_pos (bg : M.Background) (z : ℂ) : 0 < 1 + M.r z :=
  by linarith [(bg.range z).1]

theorem radial_cont (bg : M.Background) : Continuous (radialNorm M) :=
  continuous_snd.norm.div (continuous_const.add (M.sr.continuous.comp continuous_fst)).sqrt
    (fun x => (Real.sqrt_pos.mpr (index_pos bg x.1)).ne')

theorem magnitude_pos (M : Model ℂ) (x : PhasePt) : 0 < magnitude M x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem launch_cont (bg : M.Background) : Continuous (launch M) :=
  continuous_fst.prodMk (((continuous_const.max (radial_cont bg)).inv₀
    (fun x => (magnitude_pos M x).ne')).smul continuous_snd.neg)

theorem phase_open (bg : M.Background) (ho : IsOpen G) : IsOpen (phaseOpen M G) :=
  (ho.preimage continuous_fst).inter (isOpen_lt continuous_const (radial_cont bg))

theorem radial_char (bg : M.Background) (hx : M.Char x) : radialNorm M x = 1 := by
  have hp := Real.sqrt_pos.mpr (index_pos bg x.1)
  rw [radialNorm,div_eq_iff hp.ne',one_mul,← hx,Real.sqrt_sq (norm_nonneg _)]

theorem magnitude_char (bg : M.Background) (hx : M.Char x) : magnitude M x = 1 := by
  rw [magnitude,radial_char bg hx]
  norm_num

theorem launch_char (bg : M.Background) (hx : M.Char x) : launch M x = reverseP x := by
  rw [launch,magnitude_char bg hx,inv_one,one_smul]

theorem launch_on_shell (bg : M.Background) (hx : 1/2 < radialNorm M x) :
    M.Char (launch M x) := by
  have hp : 0 < radialNorm M x := by linarith
  have he : ‖x.2‖ = radialNorm M x * Real.sqrt (1+M.r x.1) :=
    (div_eq_iff (Real.sqrt_pos.mpr (index_pos bg x.1)).ne').mp rfl
  change ‖(magnitude M x)⁻¹ • (-x.2)‖^2 = 1+M.r x.1
  rw [norm_smul,norm_neg,magnitude,max_eq_right hx.le,Real.norm_of_nonneg (by positivity),
    he,inv_mul_cancel_left₀ hp.ne',Real.sq_sqrt (index_pos bg x.1).le]

variable (lee : LeeFlow (Phase ℂ))

def track (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) (x : PhasePt) (s : ℝ) : PhasePt :=
  let y := M.frozen lee 1 0 s (launch M x)
  (y.1, (-magnitude M x) • y.2)

def elapsed (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) («λ₀» : ℝ) (x : PhasePt) (s : ℝ) :=
  opticalTime M lee «λ₀» (launch M x) s

theorem track_cont (bg : M.Background) : Continuous (Function.uncurry (track M lee)) := by
  have hf := (M.frozen_smooth lee 1 0).comp
    (continuous_snd.prodMk ((launch_cont bg).comp continuous_fst))
  have hm : Continuous (magnitude M) := continuous_const.max (radial_cont bg)
  exact hf.fst.prodMk ((hm.comp continuous_fst).neg.smul hf.snd)

theorem elapsed_cont (bg : M.Background) («λ₀» : ℝ) :
    Continuous (Function.uncurry (elapsed M lee «λ₀»)) := by
  have hf := (M.frozen_smooth lee 1 0).comp
    (continuous_snd.prodMk ((launch_cont bg).comp continuous_fst))
  exact intervalIntegral.continuous_parametric_primitive_of_continuous
    (f:=fun x t => 2*«λ₀»*(1+M.r (M.frozen lee 1 0 t (launch M x)).1))
    (continuous_const.mul (continuous_const.add (M.sr.continuous.comp hf.fst)))

theorem clock_rate (M : Model ℂ) («λ₀» : ℝ) (x : PhasePt) :
    Continuous (fun t => 2*«λ₀»*(1+M.r (M.frozen lee 1 0 t x).1)) :=
  continuous_const.mul (continuous_const.add (M.sr.continuous.comp
    ((M.frozen_smooth lee 1 0).comp (continuous_id.prodMk continuous_const)).fst))

theorem clock_lower (bg : M.Background) («hλ» : 0 < «λ₀») (x : PhasePt)
    {a b : ℝ} (hab : a ≤ b) :
    «λ₀»*(b-a) ≤ opticalTime M lee «λ₀» x b - opticalTime M lee «λ₀» x a := by
  let g := fun t => 2*«λ₀»*(1+M.r (M.frozen lee 1 0 t x).1)
  have hg : Continuous g := clock_rate lee M «λ₀» x
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ:=volume) 0 a) (hg.intervalIntegrable a b)
  have hh : (∫ _ in a..b, «λ₀») ≤ ∫ t in a..b, g t := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hg.intervalIntegrable a b)
    intro t _
    unfold g
    nlinarith [(bg.range (M.frozen lee 1 0 t x).1).1]
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh
  exact hh.trans_eq (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he))

theorem track_initial (M : Model ℂ) (x : PhasePt) : track M lee x 0 = x := by
  simp only [track,M.frozen_init,launch,neg_smul,smul_inv_smul₀ (magnitude_pos M x).ne',
    neg_neg,Prod.mk.eta]

theorem track_shell (bg : M.Background) (hx : 1/2 < radialNorm M x) (s : ℝ) :
    ‖(track M lee x s).2‖^2 = magnitude M x ^ 2 * (1+M.r (track M lee x s).1) := by
  have hc := M.char_flow lee (launch_on_shell bg hx) s
  unfold Model.Char at hc
  simp only [track,norm_smul,norm_neg,Real.norm_of_nonneg (magnitude_pos M x).le,mul_pow,hc]

theorem track_char (bg : M.Background) (hx : M.Char x) (s : ℝ) :
    M.Char (track M lee x s) := by
  have hp : 1/2 < radialNorm M x := by rw [radial_char bg hx];norm_num
  unfold Model.Char
  rw [track_shell lee bg hp,magnitude_char bg hx,one_pow,one_mul]

/-- Hamilton equations for |ξ|/(λ √n), run backwards. The auxiliary
time s satisfies dt/ds = 2λ n. The conserved speed is ρ = |ξ|/√n. -/
def BackPath (M : Model ℂ) («λ₀» T : ℝ) (x : PhasePt) (V : Set PhasePt) : Prop :=
  ∃ (ρ b : ℝ) (X : ℝ → PhasePt) (t : ℝ → ℝ), 0 < ρ ∧ 0 < b ∧ X 0 = x ∧
    t 0 = 0 ∧ T ≤ t b ∧ ∀ s ∈ Icc 0 b,
    ‖(X s).2‖^2 = ρ^2*(1+M.r (X s).1) ∧
    HasDerivAt t (2*«λ₀»*(1+M.r (X s).1)) s ∧
    HasDerivAt (fun a => (X a).1) ((-2/ρ) • (X s).2) s ∧
    HasDerivAt (fun a => (X a).2) ((-ρ) • riesz ℂ (fderiv ℝ M.r (X s).1)) s ∧
    (t s ≤ T → X s ∈ V)

theorem back_path (bg : M.Background) («hλ» : 0 < «λ₀») {T : ℝ} (hT : 0 < T)
    (hx : 1/2 < radialNorm M x) {V : Set PhasePt}
    (hv : ∀ s ∈ Icc 0 (T/«λ₀»), elapsed M lee «λ₀» x s ≤ T → track M lee x s ∈ V) :
    BackPath M «λ₀» T x V := by
  let b := T/«λ₀»
  have hb : 0 < b := div_pos hT «hλ»
  have ht : elapsed M lee «λ₀» x 0 = 0 := by simp [elapsed,opticalTime]
  refine ⟨magnitude M x,b,track M lee x,elapsed M lee «λ₀» x,
    magnitude_pos M x,hb,track_initial lee _ _,ht,?_,?_⟩
  · have he := clock_lower lee bg «hλ» (launch M x) hb.le
    have heq : «λ₀»*b = T := by unfold b;field_simp
    change «λ₀»*(b-0) ≤ elapsed M lee «λ₀» x b - elapsed M lee «λ₀» x 0 at he
    rwa [ht,sub_zero,sub_zero,heq] at he
  intro s hs
  refine ⟨track_shell lee bg hx s,?_,?_,?_,hv s hs⟩
  · have hc := clock_rate lee M «λ₀» (launch M x)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  · have hh : (-2 / magnitude M x)*(-magnitude M x) = 2 := by
      have := magnitude_pos M x
      field_simp
      <;> ring
    simp only [track,smul_smul,hh]
    exact (M.frozen_ode lee 1 0 s (launch M x)).fst
  have hh : HasDerivAt (fun a => (M.frozen lee 1 0 a (launch M x)).2)
      (riesz ℂ (fderiv ℝ M.r (track M lee x s).1)) s := by
    have hd := M.frozen_ode lee 1 0 s (launch M x)
    simp only [velocity,zero_smul,add_zero] at hd
    exact hd.snd
  exact hh.const_smul (-magnitude M x)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end

import B8Normalization
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Helmholtz.P1S6HankelSector
import HourSourceLaw
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff
open Helmholtz.HourD Helmholtz.Radial
open Helmholtz.Optimality.AngularParity (turn turn_unit turn_add)
open Helmholtz.Optimality.AngularParity.Disk (hankelLead normalizedRadial)
namespace Helmholtz.HourD.HankelDecay.Horizontal
variable {z w : ℂ} {r C t : ℝ} {n : ℕ} {g : ℂ → ℂ}
set_option maxHeartbeats 700000
local notation "lineM" => volume.restrict (Ioi (0:ℝ))

def depth (z : ℂ) := z.re + |z.im|
def major (C : ℝ) (n : ℕ) (r : ℝ) := C * (r⁻¹ ^ n / (n.factorial:ℝ))
def envelope (C : ℝ) (n : ℕ) (r t : ℝ) := major C n (r+t) / (r+t)^2

theorem depth_pos (hz : 0 < z.re) : 0 < depth z :=
  add_pos_of_pos_of_nonneg hz (abs_nonneg _)

theorem depth_bound (hz : 0 < z.re) : ‖z‖ ≤ depth z := by
  simpa only [depth,abs_of_pos hz] using Complex.norm_le_abs_re_add_abs_im z

theorem plus_depth (z : ℂ) (t : ℝ) : depth (z+t) = depth z + t := by
  simp only [depth,Complex.add_im,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  ring

theorem major_nonneg (hC : 0 ≤ C) (hr : 0 < r) (n : ℕ) : 0 ≤ major C n r := by
  unfold major;positivity

theorem major_antitone (hC : 0 ≤ C) (hr : 0 < r) (hrt : r ≤ t) (n : ℕ) :
    major C n t ≤ major C n r := by
  unfold major
  have ht := hr.trans_le hrt
  gcongr

theorem major_sum (C r : ℝ) : Summable (fun n => major C n r) :=
  (Real.summable_pow_div_factorial r⁻¹).mul_left C

theorem envelope_nonneg (hC : 0 ≤ C) (hr : 0 < r) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ envelope C n r t :=
  div_nonneg (major_nonneg hC (by positivity) n) (sq_nonneg _)

theorem derive_major (C : ℝ) (n : ℕ) (hr : 0 < r) (ht : 0 ≤ t) :
    HasDerivAt (fun u => -major C (n+1) (r+u)) (envelope C n r t) t := by
  have h := ((hasDerivAt_id' t).const_add r).inv (by positivity : r+t ≠ 0)
  convert ((((h.pow (n+1)).div_const ((n+1).factorial:ℝ)).const_mul C).neg) using 1 <;> try rfl
  unfold envelope major
  rw [Nat.factorial_succ]
  push_cast
  try simp only [Pi.inv_apply]
  have hfn : 0 < (n.factorial:ℝ) := by positivity
  have hrt : 0 < r+t := by positivity
  field_simp <;> first | rfl | ring

theorem major_vanish (C : ℝ) (n : ℕ) (r : ℝ) :
    Tendsto (fun t => -major C (n+1) (r+t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => r+t) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have hi := (tendsto_inv_atTop_zero.comp ht).pow (n+1)
  simpa [major,Function.comp_def] using
    ((hi.div_const ((n+1).factorial:ℝ)).const_mul C).neg

theorem envelope_mem (hC : 0 ≤ C) (hr : 0 < r) (n : ℕ) :
    Integrable (envelope C n r) lineM :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ ht => derive_major C n hr ht)
    (fun _ ht => envelope_nonneg hC hr n (le_of_lt ht)) (major_vanish C n r)

theorem envelope_integral (hC : 0 ≤ C) (hr : 0 < r) (n : ℕ) :
    (∫ t, envelope C n r t ∂lineM) = major C (n+1) r := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ ht => derive_major C n hr ht) (envelope_mem hC hr n) (major_vanish C n r)
  simpa using h

def phase (t : ℝ) := -(Real.sin t : ℂ) * turn t
def amplitude (g : ℂ → ℂ) (z : ℂ) := g z / (4*z^2)
def kernel (g : ℂ → ℂ) (z : ℂ) (t : ℝ) := phase t * amplitude g (z+t)
def action (g : ℂ → ℂ) (z : ℂ) := ∫ t, kernel g z t ∂lineM

theorem phase_le (t : ℝ) : ‖phase t‖ ≤ 1 := by
  rw [phase,norm_mul,norm_neg,turn_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

theorem phase_cont : Continuous phase := by unfold phase turn;fun_prop

theorem amplitude_bound (hz : 0 < z.re) (hg : ‖g z‖ ≤ major C n (depth z)) :
    ‖amplitude g z‖ ≤ major C n (depth z)/(depth z)^2 := by
  have hd : depth z ≤ 2*‖z‖ := by
    unfold depth
    linarith only [Complex.re_le_norm z,Complex.abs_im_le_norm z]
  have h₁ := depth_pos hz
  have h₂ : (depth z)^2 ≤ 4*‖z‖^2 := by nlinarith
  rw [amplitude,norm_div,norm_mul,norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact div_le_div₀ ((norm_nonneg _).trans hg) hg (by positivity) h₂

theorem right_add (hz : 0 < z.re) (ht : 0 ≤ t) : 0 < (z+t).re := by
  simp only [Complex.add_re,Complex.ofReal_re]
  positivity

theorem kernel_bound (hz : 0 < z.re) (ht : 0 ≤ t)
    (hg : ‖g (z+t)‖ ≤ major C n (depth (z+t))) :
    ‖kernel g z t‖ ≤ envelope C n (depth z) t := by
  rw [kernel,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (phase_le t)).trans
  rw [envelope,← plus_depth]
  exact amplitude_bound (right_add hz ht) hg

theorem action_bound (hC : 0 ≤ C) (hz : 0 < z.re)
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g (z+t)‖ ≤ major C n (depth (z+t))) :
    ‖action g z‖ ≤ major C (n+1) (depth z) := by
  rw [action,← envelope_integral hC (depth_pos hz)]
  refine norm_integral_le_of_norm_le (envelope_mem hC (depth_pos hz) n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact kernel_bound hz (le_of_lt ht) (hg t (le_of_lt ht))

def Regular (g : ℂ → ℂ) := ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ g z

theorem amp_regular (hr : Regular g) : Regular (amplitude g) := by
  intro z hz
  have hn : z ≠ 0 := by intro h;simp [h] at hz
  exact (hr z hz).div (analyticAt_const.mul (analyticAt_id.pow 2)) (by simpa using hn)

theorem kernel_cont (hr : Regular g) (hz : 0 < z.re) :
    ContinuousOn (kernel g z) (Ioi (0:ℝ)) := by
  intro t ht
  have hc : Continuous (fun u : ℝ => z+u) := by fun_prop
  exact ((phase_cont.continuousAt).mul
    ((amp_regular hr _ (right_add hz (le_of_lt ht))).continuousAt.comp (f := fun u : ℝ => z+u) (x:=t) hc.continuousAt)).continuousWithinAt

theorem kernel_mem (hr : Regular g) (hz : 0 < z.re) (hC : 0 ≤ C)
    (hg : ∀ w : ℂ, 0 < w.re → ‖g w‖ ≤ major C n (depth w)) :
    Integrable (kernel g z) lineM := by
  apply (envelope_mem hC (depth_pos hz) n).mono'
    ((kernel_cont hr hz).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact kernel_bound hz (le_of_lt ht) (hg _ (right_add hz (le_of_lt ht)))

theorem inward {r : ℝ} (h : w ∈ Metric.closedBall z r) : z.re-r ≤ w.re := by
  rw [Metric.mem_closedBall,dist_eq_norm] at h
  have he := (Complex.abs_re_le_norm (w-z)).trans h
  rw [Complex.sub_re] at he
  linarith [abs_le.mp he]

theorem amp_derivative (hr : Regular g) (hC : 0 ≤ C)
    (hg : ∀ w : ℂ, 0 < w.re → ‖g w‖ ≤ major C n (depth w))
    (hd : 0 < r) (ht : 0 ≤ t) (hz : 2*r+t ≤ z.re) :
    ‖deriv (amplitude g) z‖ ≤ envelope C n r t / r := by
  have hh (w : ℂ) (hw : w ∈ Metric.closedBall z r) : r+t ≤ w.re := by
    linarith [inward hw]
  have hi : 0 < r+t := by positivity
  have h₁ : DiffContOnCl ℂ (amplitude g) (Metric.ball z r) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (amp_regular hr w (hi.trans_le (hh w (Metric.closure_ball_subset_closedBall hw)))).differentiableAt.differentiableWithinAt
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd h₁
  intro w hw
  have he := hh _ (Metric.sphere_subset_closedBall hw)
  have hw' := hi.trans_le he
  have hw'' : r+t ≤ depth w := he.trans (le_add_of_nonneg_right (abs_nonneg _))
  apply (amplitude_bound hw' (hg w hw')).trans
  unfold envelope
  exact div_le_div₀ (major_nonneg hC hi n) (major_antitone hC hi hw'' n)
    (by positivity) (pow_le_pow_left₀ hi.le hw'' 2)

theorem action_diff (hr : Regular g) (hC : 0 ≤ C)
    (hg : ∀ w : ℂ, 0 < w.re → ‖g w‖ ≤ major C n (depth w))
    (hz : 0 < z.re) : DifferentiableAt ℂ (action g) z := by
  let r := z.re/4
  have hd : 0 < r := by unfold r;positivity
  have hw (w : ℂ) (h : w ∈ Metric.ball z r) : 2*r ≤ w.re := by
    have he := inward (Metric.ball_subset_closedBall h)
    unfold r at *
    linarith
  let G := fun (w : ℂ) (t : ℝ) => phase t * deriv (amplitude g) (w+t)
  have hc : ContinuousOn (G z) (Ioi (0:ℝ)) := by
    intro t ht
    have hp := (amp_regular hr _ (right_add hz (le_of_lt ht))).deriv
    have hu : Continuous (fun u : ℝ => z+u) := by fun_prop
    exact (phase_cont.continuousAt.mul (hp.continuousAt.comp (f := fun u : ℝ => z+u) (x:=t) hu.continuousAt)).continuousWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=kernel g) (F':=G) (bound:=fun t => envelope C n r t / r)
    (Metric.ball_mem_nhds z hd) ?_ (kernel_mem hr hz hC hg)
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    ((envelope_mem hC hd n).div_const r) ?_).2.differentiableAt
  · filter_upwards [Metric.ball_mem_nhds z hd] with w h
    exact (kernel_mem hr (lt_of_lt_of_le (by positivity) (hw _ h)) hC hg).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w h
    unfold G
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (phase_le t)).trans
    apply amp_derivative hr hC hg hd (le_of_lt ht)
    rw [Complex.add_re,Complex.ofReal_re]
    linarith [hw _ h]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w h
    have hp := right_add (lt_of_lt_of_le (by positivity) (hw _ h)) (le_of_lt ht)
    have he := (amp_regular hr _ hp).differentiableAt.hasDerivAt
    have hd' := (he.comp w ((hasDerivAt_id' w).add_const (t:ℂ))).const_mul (phase t)
    rw [mul_one] at hd'
    exact hd'

theorem action_regular (hr : Regular g) (hC : 0 ≤ C)
    (hg : ∀ w : ℂ, 0 < w.re → ‖g w‖ ≤ major C n (depth w)) : Regular (action g) := by
  have hd : DifferentiableOn ℂ (action g) {w : ℂ | 0 < w.re} :=
    fun _ h => (action_diff hr hC hg h).differentiableWithinAt
  exact fun z hz => hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

#print axioms action_bound
#print axioms action_regular
end Helmholtz.HourD.HankelDecay.Horizontal
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff
open Helmholtz.HourD Helmholtz.Radial
open Helmholtz.Optimality.AngularParity (turn turn_unit turn_add)
open Helmholtz.Optimality.AngularParity.Disk (hankelLead normalizedRadial)
namespace Helmholtz.HourD.HankelDecay.Horizontal
variable {z w : ℂ} {r C t : ℝ} {n : ℕ} {g : ℂ → ℂ}
set_option maxHeartbeats 700000
local notation "lineM" => volume.restrict (Ioi (0:ℝ))

variable {H : Profile}

def term : ℕ → ℂ → ℂ
  | 0 => fun _ => hankelLead
  | n+1 => action (term n)

theorem term_bound (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    ‖term n z‖ ≤ major ‖hankelLead‖ n (depth z) := by
  induction n generalizing z with
  | zero => simp [term,major]
  | succ n ih =>
    rw [term]
    exact action_bound (norm_nonneg _) hz (fun u hu => ih _ (right_add hz hu))

theorem term_regular (n : ℕ) : Regular (term n) := by
  induction n with
  | zero => exact fun _ _ => analyticAt_const
  | succ n ih => exact action_regular ih (norm_nonneg _) (term_bound n)

theorem term_major (n : ℕ) (hr : 0 < r) (hrz : r ≤ z.re) :
    ‖term n z‖ ≤ major ‖hankelLead‖ n r :=
  (term_bound n z (hr.trans_le hrz)).trans (major_antitone (norm_nonneg _) hr
    (hrz.trans (le_add_of_nonneg_right (abs_nonneg _))) n)

def series (z : ℂ) := ∑' n, term n z

theorem series_regular : Regular series := by
  intro z hz
  let r := z.re/2
  have hr : 0 < r := half_pos hz
  have hopen : IsOpen {w : ℂ | r < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ series {w : ℂ | r < w.re} :=
    Complex.differentiableOn_tsum_of_summable_norm (F:=term) (major_sum ‖hankelLead‖ r)
      (fun i w hw => (term_regular i w (hr.trans hw)).differentiableAt.differentiableWithinAt)
      hopen (fun i _ hw => term_major i hr (le_of_lt hw))
  exact hd.analyticAt (hopen.mem_nhds (half_lt_self hz))

theorem series_tail (hz : 0 < z.re) (h : 1 ≤ ‖z‖) :
    ‖series z‖ ≤ ∑' n, major ‖hankelLead‖ n 1 := by
  have hb (n : ℕ) : ‖term n z‖ ≤ major ‖hankelLead‖ n 1 :=
    (term_bound n z hz).trans (major_antitone (norm_nonneg _) one_pos
      (h.trans (depth_bound hz)) n)
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb (major_sum ‖hankelLead‖ 1)
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb (major_sum ‖hankelLead‖ 1))

def prefixSum (n : ℕ) (z : ℂ) := ∑ i ∈ Finset.range n, term i z

theorem kernel_term (i : ℕ) (hz : 0 < z.re) : Integrable (kernel (term i) z) lineM :=
  kernel_mem (term_regular i) hz (norm_nonneg _) (term_bound i)

theorem kernel_sum (n : ℕ) (z : ℂ) :
    kernel (prefixSum n) z = fun t => ∑ i ∈ Finset.range n, kernel (term i) z t := by
  funext t
  simp only [kernel,amplitude,prefixSum,Finset.sum_div,Finset.mul_sum]

theorem prefix_succ (n : ℕ) (hz : 0 < z.re) :
    prefixSum (n+1) z = hankelLead + action (prefixSum n) z := by
  rw [action,kernel_sum,integral_finsetSum _ (fun i _ => kernel_term i hz),
    prefixSum,Finset.sum_range_succ',add_comm]
  rfl

theorem prefix_limit (hz : 0 < z.re) :
    Tendsto (fun n => prefixSum n z) atTop (𝓝 (series z)) := by
  have hs : Summable (fun i => term i z) :=
    (major_sum ‖hankelLead‖ z.re).of_norm_bounded (fun i => term_major i hz le_rfl)
  exact hs.hasSum.tendsto_sum_nat

def original (H : Profile) (z : ℂ) := normalizedRadial H z.re

theorem original_bound (c : ClassicalFacts H) (hz : 0 < z.re) :
    ‖original H z‖ ≤ major 2 0 (depth z) := by
  rw [original,normalizedRadial,norm_mul,norm_mul,turn_unit,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hp := Real.sqrt_pos.mpr hz
  refine (mul_le_mul_of_nonneg_left (zero_decay c.nicholson hz) hp.le).trans_eq ?_
  simp only [major,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  field_simp

theorem original_cont (c : ClassicalFacts H) (ht : 0 < t) :
    ContinuousAt (original H) (t:ℂ) := by
  have hp : ContinuousAt (H 0) t := (c.relations.1 _ ht).continuousAt
  have hg : ContinuousAt (normalizedRadial H) t := by
    unfold normalizedRadial turn
    fun_prop
  exact hg.comp (f:=Complex.re) (x:=(t:ℂ)) Complex.continuous_re.continuousAt

theorem kernel_original_mem (c : ClassicalFacts H) (ht : 0 < t) :
    Integrable (kernel (original H) t) lineM := by
  have ht' : 0 < (t:ℂ).re := ht
  have hc : ContinuousOn (kernel (original H) t) (Ioi (0:ℝ)) := by
    intro u hu
    have hu' : 0 < t+u := add_pos ht hu
    have hcc : ContinuousAt (original H) ((t:ℂ)+u) := by
      rw [← Complex.ofReal_add]
      exact original_cont c hu'
    have h₁ : Continuous (fun s : ℝ => (t:ℂ)+s) := by fun_prop
    have he : ((t:ℂ)+u) ≠ 0 := by rw [← Complex.ofReal_add];exact_mod_cast hu'.ne'
    exact (phase_cont.continuousAt.mul
      ((hcc.comp (f:=fun s : ℝ => (t:ℂ)+s) (x:=u) h₁.continuousAt).div (continuousAt_const.mul
        (h₁.continuousAt.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 he)))).continuousWithinAt
  refine (envelope_mem (by norm_num : (0:ℝ) ≤ 2) (depth_pos ht') 0).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact kernel_bound ht' (le_of_lt hu) (original_bound c (right_add ht' (le_of_lt hu)))

def primitive (H : Profile) (t u : ℝ) := -turn (-t) * radialPair H t (t+u)

theorem primitive_deriv (c : ClassicalFacts H) (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (primitive H t) (kernel (original H) t u) u := by
  have hp := pairing c.relations (add_pos_of_pos_of_nonneg ht hu) t
  have hh := (hp.scomp u ((hasDerivAt_id' u).const_add t)).const_mul (-turn (-t))
  have he : turn u * turn (-(t+u)) = turn (-t) := by rw [← turn_add];congr 1;ring
  convert hh using 1 <;> try rfl
  simp only [kernel,original,phase,amplitude,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_add,carrier,add_sub_cancel_left,one_smul]
  rw [← he]
  ring

theorem primitive_edge (H : Profile) (t : ℝ) (j : ℕ) :
    primitive H t (j * (2*π)) = -normalizedRadial H (t+j*(2*π)) := by
  have hz : Real.sin ((j:ℝ)*(2*π)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 j
  have et : turn (-(t+(j:ℝ)*(2*π))) = turn (-t) := by
    have ep : turn (-((j:ℝ)*(2*π))) = 1 := by
      simpa only [Int.cast_neg,Int.cast_natCast,neg_mul] using
        Helmholtz.Optimality.AngularParity.turn_period (-(j:ℤ))
    rw [show -(t+(j:ℝ)*(2*π)) = -t + -((j:ℝ)*(2*π)) by ring,turn_add,ep,mul_one]
  rw [carrier,et]
  simp [primitive,radialPair,hz,Real.cos_nat_mul_two_pi]

theorem action_original (c : ClassicalFacts H) (ht : 0 < t) :
    original H t = hankelLead + action (original H) t := by
  let s := fun j : ℕ => (j:ℝ)*(2*π)
  have hs : Tendsto s atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by positivity : (0:ℝ) < 2*π)
  have hi := kernel_original_mem c ht
  have he (j : ℕ) : (∫ u in 0..s j, kernel (original H) t u) =
      -normalizedRadial H (t+s j) - (-normalizedRadial H t) := by
    have hl : 0 ≤ s j := by unfold s;positivity
    have hd : ∀ u ∈ uIcc (0:ℝ) (s j), HasDerivAt (primitive H t)
        (kernel (original H) t u) u := by
      rw [uIcc_of_le hl]
      exact fun _ h => primitive_deriv c ht h.1
    have hI : IntervalIntegrable (kernel (original H) t) volume 0 (s j) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
        (hi.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI,primitive_edge H t j]
    simp [primitive,radialPair,carrier,s]
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hi hs
  have hx : Tendsto (fun j => t+s j) atTop atTop := tendsto_atTop_mono
    (fun j => le_add_of_nonneg_left ht.le) hs
  have hH : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead) := c.hankel
  have eq := tendsto_nhds_unique (hlim.congr' (Eventually.of_forall he))
    (((hH.comp hx).neg).sub_const (-normalizedRadial H t))
  rw [action,eq,original,Complex.ofReal_re]
  ring

theorem prefix_mem (n : ℕ) (hz : 0 < z.re) : Integrable (kernel (prefixSum n) z) lineM := by
  rw [kernel_sum]
  exact integrable_finsetSum _ (fun i _ => kernel_term i hz)

theorem prefix_error (c : ClassicalFacts H) (n : ℕ) (ht : 0 < t) :
    ‖original H t - prefixSum n t‖ ≤ major 2 n (depth t) := by
  induction n generalizing t with
  | zero =>
    simpa only [prefixSum,Finset.range_zero,Finset.sum_empty,sub_zero] using
      original_bound c (show 0 < (t:ℂ).re from ht)
  | succ n ih =>
    have ht' : 0 < (t:ℂ).re := ht
    have he : action (original H) t - action (prefixSum n) t =
        action (original H - prefixSum n) t := by
      rw [action,action,action,← integral_sub (kernel_original_mem c ht) (prefix_mem n ht')]
      apply integral_congr_ae
      filter_upwards with u
      simp only [kernel,amplitude,Pi.sub_apply,sub_div,mul_sub]
    rw [action_original c ht,prefix_succ n ht',add_sub_add_left_eq_sub,he]
    apply action_bound (by norm_num : (0:ℝ) ≤ 2) ht'
    intro u hu
    rw [Pi.sub_apply,← Complex.ofReal_add]
    exact ih (add_pos_of_pos_of_nonneg ht hu)

theorem series_real (c : ClassicalFacts H) (ht : 0 < t) :
    series t = normalizedRadial H t := by
  have ht' : 0 < (t:ℂ).re := ht
  have hh := (major_sum 2 (depth (t:ℂ))).tendsto_atTop_zero
  have he := squeeze_zero (fun _ => norm_nonneg _) (fun n => prefix_error c n ht) hh
  have hl : Tendsto (fun _ : ℕ => original H t) atTop (𝓝 (original H t)) := tendsto_const_nhds
  have hz := tendsto_nhds_unique (hl.sub (prefix_limit ht')).norm he
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

def root (z : ℂ) := Complex.exp (Complex.log z/2)
def column (z : ℂ) := Complex.I/4 * Complex.exp (z*Complex.I) * series z / root z

theorem root_sq (hz : 0 < z.re) : root z^2 = z := by
  rw [root,pow_two,← Complex.exp_add,add_halves,Complex.exp_log]
  intro h
  simp [h] at hz

theorem root_real (ht : 0 < t) : root t = (Real.sqrt t:ℂ) := by
  have h : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have he : Real.log t / 2 = Real.log (Real.sqrt t) := by rw [Real.log_sqrt ht.le]
  rw [root,← Complex.ofReal_log ht.le,show (Real.log t:ℂ) / 2 =
    ((Real.log t/2:ℝ):ℂ) by push_cast;rfl,he,← Complex.ofReal_exp,Real.exp_log h]

theorem column_outgoing : Helmholtz.Instability.P1Flow.Hankel.Outgoing column := by
  constructor
  · intro z hz
    have hg : AnalyticAt ℂ root z :=
      ((analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).div
        analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).cexp'
    have hu : AnalyticAt ℂ (fun w => Complex.exp (w*Complex.I)) z :=
      (analyticAt_id.mul analyticAt_const).cexp'
    exact ((analyticAt_const.mul hu).mul (series_regular z hz)).div hg
      (Complex.exp_ne_zero _)
  refine ⟨1,∑' n, major ‖hankelLead‖ n 1,?_⟩
  intro z hz h
  have hs : 1 ≤ ‖root z‖ := by
    have he := congrArg norm (root_sq hz)
    rw [norm_pow] at he
    nlinarith [norm_nonneg (root z)]
  have he : Helmholtz.Instability.P1Flow.Hankel.reduced column z = Complex.I/4 * series z / root z := by
    rw [Helmholtz.Instability.P1Flow.Hankel.reduced,column,Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  rw [he,norm_div,norm_mul,norm_div,Complex.norm_I,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact (div_le_self (by positivity) hs).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (series_tail hz h))

theorem column_same (c : ClassicalFacts H) :
    Helmholtz.Instability.P1HS.Cone.Source.SameHankel column H := by
  intro t ht
  have hn : (Real.sqrt t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [column,series_real c ht,root_real ht,normalizedRadial,turn,Complex.ofReal_neg,
    neg_mul,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

#print axioms series_real
#print axioms column_outgoing
#print axioms column_same
end Helmholtz.HourD.HankelDecay.Horizontal
end

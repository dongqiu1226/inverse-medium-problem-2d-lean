import HourDisk
import HourSourceLimit
import PlaneJump
import HourDCuts

-- review/BridgeB/lens/local/LensPairing.lean

noncomputable section
open Set Filter
open scoped Topology Real
open Helmholtz.Radial Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (normalizedRadial hankelLead)
open Helmholtz.Direct.Comparison (OutgoingHankel)
namespace Helmholtz.HourD.HankelDecay
set_option maxHeartbeats 2200000

variable {H : Profile} {x : ℝ}

def wave (H : Profile) (x : ℝ) : ℂ := (Real.sqrt x:ℂ) * H 0 x
def slope (H : Profile) (x : ℝ) : ℂ :=
  wave H x / (2*(x:ℂ)) - (Real.sqrt x:ℂ)*H 1 x

theorem dsqrt (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.sqrt y:ℂ)) ((Real.sqrt x:ℂ)/(2*(x:ℂ))) x := by
  have he : 1/(2*Real.sqrt x) = Real.sqrt x/(2*x) := by
    have hs := Real.sqrt_pos.mpr hx
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  have hd := Real.hasDerivAt_sqrt hx.ne'
  rw [he] at hd
  simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat] using hd.ofReal_comp

theorem dwave (hr : Relations H) (hx : 0 < x) :
    HasDerivAt (wave H) (slope H x) x := by
  convert (dsqrt hx).mul (hr.1 x hx) using 1 <;> try rfl
  unfold slope wave
  ring

theorem dslope (hr : Relations H) (hx : 0 < x) :
    HasDerivAt (slope H) (-wave H x - wave H x / (4*(x:ℂ)^2)) x := by
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : HasDerivAt (H 1) (H 0 x - (1/(x:ℂ))*H 1 x) x := by
    simpa [nextD,Complex.real_smul] using hr.2 0 x hx
  have hd := (hasDerivAt_id' x).ofReal_comp.const_mul (2:ℂ)
  convert ((dwave hr hx).div hd (mul_ne_zero (by norm_num) hn)).sub ((dsqrt hx).mul h1) using 1 <;> try rfl
  unfold slope wave
  push_cast
  field_simp
  ring

def radialPair (H : Profile) (t x : ℝ) :=
  (Real.cos (x-t):ℂ)*wave H x - (Real.sin (x-t):ℂ)*slope H x

theorem pairing (hr : Relations H) (hx : 0 < x) (t : ℝ) :
    HasDerivAt (radialPair H t) ((Real.sin (x-t):ℂ)*wave H x / (4*(x:ℂ)^2)) x := by
  have h := (hasDerivAt_id' x).sub_const t
  convert (h.cos.ofReal_comp.mul (dwave hr hx)).sub (h.sin.ofReal_comp.mul (dslope hr hx)) using 1 <;> try rfl
  push_cast
  ring

#print axioms pairing
end Helmholtz.HourD.HankelDecay
end

-- review/BridgeB/lens/local/LensFence.lean

noncomputable section
open Set Filter
open scoped Topology Real
open Helmholtz.Radial Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (normalizedRadial hankelLead)
open Helmholtz.Direct.Comparison (OutgoingHankel)
namespace Helmholtz.HourD.HankelDecay
set_option maxHeartbeats 2200000

variable {H : Profile} {x : ℝ}

theorem radial_bound (hr : Relations H) {s t C : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (hb : ∀ x ≥ t, ‖wave H x‖ ≤ C) :
    ‖radialPair H t s - wave H t‖ ≤ C/(4*t) := by
  let f (x : ℝ) := radialPair H t x - wave H t
  let B (x : ℝ) := C/(4*t) - C/(4*x)
  have hC := (norm_nonneg _).trans (hb t le_rfl)
  have hf (x : ℝ) (hx : t ≤ x) :
      HasDerivAt f ((Real.sin (x-t):ℂ)*wave H x / (4*(x:ℂ)^2)) x :=
    (pairing hr (ht.trans_le hx) t).sub_const _
  have hB (x : ℝ) (hx : t ≤ x) : HasDerivAt B (C/(4*x^2)) x := by
    have hn := ht.trans_le hx
    have hd := (hasDerivAt_id' x).const_mul (4:ℝ)
    convert ((hasDerivAt_const x C).div hd (by positivity : 4*x ≠ 0)).const_sub (C/(4*t)) using 1 <;> try rfl
    field_simp
    ring
  have h : ‖f s‖ ≤ B s := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a:=t) (b:=s)
      (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hf x hx.1).hasDerivWithinAt)
      (by simp [f,B,radialPair])
      (fun x hx => (hB x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hB x hx.1).hasDerivWithinAt) _ (right_mem_Icc.mpr hs)
    intro x hx
    have hx' := ht.trans_le hx.1
    rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx']
    norm_num
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
      (Real.abs_sin_le_one _)).trans (hb x hx.1)) (by positivity)
  have hpos := ht.trans_le hs
  exact h.trans (sub_le_self _ (by positivity))

#print axioms radial_bound
end Helmholtz.HourD.HankelDecay
end

-- review/BridgeB/lens/local/LensTail.lean

noncomputable section
open Set Filter
open scoped Topology Real
open Helmholtz.Radial Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (normalizedRadial hankelLead)
open Helmholtz.Direct.Comparison (OutgoingHankel)
namespace Helmholtz.HourD.HankelDecay
set_option maxHeartbeats 2200000

variable {H : Profile} {x : ℝ}

theorem carrier (H : Profile) (x : ℝ) :
    normalizedRadial H x = turn (-x) * wave H x := by
  unfold normalizedRadial wave
  ring

theorem radial_tail (hr : Relations H) (hout : OutgoingHankel H)
    {t C : ℝ} (ht : 0 < t) (hb : ∀ x ≥ t, ‖wave H x‖ ≤ C) :
    ‖normalizedRadial H t - hankelLead‖ ≤ C/(4*t) := by
  let s : ℕ → ℝ := fun j => t + (j:ℝ) * (2*π)
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_left ht.le)
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by positivity : (0:ℝ) < 2*π))
  have hout' : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead) := hout
  rw [norm_sub_rev]
  apply le_of_tendsto (((hout'.comp hs).sub_const (normalizedRadial H t)).norm)
  filter_upwards with j
  have hj : t ≤ s j := le_add_of_nonneg_right (by positivity)
  have eq : radialPair H t (s j) = wave H (s j) := by
    have hz : Real.sin ((j:ℝ)*(2*π)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 j
    simp [radialPair,s,hz,Real.cos_nat_mul_two_pi]
  have et : turn (-(s j)) = turn (-t) := by
    have ep : turn (-((j:ℝ)*(2*π))) = 1 := by
      simpa only [Int.cast_neg,Int.cast_natCast,neg_mul] using turn_period (-(j:ℤ))
    rw [show -(s j) = -t + -((j:ℝ)*(2*π)) by unfold s; ring,turn_add,ep,mul_one]
  have h := radial_bound hr ht hj hb
  rw [eq] at h
  change ‖normalizedRadial H (s j) - normalizedRadial H t‖ ≤ _
  rwa [carrier,carrier,et,← mul_sub,norm_mul,turn_unit,one_mul]

theorem tail_of_classical (c : ClassicalFacts H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ‖normalizedRadial H t - hankelLead‖ ≤ C/t := by
  have hh : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead) := c.hankel
  let C := ‖hankelLead‖ + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (hh.norm.eventually (gt_mem_nhds (show ‖hankelLead‖ < C by unfold C; linarith)))
  refine ⟨C/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop (0:ℝ)] with t h ht
  rw [div_div] 
  exact radial_tail c.relations c.hankel ht (fun x hx => by
    have he : ‖normalizedRadial H x‖ < C := hR x (h.trans hx)
    rw [carrier,norm_mul,turn_unit,one_mul] at he
    exact he.le)

#print axioms tail_of_classical
end Helmholtz.HourD.HankelDecay
end

-- review/BridgeB/lens/local/LensGreen.lean
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
open Helmholtz.Radial Helmholtz.HourD
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Concentration
set_option maxHeartbeats 2200000

theorem unit_remainder {H : Profile} (c : ClassicalFacts H) {k : ℝ} (hk : 0 < k) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop, ∀ β : ℝ, ∀ x ∈ ballOne,
      ‖scaledGreen H k R β x - farGreen k β x‖ ≤ D/R := by
  obtain ⟨C,hC,hc⟩ := HankelDecay.tail_of_classical c
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc
  let p := 4*k
  have hp : 0 < p := by unfold p; positivity
  let D := (p*Real.sqrt p/4) * (2*(2*C/p) + ‖hankelLead‖*(1+p))
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (8*T/p)] with R hR ht
  intro β x hx
  have hr : 0 < R := by linarith
  have hu : quarter x ∈ domain := by
    rw [mem_domain,quarter_norm]
    linarith [inside.mp hx]
  let r := R/4
  have hr' : 1 ≤ r := by unfold r; linarith
  have hr0 := zero_lt_one.trans_le hr'
  let y := gap r β (quarter x)
  have hy : r/2 ≤ y := (gap_bounded hr' β hu).2
  have hpy : p*(r/2) ≤ p*y := mul_le_mul_of_nonneg_left hy hp.le
  have hT' : T ≤ p*y := le_trans (by unfold r; linarith [(div_le_iff₀ hp).mp ht]) hpy
  have bound : ‖normalizedRadial H (p*y) - hankelLead‖ ≤ (2*C/p)/r := by
    refine (hT _ hT').trans ((div_le_div_of_nonneg_left hC.le (by positivity) hpy).trans_eq ?_)
    ring
  have hv := green_error hp hr' β hu (by positivity) bound
  have hv' : ‖scaledGreen H (4*k) (R/4) β (quarter x) - farGreen (4*k) β (quarter x)‖ ≤
      D / (R/4) := hv.trans_eq (by unfold D r; ring)
  rw [quarter_green H k R β x hr.le,quarter_far,← mul_sub,norm_mul,
    show ‖(8:ℂ)‖ = 8 by norm_num] at hv'
  rw [show D / (R/4) = 8 * (D/2/R) by ring] at hv'
  exact le_of_mul_le_mul_left hv' (by norm_num)

#print axioms unit_remainder
end Helmholtz.Optimality.AngularParity.Disk.Wide
end

-- review/BridgeB/lens/local/LensExterior.lean
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_remainder)
open Helmholtz.Direct.Acoustic (inc laplace)
open Helmholtz.WaveWindow.Control (homogeneous_difference)
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 3200000

theorem edge_zero (hc : Continuous g) (he : ∀ x, 1 < ‖x‖ → g x = 0) : InUnit g := by
  intro x hx
  rcases hx.eq_or_lt with h|h
  · have h₁ : Tendsto (fun t : ℝ => g (t • x)) (𝓝[>] 1) (𝓝 (g x)) := by
      have hc' : Continuous (fun t : ℝ => g (t • x)) :=
        hc.comp (continuous_id.smul continuous_const)
      simpa only [one_smul] using ((hc'.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))
    have hh : (fun t : ℝ => g (t • x)) =ᶠ[𝓝[>] 1] (fun _ => (0:ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply he
      have hp : 1 < t := ht
      rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t),← h,mul_one]
      exact hp
    exact tendsto_nhds_unique (h₁.congr' hh) tendsto_const_nhds
  exact he _ h

theorem source_expansion (c : ClassicalFacts H) (hk : 0 < k)
    (hc : Continuous g) (hg : InUnit g) :
    Acoustic.expansion k (freeField H k (fun x => (k:ℂ)^2 * g x))
      (fun θ => ∫ y, farGreen k θ y * g y ∂unitDisk) := by
  have inside' : InUnit (fun x => (k:ℂ)^2 * g x) := by
    intro x hx
    simp only [hg _ hx,mul_zero]
  have hi := (spatial_integrable hc).norm
  let M := ∫ x, ‖g x‖ ∂unitDisk
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨D,hD,hU⟩ := unit_remainder c hk
  refine ⟨D*M,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hU] with r hr hR
  intro θ
  have hc' : Continuous (fun x => conj (Acoustic.incident k θ x)) := by
    rw [incident_eq]
    exact (incident_smooth k θ).continuous.star
  have hf : Continuous (farGreen k θ) := by
    rw [show farGreen k θ = _ from funext (far_identity hk θ)]
    exact continuous_const.mul hc'
  have ha : Integrable (fun y => farGreen k θ y * g y) unitDisk :=
    spatial_integrable (hf.mul hc)
  obtain ⟨L,hL⟩ := cap_unit hc
  have hj : Integrable (fun y => outgoingScale k r *
      (freeKernel H k (r • ray θ) y * (k:ℂ)^2) * g y) unitDisk :=
    (((kernel_unit c.nicholson c.relations hk _).mul_const ((k:ℂ)^2)).const_mul
      (outgoingScale k r)).mul_bdd hc.aestronglyMeasurable hL
  have he : Acoustic.demodulated k (freeField H k (fun x => (k:ℂ)^2 * g x)) θ r =
      ∫ y, outgoingScale k r * (freeKernel H k (r • ray θ) y * (k:ℂ)^2) * g y ∂unitDisk := by
    rw [normalized_eq,free_on_unit H k inside',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold outgoingScale
    ring
  rw [he,← integral_sub hj ha,show D*M*r⁻¹ = (D/r)*M by ring]
  unfold M
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hj.sub ha).norm (hi.const_mul _) ?_)
  unfold unitDisk
  filter_upwards [ae_restrict_mem ball_meas] with y hy
  simp only [kernel_conversion hk hr H θ hy,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hR θ y hy) (norm_nonneg _)

theorem exterior_proved (c : ClassicalFacts H) : ExteriorExpansion := by
  intro k hk v hv ho hi
  let f := -residual 1 k v
  have hc : Continuous f := (residual_continuous continuous_const hv).neg
  have hg : InUnit f := by
    apply edge_zero hc
    intro x hx
    simp only [f,Pi.neg_apply,Helmholtz.Direct.Comparison.residual,laplace_eq hv,
      Pi.one_apply,Complex.ofReal_one,mul_one,hi x hx,neg_zero]
  have hsup : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Pt) 1)
    intro x hx
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact hg x hx.le
  obtain ⟨h₁,h₂,h₃⟩ := c.green k hk _ (hc.memLp_of_hasCompactSupport hsup) hsup
  have he : v = freeField H k f := by
    have eq : ∀ x, residual 1 k v x = -f x := by intro x; simp [f]
    apply sub_eq_zero.mp
    exact c.unique 1 contDiff_const (fun _ => zero_lt_one) (fun _ _ => rfl) _ hk _
      (hv.continuous.sub h₁)
      (homogeneous_difference (classical_forced hv eq) h₂ (ae_of_all _ fun _ => rfl))
      ((sommerfeld_radiates hv ((outgoing_eq hv k).mp ho)).sub h₃)
  let g := fun x => f x / (k:ℂ)^2
  have hg' : InUnit g := fun x hx => by simp [g,hg x hx]
  have eq : f = fun x => (k:ℂ)^2 * g x := by
    funext x
    have hn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    unfold g
    field_simp
  rw [he,eq]
  exact ⟨_,source_expansion c hk (hc.div_const _) hg'⟩

#print axioms exterior_proved
end Helmholtz.Instability.P1HS.Cone.Source
end

-- review/B8/critical/FluxCurrent.lean
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

theorem normal_eq (θ : ℝ) : normalAt θ = ray θ := by
  unfold normalAt
  ext i
  fin_cases i <;> simp [Concentration.basisVec,Disk.axis]

theorem square (hr : 0 < r) (v : Pt → ℂ) (k θ : ℝ) :
    ‖Acoustic.demodulated k v θ r‖^2 = r*‖atCircle v r θ‖^2 := by
  rw [normalized_eq,atCircle,normal_eq,norm_mul,norm_mul,turn_unit,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hr.le]

theorem current_le (k : ℝ) (u p : ℂ) :
    |current u p - k*‖u‖^2| ≤ ‖u‖ * ‖outgoingError k u p‖ := by
  nth_rw 2 [← norm_star u]
  rw [← norm_mul]
  change _ ≤ ‖conj u * outgoingError k u p‖
  convert Complex.abs_im_le_norm (conj u * outgoingError k u p) using 2
  simp only [current,outgoingError,Complex.sq_norm,Complex.normSq_apply,Complex.mul_im,
    Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.sub_re,Complex.sub_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem estimate {r A : ℝ} (hr : 0 < r) (k : ℝ) (u p : ℂ)
    (hu : r*‖u‖^2 ≤ A) (hp : r^3*‖outgoingError k u p‖^2 ≤ A) :
    |r*current u p - k*(r*‖u‖^2)| ≤ A/r := by
  rw [show r*current u p - k*(r*‖u‖^2) = r*(current u p-k*‖u‖^2) by ring,
    abs_mul,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (current_le k u p) hr.le).trans
  apply (le_div_iff₀ hr).mpr
  have he := sq_nonneg (‖u‖ - r*‖outgoingError k u p‖)
  nlinarith only [mul_nonneg hr.le he,hu,hp]

theorem at_angle {A : ℝ}
    (hb : ∀ᶠ r : ℝ in atTop, ∀ θ, r*‖atCircle v r θ‖^2 ≤ A ∧
      r^3*‖outgoingError k (atCircle v r θ) (dr v r θ)‖^2 ≤ A)
    {p : ℝ → ℂ} (hp : Acoustic.expansion k v p) (θ : ℝ) :
    Tendsto (fun r => sphereFlux v r θ) atTop (𝓝 (k*‖p θ‖^2)) := by
  obtain ⟨C,hC,h⟩ := hp
  have ht : Tendsto (fun r => Acoustic.demodulated k v θ r) atTop (𝓝 (p θ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.mono fun r hr => hr θ)
      (by simpa using (tendsto_inv_atTop_zero.const_mul C))
  have hc := (ht.norm.pow 2).const_mul k
  have hz : Tendsto (fun r => sphereFlux v r θ - k*‖Acoustic.demodulated k v θ r‖^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id (a := A))
    filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with r hr hr'
    rw [Real.norm_eq_abs,square hr']
    exact estimate hr' k _ _ (hr θ).1 (hr θ).2
  simpa using hz.add hc

end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

-- review/B8/critical/FluxSources.lean
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
local notation "circleM" => volume.restrict (Ioc (0:ℝ) (2*π))
local notation "diskM" => volume.restrict (ball 3)
variable {f : Pt → ℂ} 

theorem flux_limit (c : ClassicalGreen) (hv : FreeExterior v k 3)
    (ho : radiates (1/k) v) {p : ℝ → ℂ} (hp : Acoustic.expansion k v p) :
    flux v 3 = ∫ θ, k*‖p θ‖^2 ∂circleM := by
  obtain ⟨A,hA,hb⟩ := c.expansion _ _ _ hv ho
  have ha := c.annulus _ _ _ hv
  have hk := hv.1
  have ht : Tendsto (fun r => ∫ θ, sphereFlux v r θ ∂circleM)
      atTop (𝓝 (∫ θ, k*‖p θ‖^2 ∂circleM)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => k*A + A) ?_ ?_
      (integrable_const _) (ae_of_all _ (at_angle hb hp))
    · filter_upwards [eventually_ge_atTop (3:ℝ)] with r hr
      exact (ha.regular r hr).2.1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (1:ℝ),hb] with r hr hr'
      filter_upwards with θ
      have hpos : 0 < r := by linarith
      obtain ⟨hu,hp'⟩ := hr' θ
      have he := (abs_le.mp (estimate hpos k _ _ hu hp'))
      have hd : A/r ≤ A := (div_le_iff₀ hpos).mpr (by nlinarith)
      have hn : 0 ≤ k*(r*‖atCircle v r θ‖^2) := by positivity
      rw [Real.norm_eq_abs,sphereFlux]
      exact abs_le.mpr ⟨by nlinarith [he.1], by nlinarith [he.2]⟩
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop (3:ℝ)] with r hr
  rw [← ha.conserved r hr,flux,intervalIntegral.integral_of_le (by positivity)]

def scaled (k : ℝ) (g : Pt → ℂ) (x : Pt) := (k:ℂ)^2 * g x
def near (H : Radial.Profile) (k : ℝ) (g : Pt → ℂ) := freeField H k (scaled k g)
def far (k : ℝ) (g : Pt → ℂ) (θ : ℝ) := ∫ y, farGreen k θ y * g y ∂unitDisk

theorem support_scaled (k : ℝ) (hg : InUnit g) : InUnit (scaled k g) := by
  intro x hx
  simp only [scaled,hg _ hx,mul_zero]

theorem outgoing_disk (c : ClassicalFacts H) (hk : 0 < k)
    (hc : Continuous g) (hg : InUnit g) :
    OutgoingDisk 1 (near H k g) (scaled k g) k 2 := by
  have hs : tsupport (scaled k g) ⊆ Metric.closedBall (0:Pt) 2 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (support_scaled k hg _ (by linarith))
  have hh : HasCompactSupport (scaled k g) :=
    (isCompact_closedBall (0:Pt) 2).of_isClosed_subset (isClosed_tsupport _) hs
  have hL : MemLp (scaled k g) 2 volume :=
    (continuous_const.mul hc).memLp_of_hasCompactSupport hh
  obtain ⟨hu,hw,ho⟩ := c.green k hk _ hL hh
  exact ⟨hk,by norm_num,contDiff_const,fun x => zero_lt_one,fun _ _ => rfl,hu,hL,hs,hw,ho⟩

theorem balance (c : ClassicalFacts H) (hk : 0 < k)
    (hc : Continuous g) (hg : InUnit g) :
    (∫ x, momentum (near H k g x) (scaled k g x) ∂diskM) =
      ∫ θ, k*‖far k g θ‖^2 ∂circleM := by
  have hd := outgoing_disk c hk hc hg
  have hr : (2:ℝ) < 3 := by norm_num
  have hx := c.integration.regular _ _ _ _ _ _ hd hr
  exact (c.integration.flux _ _ _ _ _ _ hd hr).2.trans
    (flux_limit c.integration hx hd.outgoing (source_expansion c hk hc hg))

#print axioms balance
end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
local notation "circleM" => volume.restrict (Ioc (0:ℝ) (2*π))
local notation "diskM" => volume.restrict (ball 3)
variable {f : Pt → ℂ} 

theorem near_mem (c : ClassicalFacts H) (hk : 0 < k)
    (hc : Continuous g) (x : Pt) :
    Integrable (fun y => freeKernel H k x y * scaled k g y) unitDisk := by
  have h' : Continuous (scaled k g) := continuous_const.mul hc
  obtain ⟨L,hL⟩ := cap_unit h'
  exact (kernel_unit c.nicholson c.relations hk _).mul_bdd h'.aestronglyMeasurable hL

theorem near_add (c : ClassicalFacts H) (hk : 0 < k)
    (hf : Continuous f) (hfu : InUnit f)
    (hg : Continuous g) (hgu : InUnit g) (x : Pt) :
    near H k (f + g) x = near H k f x + near H k g x := by
  have hu : InUnit (f + g) := fun y hy => by simp [hfu y hy,hgu y hy]
  rw [near,near,near,free_on_unit H k (support_scaled _ hu),
    free_on_unit H k (support_scaled _ hfu),free_on_unit H k (support_scaled _ hgu),
    ← integral_add (near_mem c hk hf x) (near_mem c hk hg x)]
  simp only [scaled,Pi.add_apply,mul_add]

theorem far_cont' (k θ : ℝ) : Continuous (farGreen k θ) := by
  unfold farGreen Disk.projection turn
  fun_prop

theorem far_norm' (k θ : ℝ) (x : Pt) : ‖farGreen k θ x‖ = ‖farConstant k‖ := by
  rw [farGreen,norm_mul,turn_unit,mul_one]

theorem far_cont (k : ℝ) (hc : Continuous g) : Continuous (far k g) := by
  apply continuous_of_dominated (bound := fun x => ‖farConstant k‖ * ‖g x‖)
  · exact fun θ => ((far_cont' k θ).mul hc).aestronglyMeasurable
  · exact fun θ => Eventually.of_forall fun x => by rw [norm_mul,far_norm']
  · exact (spatial_integrable hc).norm.const_mul _
  · filter_upwards with x
    unfold farGreen Disk.projection turn
    fun_prop

theorem far_add (k : ℝ) (hf : Continuous f) (hg : Continuous g) (θ : ℝ) :
    far k (f + g) θ = far k f θ + far k g θ := by
  simp only [far, Pi.add_apply, mul_add]
  exact integral_add (spatial_integrable ((far_cont' k θ).mul hf))
    (spatial_integrable ((far_cont' k θ).mul hg))

def pair (H : Radial.Profile) (k : ℝ) (f g : Pt → ℂ) (x : Pt) :=
  momentum (near H k f x) (scaled k g x)

theorem mem_pair (c : ClassicalFacts H) (hk : 0 < k)
    (hf : Continuous f) (hfu : InUnit f) (hg : Continuous g) :
    Integrable (pair H k f g) diskM := by
  have hx := (outgoing_disk c hk hf hfu).continuousU
  have hy : Continuous (scaled k g) := continuous_const.mul hg
  have hp : Continuous (pair H k f g) := by
    unfold pair momentum
    fun_prop
  exact (hp.continuousOn.integrableOn_compact (isCompact_closedBall 0 3)).mono_set
    Metric.ball_subset_closedBall

theorem energy_mem (k : ℝ) (hf : Continuous f) :
    Integrable (fun θ => k*‖far k f θ‖^2) circleM := by
  exact (continuous_const.mul ((far_cont k hf).norm.pow 2)).continuousOn.integrableOn_Icc
    |>.mono_set Ioc_subset_Icc_self

theorem polarized (c : ClassicalFacts H) (hk : 0 < k)
    (hf : Continuous f) (hfu : InUnit f) (hg : Continuous g) (hgu : InUnit g) :
    (∫ x, pair H k f g x ∂diskM) + (∫ x, pair H k g f x ∂diskM) =
      ∫ θ, 2*k*(conj (far k f θ) * far k g θ).re ∂circleM := by
  have hu : InUnit (f + g) := fun y hy => by simp [hfu y hy,hgu y hy]
  have he (x : Pt) : pair H k f g x + pair H k g f x =
      pair H k (f + g) (f + g) x - pair H k f f x - pair H k g g x := by
    simp only [pair,near_add c hk hf hfu hg hgu,momentum,scaled,Pi.add_apply,
      mul_add,Complex.add_re,Complex.add_im]
    ring
  have hs (θ : ℝ) : 2*k*(conj (far k f θ)*far k g θ).re =
      k*‖far k (f + g) θ‖^2 - k*‖far k f θ‖^2 - k*‖far k g θ‖^2 := by
    simp only [far_add k hf hg,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.conj_im,Complex.conj_re]
    ring
  rw [← integral_add (mem_pair c hk hf hfu hg) (mem_pair c hk hg hgu hf)]
  simp_rw [he,hs]
  rw [integral_sub ((mem_pair c hk (hf.add hg) hu (hf.add hg)).sub'
      (mem_pair c hk hf hfu hf)) (mem_pair c hk hg hgu hg),
    integral_sub (mem_pair c hk (hf.add hg) hu (hf.add hg)) (mem_pair c hk hf hfu hf),
    integral_sub ((energy_mem k (hf.add hg)).sub' (energy_mem k hf)) (energy_mem k hg),
    integral_sub (energy_mem k (hf.add hg)) (energy_mem k hf)]
  unfold pair
  rw [balance c hk (hf.add hg) hu,balance c hk hf hfu,balance c hk hg hgu]

#print axioms polarized
end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
local notation "circleM" => volume.restrict (Ioc (0:ℝ) (2*π))
local notation "diskM" => volume.restrict (ball 3)
variable {f : Pt → ℂ} 

def liftRadius (n : ℕ) : ℝ := ((n:ℝ)+2)⁻¹

theorem small : Tendsto liftRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (show (fun n : ℕ => (n:ℝ)) ≤ (fun n : ℕ => (n:ℝ)+2) from fun n => by dsimp; linarith)
    tendsto_natCast_atTop_atTop)

def cap (a : Pt) (n : ℕ) : ContDiffBump a :=
  ⟨liftRadius n/2,liftRadius n,by unfold liftRadius; positivity,
    half_lt_self (by unfold liftRadius; positivity)⟩

def mass (a : Pt) (n : ℕ) := (cap a n).normed volume
def source (a : Pt) (n : ℕ) (x : Pt) := (mass a n x : ℂ)

theorem mem_mass {a x : Pt} {n : ℕ} (hx : mass a n x ≠ 0) :
    dist x a < liftRadius n := by
  change x ∈ Function.support ((cap a n).normed volume) at hx
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball] at hx
  exact hx

theorem mass_inside {a x : Pt} {n : ℕ} (ha : ‖a‖ ≤ 1/2) (hx : mass a n x ≠ 0) :
    ‖x‖ < 1 := by
  have hs : liftRadius n ≤ 1/2 := by
    rw [liftRadius,← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by simp)
  have hh := (mem_mass hx).trans_le hs
  rw [dist_eq_norm] at hh
  linarith [norm_le_norm_sub_add x a]

theorem source_cont (a : Pt) (n : ℕ) : Continuous (source a n) :=
  Complex.continuous_ofReal.comp (cap a n).continuous_normed

theorem source_unit {a : Pt} (ha : ‖a‖ ≤ 1/2) (n : ℕ) : InUnit (source a n) := by
  intro x hx
  have h : mass a n x = 0 := Classical.byContradiction fun h => hx.not_gt (mass_inside ha h)
  simp only [source,h,Complex.ofReal_zero]

theorem int_mass {a : Pt} (ha : ‖a‖ ≤ 1/2) (n : ℕ) {S : Set Pt}
    (hs : ∀ x : Pt, ‖x‖ < 1 → x ∈ S) :
    (∫ x in S, mass a n x) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (cap a n).integral_normed
  · intro x hx
    by_contra h
    exact hx (hs _ (mass_inside ha h))

theorem int_mass_unit {a : Pt} (ha : ‖a‖ ≤ 1/2) (n : ℕ) :
    (∫ x, mass a n x ∂unitDisk) = 1 :=
  int_mass ha n (S:=ballOne) (by simp [ballOne,Metric.mem_ball])

theorem int_mass_disk {a : Pt} (ha : ‖a‖ ≤ 1/2) (n : ℕ) :
    (∫ x, mass a n x ∂diskM) = 1 :=
  int_mass ha n (S:=ball 3) (by intro x hx; rw [mem_ball]; linarith)

theorem mass_nonneg (a : Pt) (n : ℕ) (x : Pt) : 0 ≤ mass a n x :=
  (cap a n).nonneg_normed x

theorem mass_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Pt} {n : ℕ} {S : Set Pt} {F : Pt → E}
    (hu : (∫ x in S, mass a n x) = 1) {ε : ℝ}
    (hb : ∀ x, ‖F x‖ ≤ ε * mass a n x) :
    ‖∫ x in S, F x‖ ≤ ε := by
  have hi : Integrable (mass a n) volume := (cap a n).integrable_normed
  refine (norm_integral_le_of_norm_le (hi.integrableOn.const_mul ε)
    (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul,hu,mul_one]

theorem mean_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Pt} {n : ℕ} {S : Set Pt} {F : Pt → E} {w : E} {ε : ℝ}
    (hu : (∫ x in S, mass a n x) = 1)
    (hi : IntegrableOn (fun x => mass a n x • F x) S)
    (hb : ∀ x, dist x a < liftRadius n → ‖F x-w‖ ≤ ε) :
    ‖(∫ x in S, mass a n x • F x) - w‖ ≤ ε := by
  have h : Integrable (mass a n) volume := (cap a n).integrable_normed
  have he : (∫ x in S, mass a n x • w) = w := by
    rw [integral_smul_const,hu,one_smul]
  nth_rw 1 [show w = ∫ x in S, mass a n x • w from he.symm]
  rw [← integral_sub hi (h.integrableOn.smul_const w)]
  apply mass_le hu
  intro x
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (mass_nonneg _ _ _),mul_comm ε]
  by_cases hx : mass a n x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (hb _ (mem_mass hx)) (mass_nonneg _ _ _)
end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

-- review/B8/critical/FluxIdentity.lean
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
local notation "circleM" => volume.restrict (Ioc (0:ℝ) (2*π))
local notation "diskM" => volume.restrict (ball 3)
variable {f : Pt → ℂ} 
variable {a b : Pt}

def target (H : Radial.Profile) (k : ℝ) (x y : Pt) := freeKernel H k x y * (k:ℂ)^2

theorem kernel_cont_off (c : ClassicalFacts H) (hk : 0 < k) (h : a ≠ b) :
    ContinuousAt (fun p : Pt × Pt => target H k p.1 p.2) (b,a) := by
  have hn : 0 < k*‖a-b‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have hc : Continuous (fun p : Pt × Pt => k*‖p.2-p.1‖) := by fun_prop
  have hh : ContinuousAt (fun p : Pt × Pt => H 0 (k*‖p.2-p.1‖)) (b,a) :=
    by
      have hd : ContinuousAt (H 0) (k*‖a-b‖) := (c.relations.1 _ hn).continuousAt
      exact hd.tendsto.comp (hc.tendsto (b,a))
  unfold target freeKernel
  have h1 : ContinuousAt (fun p : Pt × Pt => Complex.I / 4 * H 0 (k*‖p.2-p.1‖)) (b,a) :=
    hh.const_mul (Complex.I/4)
  exact h1.mul_const ((k:ℂ)^2)

theorem near_mass (c : ClassicalFacts H) (hk : 0 < k) (ha : ‖a‖ ≤ 1/2)
    (x : Pt) (n : ℕ) :
    Integrable (fun y => mass a n y • target H k x y) unitDisk ∧
      near H k (source a n) x = ∫ y, mass a n y • target H k x y ∂unitDisk := by
  have he (y : Pt) : freeKernel H k x y * scaled k (source a n) y =
      mass a n y • target H k x y := by
    rw [scaled,source,target,Complex.real_smul]
    ring
  rw [near,free_on_unit H k (support_scaled k (source_unit ha n))]
  simp_rw [← he]
  exact ⟨near_mem c hk (source_cont a n) _,trivial⟩

theorem near_uniform (c : ClassicalFacts H) (hk : 0 < k) (ha : ‖a‖ ≤ 1/2)
    (h : a ≠ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, dist x b < liftRadius n →
      ‖near H k (source a n) x - target H k b a‖ ≤ ε := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (kernel_cont_off c hk h) ε hε
  filter_upwards [small.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  obtain ⟨hi,he⟩ := near_mass c hk ha x n
  rw [he]
  apply mean_le (int_mass_unit ha n) hi
  intro y hy
  rw [← dist_eq_norm]
  exact (hc (show dist (x,y) (b,a) < δ by
    rw [Prod.dist_eq];exact max_lt (hx.trans hn) (hy.trans hn))).le

theorem pair_formula (H : Radial.Profile) (k : ℝ) (a b : Pt) (n : ℕ) (x : Pt) :
    pair H k (source a n) (source b n) x =
      mass b n x • (k^2 * (near H k (source a n) x).im) := by
  rw [pair,momentum,scaled,source,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_im,smul_eq_mul]
  ring

theorem target_im (H : Radial.Profile) (k : ℝ) (a b : Pt) :
    k^2*(target H k b a).im = k^4/4 * (H 0 (k*‖a-b‖)).re := by
  rw [target,freeKernel,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.mul_im]
  norm_num
  ring

theorem pair_limit (c : ClassicalFacts H) (hk : 0 < k)
    (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) (h : a ≠ b) :
    Tendsto (fun n => ∫ x, pair H k (source a n) (source b n) x ∂diskM)
      atTop (𝓝 (k^4/4 * (H 0 (k*‖a-b‖)).re)) := by
  rw [← target_im]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/2/k^2 := by positivity
  filter_upwards [near_uniform c hk ha h hδ] with n hn
  have hi := mem_pair c hk (source_cont a n) (source_unit ha n) (source_cont b n)
  have him : Integrable (fun x => mass b n x • (k^2*(near H k (source a n) x).im)) diskM := by
    simpa only [show pair H k (source a n) (source b n) =
      fun x => mass b n x • (k^2*(near H k (source a n) x).im) from funext (pair_formula _ _ a b n)] using hi
  simp_rw [pair_formula]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (mean_le (int_mass_disk hb n) him ?_) (half_lt_self hε)
  intro x hx
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,← Complex.sub_im]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hn _ hx))
    (sq_nonneg k)).trans_eq (mul_div_cancel₀ _ (by positivity))

#print axioms pair_limit
end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
local notation "circleM" => volume.restrict (Ioc (0:ℝ) (2*π))
local notation "diskM" => volume.restrict (ball 3)
variable {f : Pt → ℂ} 
open Helmholtz.Instability.FirstBorn.Kernels (incidentPlane radialReal plane_correlation)
variable {a b : Pt}

theorem far_mass (k : ℝ) (a : Pt) (θ : ℝ) (n : ℕ) :
    Integrable (fun y => mass a n y • farGreen k θ y) unitDisk ∧
      far k (source a n) θ = ∫ y, mass a n y • farGreen k θ y ∂unitDisk := by
  have he (y : Pt) : farGreen k θ y * source a n y =
      mass a n y • farGreen k θ y := by
    rw [source,Complex.real_smul,mul_comm]
  simp_rw [← he]
  exact ⟨spatial_integrable ((far_cont' k θ).mul (source_cont a n)),rfl⟩

theorem far_bound (k : ℝ) (ha : ‖a‖ ≤ 1/2) (θ : ℝ) (n : ℕ) :
    ‖far k (source a n) θ‖ ≤ ‖farConstant k‖ := by
  rw [(far_mass k a θ n).2]
  apply mass_le (int_mass_unit ha n)
  intro y
  rw [norm_smul,Real.norm_of_nonneg (mass_nonneg _ _ _),far_norm',mul_comm]

theorem far_limit (k : ℝ) (ha : ‖a‖ ≤ 1/2) (θ : ℝ) :
    Tendsto (fun n => far k (source a n) θ) atTop (𝓝 (farGreen k θ a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((far_cont' k θ).continuousAt (x := a)) (ε/2) (half_pos hε)
  filter_upwards [small.eventually (gt_mem_nhds hδ)] with n hn
  obtain ⟨hi,he⟩ := far_mass k a θ n
  rw [he,dist_eq_norm]
  refine lt_of_le_of_lt (mean_le (int_mass_unit ha n) hi ?_) (half_lt_self hε)
  intro y hy
  rw [← dist_eq_norm]
  exact (hc (hy.trans hn)).le

theorem far_product_limit (hk : 0 < k) (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) :
    Tendsto (fun n => ∫ θ, 2*k*(conj (far k (source a n) θ) *
        far k (source b n) θ).re ∂circleM)
      atTop (𝓝 (∫ θ, 2*k*(conj (farGreen k θ a)*farGreen k θ b).re ∂circleM)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2*k*(‖farConstant k‖*‖farConstant k‖)) ?_ ?_ (integrable_const _) ?_
  · filter_upwards with n
    have ha' := far_cont k (source_cont a n)
    have hb' := far_cont k (source_cont b n)
    exact (continuous_const.mul (Complex.continuous_re.comp (ha'.star.mul hb'))).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with θ
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*k),Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (far_bound k ha θ n) (far_bound k hb θ n) (norm_nonneg _) (norm_nonneg _)
  · filter_upwards with θ
    exact ((Complex.continuous_re.tendsto _).comp ((far_limit k ha θ).star.mul (far_limit k hb θ))).const_mul _

theorem plane_real (hk : 0 < k) (a b : Pt) :
    (∫ θ, (incidentPlane k a θ * conj (incidentPlane k b θ)).re ∂circleM)
      = 2*π * Helmholtz.Instability.FirstBorn.Kernels.radialReal k a b := by
  have hc : Continuous (fun θ => incidentPlane k a θ * conj (incidentPlane k b θ)) := by
    unfold incidentPlane Disk.projection turn
    fun_prop
  have hi : Integrable (fun θ => incidentPlane k a θ * conj (incidentPlane k b θ)) circleM :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  change (∫ θ, (incidentPlane k a θ * conj (incidentPlane k b θ)).re ∂Helmholtz.Optimality.AngularParity.arc) = _
  have er (z : ℂ) : RCLike.re z = z.re := rfl
  change Integrable (fun θ => incidentPlane k a θ * conj (incidentPlane k b θ)) Helmholtz.Optimality.AngularParity.arc at hi
  have hp : (∫ θ, incidentPlane k a θ * conj (incidentPlane k b θ)
      ∂Helmholtz.Optimality.AngularParity.arc) =
      2*(π:ℂ) * (Helmholtz.Instability.FirstBorn.Kernels.radialReal k a b : ℂ) :=
    plane_correlation hk.le a b
  change (∫ θ, RCLike.re (incidentPlane k a θ * conj (incidentPlane k b θ))
    ∂Helmholtz.Optimality.AngularParity.arc) = _
  rw [integral_re hi,hp,er]
  simp

theorem constant_square (hk : 0 < k) :
    ‖farConstant k‖^2 = k^4/(8*π*k) := by
  rw [farConstant,norm_div,norm_mul,turn_unit,one_mul,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hk.le,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (by positivity)]
  ring

theorem far_product (k θ : ℝ) (a b : Pt) :
    (conj (farGreen k θ a)*farGreen k θ b).re =
      ‖farConstant k‖^2 * (incidentPlane k a θ * conj (incidentPlane k b θ)).re := by
  have he (x : Pt) : farGreen k θ x = farConstant k * conj (incidentPlane k x θ) := by
    rw [farGreen,incidentPlane,turn,turn,← Complex.exp_conj]
    simp [mul_neg]
  have hh : conj (farGreen k θ a)*farGreen k θ b =
      ((‖farConstant k‖:ℂ)^2) * (incidentPlane k a θ * conj (incidentPlane k b θ)) := by
    rw [he,he,map_mul,starRingEnd_self_apply,← Complex.mul_conj']
    ring
  rw [hh,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem radiation_limit (hk : 0 < k) (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) :
    Tendsto (fun n => ∫ θ, 2*k*(conj (far k (source a n) θ) *
        far k (source b n) θ).re ∂circleM)
      atTop (𝓝 (k^4/2 * Helmholtz.Instability.FirstBorn.Kernels.radialReal k a b)) := by
  have h := far_product_limit hk ha hb
  have he : (∫ θ, 2*k*(conj (farGreen k θ a)*farGreen k θ b).re ∂circleM) =
      k^4/2 * Helmholtz.Instability.FirstBorn.Kernels.radialReal k a b := by
    simp_rw [far_product]
    rw [integral_const_mul,integral_const_mul,plane_real hk,constant_square hk]
    field_simp
    ring
  rwa [he] at h

#print axioms radiation_limit
end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Direct.Comparison Helmholtz.HourD
open Helmholtz.Optimality.AngularParity
open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas farGreen)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk)
open Helmholtz.WaveWindow.Control
open Helmholtz.Concentration.LocalResolvent
namespace Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
local notation "Pt" => Helmholtz.Data.Plane
local notation "ray" => Helmholtz.Optimality.AngularParity.Disk.axis
variable {k : ℝ} {H : Radial.Profile} {g : Pt → ℂ} {v : Pt → ℂ}
set_option maxHeartbeats 1800000

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
local notation "circleM" => volume.restrict (Ioc (0:ℝ) (2*π))
local notation "diskM" => volume.restrict (ball 3)
variable {f : Pt → ℂ} 
open Helmholtz.Instability.FirstBorn.Kernels (radialReal)
open Helmholtz.Optimality.AngularParity.Disk (bessel)

theorem normalized_pair (c : ClassicalFacts H) (hk : 0 < k) {a b : Pt}
    (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) (h : a ≠ b) :
    (H 0 (k*‖a-b‖)).re = (bessel 0 (k*‖a-b‖)).re := by
  have hleft := (pair_limit c hk ha hb h).add (pair_limit c hk hb ha h.symm)
  have hright := radiation_limit hk ha hb
  have he := tendsto_nhds_unique (hleft.congr' (Eventually.of_forall fun n =>
    polarized c hk (source_cont a n) (source_unit ha n)
      (source_cont b n) (source_unit hb n))) hright
  rw [norm_sub_rev b a,Helmholtz.Instability.FirstBorn.Kernels.radialReal] at he
  apply mul_left_cancel₀ (show k^4/2 ≠ 0 by positivity)
  linarith

theorem normalization (c : ClassicalFacts H) : BesselNormalization H := by
  intro t ht
  let a := ((1/2:ℝ) • ray 0)
  have ha : ‖a‖ = 1/2 := by
    unfold a
    rw [norm_smul,axis_unit,Real.norm_of_nonneg (by norm_num),mul_one]
  have hn : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; norm_num)
  have he := normalized_pair c (by positivity : 0 < 2*t) ha.le
    (by norm_num : ‖(0:Pt)‖ ≤ 1/2) hn
  rwa [sub_zero,ha,show 2*t*(1/2) = t by ring] at he

#print axioms normalization
end Helmholtz.Instability.P1HS.Cone.Source.BesselFlux
end

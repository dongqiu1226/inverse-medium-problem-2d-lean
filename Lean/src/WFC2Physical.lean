import WFC2Mismatch
import Helmholtz.ScatteringPhysical

/-! TeX 138–165, 2281–2295, 2490–2509, C. The operator of the volume
problem and the paper's actual far field agree, conditional on a free
single-source representation. No perturbed far-field or derivative
identity is an input. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data
open Helmholtz.Nontrapping (chart)
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem plane_incident (k θ : ℝ) (z : ℂ) :
    Acoustic.incident k θ (chart.symm z) = planePhase k z (az θ) := by
  rw [Acoustic.incident,ScatteringPhysical.direction_inner,phase_polar,
    chart.apply_symm_apply,chart.symm.norm_map]
  congr 1
  push_cast
  ring

theorem physical_coeff {k : ℝ} (hk : 0 < k) :
    ScatteringPhysical.coeff k = amplitude k := by
  have he : k^(3/2:ℝ) = k * Real.sqrt k := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hk,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [ScatteringPhysical.coeff,amplitude,he]
  push_cast
  rw [show (π:ℂ)/4*Complex.I = (π:ℂ)*Complex.I/4 by ring]
  ring

/-- Free Helmholtz equation with compact source, with a single incident
plane wave included on both sides. Independent classical input to verify.
F represents the scaled outgoing inverse, so there is no extra k² in F. -/
def FreeSourceLaw (k : ℝ) (F : DiskOp) : Prop :=
  ∀ (θ : ℝ) (v : Plane → ℂ) (g : ℂ → ℂ),
    let w := Acoustic.incident k θ + v
    ContDiff ℝ 2 w → ContDiff ℝ 2 v → Acoustic.outgoing k v →
    Continuous g → (∀ z, 1/2 < ‖z‖ → g z = 0) →
    (∀ x, Acoustic.laplacian w x + (k:ℂ)^2*w x = -(k:ℂ)^2 * g (chart x)) →
    ∀ f : Waves area, (f : Disk → ℂ) =ᵐ[area] (fun y => g (coordinates y)) →
      ((F f : Disk → ℂ) =ᵐ[area] fun y => v (chart.symm (coordinates y))) ∧
      Acoustic.expansion k v (fun t => ScatteringPhysical.coeff k *
        ∫ y, conj (Acoustic.incident k t (chart.symm (coordinates y))) * f y ∂area)

variable (M : Model ℂ) (N k : ℝ) (F : DiskOp) (u : ℝ)

def OnProfile (m : Medium) : Prop := ∀ x, m.n x = 1 + M.profileV N u (chart x)

theorem beam_unique (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ F)
    (hv : GPSProfile (M.profileV N u)) (θ : Angle) (w : Waves area)
    (hw : w = beam k θ + F (physicalV M N u w)) :
    w = totalBeam M N k F u θ := by
  obtain ⟨he,hzero,_⟩ := physical_volume M N u hd (inv_pos.mpr (zero_lt_one.trans_le hk))
    (inv_le_one_of_one_le₀ hk) hv
  let V := physicalV M N u
  let b := beam k θ
  have ht : totalBeam M N k F u θ = b + F (V (totalBeam M N k F u θ)) := by
    change b + volumeInverse F V (V b) = b + F (V (b + volumeInverse F V (V b)))
    rw [map_add V]
    exact congrArg (b + ·) (he (V b))
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,map_sub]
  exact (congrArg₂ (fun a d : Waves area => a-d) hw ht).trans (add_sub_add_left_eq_sub _ _ _)

set_option maxHeartbeats 1800000 in
theorem solution_expansion (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ F)
    (hv : GPSProfile (M.profileV N u)) (hlaw : FreeSourceLaw k F)
    {m : Medium} (hm : OnProfile M N u m)
    {θ : ℝ} {v : Plane → ℂ} (hs : Acoustic.solution m k θ v) :
    Acoustic.expansion k v (fun t => measuredKernel M N k F u (az t) (az θ)) := by
  let w := Acoustic.incident k θ + v
  obtain ⟨hw,hv',hout,hpde⟩ := hs
  let g := fun z : ℂ => (M.profileV N u z : ℂ) * w (chart.symm z)
  have cg : Continuous g := (Complex.continuous_ofReal.comp hv.smooth.continuous).mul
    (hw.continuous.comp chart.symm.continuous)
  have hg (z : ℂ) (hz : 1/2 < ‖z‖) : g z = 0 := by simp [g,hv.outside z hz]
  have he (x : Plane) : Acoustic.laplacian w x + (k:ℂ)^2*w x = -(k:ℂ)^2 * g (chart x) := by
    have hp : Acoustic.laplacian w x + (k:ℂ)^2 * (m.n x:ℂ) * w x = 0 := hpde x
    rw [hm x,Complex.ofReal_add,Complex.ofReal_one] at hp
    unfold g
    rw [chart.symm_apply_apply]
    linear_combination hp
  let W : C(Disk,ℂ) := ⟨fun y => w (chart.symm (coordinates y)),
    hw.continuous.comp (chart.symm.continuous.comp coordinates.continuous)⟩
  let f := physicalV M N u (embed area W)
  have hf : (f : Disk → ℂ) =ᵐ[area] fun y => g (coordinates y) := by
    unfold f
    rw [← medium_value M N u hv,pointwise_embed]
    exact embed_ae area _
  obtain ⟨hf',he'⟩ := hlaw θ v g hw hv' hout cg hg he f hf
  have hsol : embed area W = beam k (az θ) + F f := by
    apply Lp.ext
    filter_upwards [embed_ae area W,beam_value k (az θ),hf',
      Lp.coeFn_add (beam k (az θ)) (F f)] with y hy hb hy' hadd
    rw [hy,hadd,Pi.add_apply,hb,hy']
    change Acoustic.incident k θ (chart.symm (coordinates y)) + _ = _
    rw [plane_incident]
  have hw' := beam_unique M N k F u hk hd hv (az θ) (embed area W) hsol
  have hfun : (fun t => measuredKernel M N k F u (az t) (az θ)) =
      (fun t => ScatteringPhysical.coeff k *
        ∫ y, conj (Acoustic.incident k t (chart.symm (coordinates y))) * f y ∂area) := by
    funext t
    rw [measuredKernel_apply,← hw',physical_coeff (zero_lt_one.trans_le hk)]
    simp only [plane_incident,f]
  rw [hfun]
  exact he'

theorem forward_readout (hk : 1 ≤ k) (hd : GPSDirect k⁻¹ F)
    (hv : GPSProfile (M.profileV N u)) (hlaw : FreeSourceLaw k F)
    {m : Medium} (hm : OnProfile M N u m)
    {A : Forward} {S : Set Medium} (ha : Acoustic.ForwardProblem S A) (hs : m ∈ S) :
    PlaneReadout M N k F u (A m k) := by
  obtain ⟨v,hv',p,hp,he⟩ := ha m hs k (zero_lt_one.trans_le hk)
  filter_upwards [he] with z hz
  rw [← hz]
  have h := Acoustic.coefficient_unique (hp z.2)
    (solution_expansion M N k F u hk hd hv hlaw hm (hv' z.2))
  exact (congrFun h z.1).trans (measuredKernel_apply M N k F u (az z.1) (az z.2))

/-- The real two-plane of the lens and the complex coordinate disk of the
free field carry the same coefficient, with no change of frequency. -/
def diskModel (L : Model Plane) : Model ℂ where
  r := L.r ∘ chart.symm
  χ := L.χ ∘ chart.symm
  ℓ := L.ℓ.comp chart.symm.toContinuousLinearEquiv.toContinuousLinearMap
  norm := by
    apply opNorm_le_bound _ zero_le_one
    intro z
    change ‖L.ℓ (chart.symm z)‖ ≤ _
    exact (L.ℓ.le_opNorm _).trans (by rw [chart.symm.norm_map];gcongr;exact L.norm)
  sr := L.sr.comp chart.symm.toContinuousLinearEquiv.contDiff
  cr := L.cr.comp_homeomorph chart.symm.toHomeomorph
  sc := L.sc.comp chart.symm.toContinuousLinearEquiv.contDiff
  cc := L.cc.comp_homeomorph chart.symm.toHomeomorph

theorem transfer_profile {L : Model Plane} {m : Medium}
    (h : m.n = medium L.r (L.Q N) u) : OnProfile (diskModel L) N u m := by
  intro x
  rw [h]
  change 1 + L.r x + u * L.Q N x =
    1 + (L.r (chart.symm (chart x)) + u * L.Q N (chart.symm (chart x)))
  rw [chart.symm_apply_apply,add_assoc]

theorem transfer_background {L : Model Plane} (h : L.Background) :
    (diskModel L).Background := by
  constructor
  · intro z
    exact h.range (chart.symm z)
  · intro z
    have hh := h.radial (chart.symm z)
    rw [riesz_inner] at hh ⊢
    have hd := ((L.sr.differentiable (by simp) (chart.symm z)).hasFDerivAt.comp z
      chart.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
    change 3/2 ≤ 2*(1+L.r (chart.symm z)) +
      fderiv ℝ (L.r ∘ chart.symm) z z
    rw [hd]
    exact hh
  · intro z hz
    have ht : chart.symm z ∈ tsupport L.χ :=
      tsupport_comp_subset_preimage L.χ chart.symm.continuous hz
    obtain ⟨hr,hc⟩ := h.inside _ ht
    rw [chart.symm.norm_map] at hr
    exact ⟨hr,hc⟩

theorem transfer_support {L : Model Plane} (h : ∀ z, L.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (z : ℂ) (hz : (diskModel L).r z ≠ 0) : ‖z‖ ≤ 1/2 := by
  simpa only [chart.symm.norm_map] using h (chart.symm z) hz

#print axioms diskModel
#print axioms transfer_profile
#print axioms transfer_background
#print axioms transfer_support
#print axioms plane_incident
#print axioms physical_coeff
#print axioms FreeSourceLaw
#print axioms OnProfile
#print axioms beam_unique
#print axioms solution_expansion
#print axioms forward_readout
end Cone
end Helmholtz.Instability.P1HS
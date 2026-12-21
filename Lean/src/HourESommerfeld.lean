import HourERadiation

/-! The radial estimate holds uniformly in the direction of escape,
for each pole. No radiation condition for a point source is an input. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.WKB (freesource freeRay hankelScale TwoOrders hankelFirst
  hankelRoot freeRay_deriv radialDist dist_first)
set_option maxHeartbeats 2500000

variable {H : Helmholtz.Radial.Profile} {k C : ℝ} {x y : Plane}

theorem freesourceE_deriv (h : TwoOrders H) (hk : 0 < k) (hr : 0 < ‖x-y‖) :
    DifferentiableAt ℝ (freesource H y k) x ∧ ∀ v : Plane,
      fderiv ℝ (freesource H y k) x v =
      (fderiv ℝ (radialDist y) x v : ℂ) * (-(k:ℂ) * (hankelScale k * H 1 (k*‖x-y‖))) := by
  have hd : HasDerivAt (freeRay H k) (-(k:ℂ)*(hankelScale k * H 1 (k*‖x-y‖)))
      (radialDist y x) := freeRay_deriv h hk hr
  have he := hd.hasFDerivAt.comp x (dist_first hr).hasFDerivAt
  change DifferentiableAt ℝ (freeRay H k ∘ radialDist y) x ∧ _
  refine ⟨he.differentiableAt,?_⟩
  intro v
  change fderiv ℝ (freeRay H k ∘ radialDist y) x v = _
  rw [he.fderiv]
  simp [Complex.real_smul]

theorem radiationE_formula (h : TwoOrders H) (hk : 0 < k) (hr : 0 < ‖x-y‖) :
    let a := fderiv ℝ (radialDist y) x (‖x‖⁻¹ • x)
    let t := k*‖x-y‖
    ‖radial (1/k) (freesource H y k) x‖ =
      Real.sqrt ‖x‖ * (k*‖hankelScale k‖) * ‖(a:ℂ)*H 1 t+Complex.I*H 0 t‖ := by
  let a := fderiv ℝ (radialDist y) x (‖x‖⁻¹ • x)
  let t := k*‖x-y‖
  have he : radial (1/k) (freesource H y k) x =
      (Real.sqrt ‖x‖:ℂ) * (-(k:ℂ) * hankelScale k) * ((a:ℂ)*H 1 t+Complex.I*H 0 t) := by
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [radial,(freesourceE_deriv h hk hr).2,freesource,freeRay]
    unfold a t
    push_cast
    field_simp
    <;> ring
  rw [he,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg hk.le]

def radiationE_price (k C : ℝ) (y : Plane) :=
  (k*‖hankelScale k‖)*(4*(C+1)/k+2*‖y‖)

theorem radiationE_decay (h : TwoOrders H) (hk : 0 < k) (hc : 0 ≤ C)
    (hx : 2*‖y‖ < ‖x‖) (ht : 1 ≤ k*‖x-y‖)
    (ha : ∀ ν : ℕ, ν ≤ 1 →
      ‖H ν (k*‖x-y‖)-hankelFirst ν (k*‖x-y‖)‖ ≤
        C*hankelRoot (k*‖x-y‖)/(k*‖x-y‖)^2) :
    ‖radial (1/k) (freesource H y k) x‖ ≤ radiationE_price k C y / Real.sqrt ‖x‖ := by
  have hx' : 0 < ‖x‖ := by linarith [norm_nonneg y]
  have hh : ‖x‖ ≤ 2*‖x-y‖ := by linarith [norm_le_norm_sub_add x y]
  have hr : 0 < ‖x-y‖ := by linarith
  have h₁ : 2*(C+1)/(k*‖x-y‖) ≤ 4*(C+1)/k/‖x‖ := by
    rw [show 4*(C+1)/k/‖x‖ = 4*(C+1)/(k*‖x‖) by ring,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(C+1)*k by positivity)]
  obtain ⟨h₂,h₃⟩ := radiusRateE_radial hr hx'
  have h₄ := (hankelE_combined hc ht ha h₂).trans (add_le_add h₁ h₃)
  rw [radiationE_formula h hk hr]
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hx'
  unfold radiationE_price
  rw [← add_div]
  have he : Real.sqrt ‖x‖ / ‖x‖ = (Real.sqrt ‖x‖)⁻¹ := by
    field_simp
    <;> nlinarith only [Real.sq_sqrt hx'.le]
  calc
    _ = (k*‖hankelScale k‖)*(4*(C+1)/k+2*‖y‖)*(Real.sqrt ‖x‖/‖x‖) := by ring
    _ = _ := by rw [he,div_eq_mul_inv _ (Real.sqrt ‖x‖)]

theorem freeRadiatesE (h : TwoOrders H) (hk : 0 < k) (y : Plane) :
    radiates (1/k) (freesource H y k) := by
  have hSup : Tendsto (fun x : Plane => ‖x‖) (Bornology.cobounded Plane) atTop :=
    tendsto_norm_cobounded_atTop
  constructor
  · filter_upwards [hSup.eventually (eventually_gt_atTop ‖y‖)] with x hx
    exact (freesourceE_deriv h hk (norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun he => (ne_of_lt hx) (congrArg norm he.symm))))).1
  obtain ⟨C,T,hc,_,ha⟩ := h.2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := radiationE_price k C y
  filter_upwards [hSup.eventually (eventually_gt_atTop (2*‖y‖)),
    hSup.eventually (eventually_gt_atTop (‖y‖+max 1 T/k)),
    hSup.eventually (eventually_gt_atTop ((D/ε)^2))] with x hx ht hd
  have hr : max 1 T ≤ k*‖x-y‖ := by
    rw [mul_comm,← div_le_iff₀ hk]
    linarith [norm_le_norm_sub_add x y]
  have hx' : 0 < ‖x‖ := by linarith [norm_nonneg y]
  rw [dist_zero_right]
  refine (radiationE_decay h hk hc hx (le_of_max_le_left hr)
    (fun ν hν => ha ν hν _ (le_of_max_le_right hr))).trans_lt ?_
  change D / Real.sqrt ‖x‖ < ε
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr hx'),mul_comm,← div_lt_iff₀ hε]
  by_contra! hle
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt hx'.le] at hs
  exact hd.not_ge hs

end Helmholtz.Simple.Upper
end

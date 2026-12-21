import DiskFarField
import InxBall

/-!
TeX 139–168, 898–937, 2281. Transfer the uniform far limit from
the quarter disk to B₁ by scaling both the source and the observer.
The k² in the Green kernel multiplies by sixteen while √R halves.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Concentration Helmholtz.Radial

def quarter (z : Plane) := (1/4:ℝ) • z

theorem quarter_norm (x : Plane) : ‖quarter x‖ = ‖x‖/4 := by
  rw [quarter,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  ring

theorem quarter_gap (R β : ℝ) (x : Plane) :
    gap (R/4) β (quarter x) = gap R β x / 4 := by
  rw [gap,gap,← quarter_norm,quarter,quarter,smul_sub,smul_smul]
  rw [show (1/4:ℝ)*R=R/4 by ring]

theorem quarter_projection (β : ℝ) (x : Plane) :
    projection β (quarter x) = projection β x / 4 := by
  simp only [projection,quarter,PiLp.smul_apply,smul_eq_mul]
  ring

theorem green_scale (H : Profile) (k r : ℝ) :
    green H (4*k) (r/4) = 16 * green H k r := by
  by_cases hr : r = 0
  · simp [green,hr]
  have h : r/4 ≠ 0 := div_ne_zero hr (by norm_num)
  rw [green,green,if_neg h,if_neg hr,show 4*k*(r/4)=k*r by ring]
  push_cast
  ring

theorem quarter_green (H : Profile) (k R β : ℝ) (x : Plane) (hR : 0 ≤ R) :
    scaledGreen H (4*k) (R/4) β (quarter x) = 8 * scaledGreen H k R β x := by
  have h₄ : Real.sqrt 4 = 2 := by norm_num
  rw [scaledGreen,scaledGreen,quarter_gap,green_scale,Real.sqrt_div hR,h₄,
    show 4*k*(R/4)=k*R by ring]
  push_cast
  ring

theorem quarter_far (k β : ℝ) (x : Plane) :
    farGreen (4*k) β (quarter x) = 8 * farGreen k β x := by
  have h₄ : Real.sqrt 4 = 2 := by norm_num
  rw [farGreen,farGreen,quarter_projection,
    show 4*k*(projection β x/4) = k*projection β x by ring,farConstant,farConstant,
    show 8*π*(4*k)=4*(8*π*k) by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h₄]
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem unit_green {H : Profile}
    (h : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {κ K : ℝ} (hκ : 0 < κ) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ k ∈ Icc κ K, ∀ β : ℝ, ∀ x ∈ ballOne,
      ‖scaledGreen H k R β x - farGreen k β x‖ ≤ ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (uniform_green h (show 0 < 4*κ by positivity) (show 0 < 4*K by positivity)
      (show 0 < 8*ε by positivity))
  filter_upwards [eventually_ge_atTop (4*T),eventually_ge_atTop (0:ℝ)] with R hR hr
  intro k hk β x hx
  have hu : quarter x ∈ domain := by
    rw [mem_domain,quarter_norm]
    linarith [inside.mp hx]
  have hv := hT (R/4) (by linarith) (4*k)
    ⟨by linarith [hk.1],by linarith [hk.2]⟩ β (quarter x) hu
  rw [quarter_green H k R β x hr,quarter_far,← mul_sub,norm_mul,
    show ‖(8:ℂ)‖ = 8 by norm_num] at hv
  linarith

#print axioms quarter_norm
#print axioms quarter_gap
#print axioms quarter_projection
#print axioms green_scale
#print axioms quarter_green
#print axioms quarter_far
#print axioms unit_green

end Helmholtz.Optimality.AngularParity.Disk.Wide
end

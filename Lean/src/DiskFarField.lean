import DiskFree

/-!
# The outgoing large-radius coefficient of the disk potential

Class C, Lemma 5.8. R denotes the observation radius. The convergence
of the radiation limit is uniform on each fixed positive compact
frequency interval, the full observation circle and the support disk.
The low-frequency estimate for the limiting quantity does not require
a common positive lower bound on the frequency.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Concentration

def axis (β : ℝ) : Plane := !₂[Real.cos β,Real.sin β]
def projection (β : ℝ) (x : Plane) := x 0 * Real.cos β + x 1 * Real.sin β
def gap (R β : ℝ) (x : Plane) := ‖R • axis β - x‖
def rootRatio (R r : ℝ) := Real.sqrt R / Real.sqrt r

theorem norm_formula (x : Plane) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  rw [← Angular.coord_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Angular.coord,pow_two]

theorem axis_unit (β : ℝ) : ‖axis β‖ = 1 := by
  have h : ‖axis β‖^2 = 1 := by
    rw [norm_formula]
    simpa [axis,add_comm] using Real.sin_sq_add_cos_sq β
  nlinarith [norm_nonneg (axis β)]

theorem project_le (β : ℝ) (x : Plane) : |projection β x| ≤ ‖x‖ := by
  have h : projection β x ^ 2 + (x 1 * Real.cos β - x 0 * Real.sin β)^2 = ‖x‖^2 := by
    rw [norm_formula]
    unfold projection
    linear_combination ((x 0)^2+(x 1)^2) * Real.sin_sq_add_cos_sq β
  nlinarith [sq_nonneg (x 1 * Real.cos β - x 0 * Real.sin β),
    norm_nonneg x,sq_abs (projection β x)]

theorem gap_sq (R β : ℝ) (x : Plane) :
    gap R β x ^ 2 = R^2 - 2*R*projection β x + ‖x‖^2 := by
  unfold gap projection
  rw [norm_formula,norm_formula]
  simp [axis]
  <;> linear_combination R^2 * Real.sin_sq_add_cos_sq β

theorem gap_bounded {R : ℝ} (hR : 1 ≤ R) (β : ℝ) {x : Plane} (hx : x ∈ domain) :
    |gap R β x - R| ≤ 1/4 ∧ R/2 ≤ gap R β x := by
  have hu := norm_smul R (axis β)
  rw [Real.norm_of_nonneg (zero_le_one.trans hR),axis_unit,mul_one] at hu
  have h₁ := norm_sub_norm_le (R • axis β) x
  have h₂ := norm_sub_le (R • axis β) x
  rw [hu] at h₁ h₂
  have h := mem_domain.mp hx
  unfold gap
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

/-- Exact uniform control of the phase defect before multiplying by k. -/
theorem phase_defect {R : ℝ} (hR : 1 ≤ R) (β : ℝ) {x : Plane} (hx : x ∈ domain) :
    |gap R β x - R + projection β x| ≤ 1/R := by
  let r := gap R β x
  let p := projection β x
  have hR₀ := zero_lt_one.trans_le hR
  have hpr : |p| ≤ ‖x‖ := project_le _ _
  have hnorm := mem_domain.mp hx
  have hp : p ≤ 1/4 := (le_abs_self p).trans (hpr.trans hnorm)
  have hr : R/2 ≤ r := (gap_bounded hR β hx).2
  have ht : R ≤ r + R - p := by linarith
  have hg : 0 < r+R-p := hR₀.trans_le ht
  have he : (r-R+p)*(r+R-p) = ‖x‖^2-p^2 := by
    unfold r p
    linear_combination gap_sq R β x
  have hu : 0 ≤ ‖x‖^2 - p^2 := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg p) hpr 2,sq_abs p]
  have h₁ : 0 ≤ r-R+p := le_of_mul_le_mul_right (by rw [zero_mul,he]; exact hu) hg
  change |r-R+p| ≤ _
  rw [abs_of_nonneg h₁,le_div_iff₀ hR₀]
  exact (mul_le_mul_of_nonneg_left ht h₁).trans
    (he.trans_le (by nlinarith [norm_nonneg x,sq_nonneg p]))

theorem ratio_error {R : ℝ} (hR : 1 ≤ R) (β : ℝ) {x : Plane} (hx : x ∈ domain) :
    |rootRatio R (gap R β x) - 1| ≤ 1/R := by
  let r := gap R β x
  let b := rootRatio R r
  have hR₀ := zero_lt_one.trans_le hR
  have hr : R/2 ≤ r := (gap_bounded hR β hx).2
  have hr₀ := (half_pos hR₀).trans_le hr
  have hb : 0 ≤ b := by unfold b rootRatio; positivity
  have h₁ : b^2 = R/r := by
    unfold b rootRatio
    rw [div_pow,Real.sq_sqrt hR₀.le,Real.sq_sqrt hr₀.le]
  have hg : |R-r| ≤ 1/4 := by
    rw [abs_sub_comm]
    exact (gap_bounded hR β hx).1
  calc
    |b-1| ≤ |b-1| * |b+1| := le_mul_of_one_le_right (abs_nonneg _)
      (by rw [abs_of_nonneg (by linarith : 0 ≤ b+1)]; linarith)
    _ = |R-r|/r := by
      rw [← abs_mul,show (b-1)*(b+1)=b^2-1 by ring,h₁,div_sub_one hr₀.ne',
        abs_div,abs_of_pos hr₀]
    _ ≤ 1/R := by
      rw [div_le_div_iff₀ hr₀ hR₀]
      nlinarith [mul_le_mul_of_nonneg_right hg hR₀.le]

/-- Scalar large-argument asymptotic. This is an explicit external
input pending verification on the canonical Hankel function. No disk,
medium, wave, observation map or estimate is mentioned in the input. -/
def hankelLead : ℂ := (Real.sqrt (2/Real.pi):ℂ)*turn (-(Real.pi/4))
def normalizedRadial (H : Helmholtz.Radial.Profile) (t : ℝ) :=
  (Real.sqrt t:ℂ) * turn (-t) * H 0 t
def scaleOut (k : ℝ) : ℂ :=
  ((k:ℂ)^2 * Complex.I / 4) / (Real.sqrt k:ℂ)

theorem phase_quarter : Complex.I * turn (-(Real.pi/4)) = turn (Real.pi/4) := by
  have hi : turn (Real.pi/2) = Complex.I := by
    rw [turn_formula,Real.cos_pi_div_two,Real.sin_pi_div_two]
    norm_num
  rw [← hi,← turn_add]
  congr 1
  ring

theorem factor_real {k : ℝ} (hk : 0 < k) :
    Real.sqrt (2/Real.pi) * Real.sqrt (8*Real.pi*k) = 4 * Real.sqrt k := by
  rw [← Real.sqrt_mul (by positivity),show 2/Real.pi*(8*Real.pi*k) = 16*k by
    have hp := Real.pi_pos
    field_simp <;> ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num

theorem lead_eq {k : ℝ} (hk : 0 < k) : scaleOut k * hankelLead = farConstant k := by
  have hks := Real.sqrt_pos.mpr hk
  have hhs := Real.sqrt_pos.mpr (by positivity : 0 < 8*Real.pi*k)
  have he : (Real.sqrt (2/Real.pi):ℂ) * (Real.sqrt (8*Real.pi*k):ℂ) =
      4 * (Real.sqrt k:ℂ) := by exact_mod_cast factor_real hk
  have hr : (Real.sqrt k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hks.ne'
  have hd : (Real.sqrt (8*Real.pi*k):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhs.ne'
  have hf : (Real.sqrt (2/Real.pi):ℂ) / (4*(Real.sqrt k:ℂ)) =
      1 / (Real.sqrt (8*Real.pi*k):ℂ) := by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hr) hd,one_mul,he]
  unfold scaleOut hankelLead farConstant
  calc
    _ = (Complex.I * turn (-(Real.pi/4))) * (k:ℂ)^2 *
        ((Real.sqrt (2/Real.pi):ℂ) / (4*(Real.sqrt k:ℂ))) := by ring
    _ = _ := by rw [phase_quarter,hf]; ring

theorem scale_norm {k : ℝ} (hk : 0 < k) : ‖scaleOut k‖ = k * Real.sqrt k/4 := by
  rw [scaleOut,norm_div,norm_div,norm_mul,Complex.norm_I,mul_one,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg hk.le,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.sqrt_pos.mpr hk
  field_simp <;> nlinarith [Real.sq_sqrt hk.le,
    congrArg (fun u => k*u) (Real.sq_sqrt hk.le)]

def scaledGreen (H : Helmholtz.Radial.Profile) (k R β : ℝ) (x : Plane) : ℂ :=
  (Real.sqrt R:ℂ) * turn (-(k*R)) * green H k (gap R β x)
def farGreen (k β : ℝ) (x : Plane) : ℂ :=
  farConstant k * turn (-(k*projection β x))

theorem scaled_identity (H : Helmholtz.Radial.Profile) {k R : ℝ}
    (hk : 0 < k) (hR : 1 ≤ R) (β : ℝ) {x : Plane} (hx : x ∈ domain) :
    let r := gap R β x
    scaledGreen H k R β x = scaleOut k *
      ((rootRatio R r:ℂ) * turn (k*(r-R)) * normalizedRadial H (k*r)) := by
  let r := gap R β x
  have hr : 0 < r := (half_pos (zero_lt_one.trans_le hR)).trans_le (gap_bounded hR β hx).2
  have h₁ : (Real.sqrt k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
  have h₂ : (Real.sqrt r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have ht : turn (k*(r-R))*turn (-(k*r)) = turn (-(k*R)) := by
    rw [← turn_add,show k*(r-R) + -(k*r) = -(k*R) by ring]
  change (Real.sqrt R:ℂ) * turn (-(k*R)) * green H k r =
    scaleOut k * ((rootRatio R r:ℂ)*turn (k*(r-R))*normalizedRadial H (k*r))
  rw [green,if_neg hr.ne',abs_of_pos (mul_pos hk hr),rootRatio,Complex.ofReal_div,
    normalizedRadial,Real.sqrt_mul hk.le,Complex.ofReal_mul,scaleOut,← ht]
  field_simp <;> ring

theorem normalized_error {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R)
    (β : ℝ) {x : Plane} (hx : x ∈ domain)
    (u v : ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hu : ‖u-v‖ ≤ ε) :
    let r := gap R β x
    ‖(rootRatio R r:ℂ) * turn (k*(r-R)) * u - v * turn (-(k*projection β x))‖ ≤
      2*ε + ‖v‖ * (1+k) / R := by
  let r := gap R β x
  let b := rootRatio R r
  let z := turn (k*(r-R))
  let w := turn (-(k*projection β x))
  have hR₀ := zero_lt_one.trans_le hR
  have hratio : |b-1| ≤ 1/R := ratio_error hR β hx
  have hb : ‖(b:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hr₁ : 1/R ≤ 1 := (div_le_iff₀ hR₀).mpr (by linarith)
    constructor <;> linarith [(abs_le.mp hratio).1,(abs_le.mp hratio).2]
  have hratio' : ‖(b:ℂ)-1‖ ≤ 1/R := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.norm_real,Real.norm_eq_abs]
      using (show ‖((b-1:ℝ):ℂ)‖ ≤ 1/R by
        rw [Complex.norm_real,Real.norm_eq_abs]; exact hratio)
  have hz : ‖z‖ = 1 := turn_unit _
  have hdiff : ‖z-w‖ ≤ k/R := by
    refine (turn_lipschitz _ _).trans ?_
    rw [show k*(r-R) - -(k*projection β x) = k*(r-R+projection β x) by ring,
      abs_mul,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (phase_defect hR β hx) hk.le).trans_eq (by ring)
  have he : (b:ℂ)*z*u-v*w = (b:ℂ)*z*(u-v)+(((b:ℂ)-1)*z*v+(z-w)*v) := by ring
  change ‖(b:ℂ)*z*u-v*w‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_mul,hz,mul_one]
  calc
    _ ≤ 2*ε + ((1/R)*‖v‖+(k/R)*‖v‖) := by gcongr
    _ = _ := by ring

theorem green_error {H : Helmholtz.Radial.Profile} {k R : ℝ}
    (hk : 0 < k) (hR : 1 ≤ R) (β : ℝ) {x : Plane} (hx : x ∈ domain)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖normalizedRadial H (k*gap R β x) - hankelLead‖ ≤ ε) :
    ‖scaledGreen H k R β x - farGreen k β x‖ ≤
      (k*Real.sqrt k/4) * (2*ε + ‖hankelLead‖ * (1+k) / R) := by
  rw [scaled_identity H hk hR β hx,farGreen,← lead_eq hk,mul_assoc (scaleOut k) hankelLead,
    ← mul_sub,norm_mul,scale_norm hk]
  exact mul_le_mul_of_nonneg_left (normalized_error hk hR β hx _ _ hε h) (by positivity)

/-- The threshold precedes the whole compact k-window and all points
and angles. Uniformity down to k=0 is neither needed nor asserted. -/
theorem uniform_green {H : Helmholtz.Radial.Profile}
    (h : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {κ K : ℝ} (hκ : 0 < κ) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ k ∈ Icc κ K, ∀ β : ℝ, ∀ x ∈ domain,
      ‖scaledGreen H k R β x - farGreen k β x‖ ≤ ε := by
  let C := K*Real.sqrt K/4
  let δ := ε/(3*C)
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp h) δ hd)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*T/κ),
    eventually_ge_atTop (‖hankelLead‖*(1+K)/δ)] with R hR hL hU
  intro k hk β x hx
  have hk₀ := hκ.trans_le hk.1
  have hR₀ := zero_lt_one.trans_le hR
  have hgap := (gap_bounded hR β hx).2
  have ht : T ≤ k*gap R β x := by
    have h₁ : T ≤ κ*(R/2) := by linarith [(div_le_iff₀ hκ).mp hL]
    exact h₁.trans (mul_le_mul hk.1 hgap (by positivity) hk₀.le)
  have hf := (hT _ ht).le
  rw [dist_eq_norm] at hf
  have h₁ : k*Real.sqrt k/4 ≤ C := by
    unfold C
    exact div_le_div_of_nonneg_right
      (mul_le_mul hk.2 (Real.sqrt_le_sqrt hk.2) (Real.sqrt_nonneg _) hK.le) (by norm_num)
  have h₂ : ‖hankelLead‖*(1+k)/R ≤ δ := by
    rw [div_le_iff₀ hR₀]
    have h₃ := (div_le_iff₀ hd).mp hU
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk.2) (norm_nonneg _)).trans
      (h₃.trans_eq (mul_comm _ _))
  refine (green_error hk₀ hR β hx hd.le hf).trans ?_
  calc
    _ ≤ C*(2*δ+δ) := mul_le_mul h₁ (add_le_add le_rfl h₂) (by positivity) hc.le
    _ = ε := by unfold δ; field_simp <;> ring

#print axioms norm_formula
#print axioms axis_unit
#print axioms project_le
#print axioms gap_sq
#print axioms gap_bounded
#print axioms phase_defect
#print axioms ratio_error
#print axioms phase_quarter
#print axioms factor_real
#print axioms lead_eq
#print axioms scale_norm
#print axioms scaled_identity
#print axioms normalized_error
#print axioms green_error
#print axioms uniform_green

end Helmholtz.Optimality.AngularParity.Disk
end

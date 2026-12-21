import HourFMercator

/-! Optical time of a confined half turn. Hamilton time and half-wave
time are different. An arctangent primitive gives the exact conversion,
including the endpoint correction for nonzero transverse momentum. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open P1Strip (rho rho_derivative rho_index)

theorem angular_num {A p b v : ℝ} (h₁ : b^2+A = 1) (h₂ : p^2+v^2 = A) :
    A*(v^2-b^2)*(p+A) + 2*A*b^2*v^2 =
      (A-p)*((p+A)^2+(b*v)^2) := by
  linear_combination (A+p)*(A+b^2)*h₂ - (A+p)*p^2*h₁

theorem angular_fraction {A p b v : ℝ} (hp : 0 < p) (ha : 0 < A)
    (h₁ : b^2+A = 1) (h₂ : p^2+v^2 = A) (l : ℝ) :
    (1+(b*v/(p+A))^2)⁻¹ *
      (((2*l*A*v*v + b*(-(2*l*A*b)))*(p+A) -
        b*v*(-(2*b*(2*l*A*v))))/(p+A)^2) = 2*l*(A-p) := by
  have hpos : 1+(b*v/(p+A))^2 ≠ 0 := by positivity
  rw [← div_eq_inv_mul,div_eq_iff hpos,div_eq_iff (by positivity)]
  have hfrac : (1+(b*v/(p+A))^2) * (p+A)^2 = (p+A)^2+(b*v)^2 := by
    rw [div_pow,add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_assoc (2*l*(A-p)),hfrac]
  linear_combination 2*l*angular_num h₁ h₂

def correction (p b v : ℝ) := Real.arctan (b*v/(p+(1-b^2)))

theorem correction_rate {p l t : ℝ} {b v : ℝ → ℝ} (hp : 0 < p)
    (h₂ : p^2+(v t)^2 = 1-(b t)^2)
    (hb : HasDerivAt b (2*l*(1-(b t)^2)*v t) t)
    (hv : HasDerivAt v (-(2*l*(1-(b t)^2)*b t)) t) :
    HasDerivAt (fun s => correction p (b s) (v s)) (2*l*(1-(b t)^2-p)) t := by
  have hp' : 0 < 1-(b t)^2 := by rw [← h₂];positivity
  have hsum : 0 < p+(1-(b t)^2) := by positivity
  have hs := (((hb.pow 2).const_sub 1).const_add p)
  have hg := (hb.mul hv).div hs hsum.ne'
  have hh := (Real.hasDerivAt_arctan (b t*v t/(p+(1-(b t)^2)))).comp t hg
  convert hh using 1 <;> try rfl
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_div]
  exact (angular_fraction hp hp' (by ring) h₂ l).symm

variable {r p : ℕ} (h : LensData r p) (lee : LeeFlow (Phase ℂ))

theorem strip_chart : (medium h).Chart east north (-(1/4)) (1/4) (height h) (frequency r) := by
  refine ⟨(chart.norm_map _).trans (axis_unit _),?_,?_⟩
  · intro v
    rw [east_eq,north_eq,cartesian]
  intro z hz
  rw [profile_disk h hz,north_eq,one_div,inv_pow]

def opticalTime (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) (l : ℝ) (x : ℂ × ℂ) (s : ℝ) :=
  ∫ t in (0:ℝ)..s, 2*l*(1+M.r (M.frozen lee 1 0 t x).1)

theorem half_time {x : ℂ × ℂ} {s σ : ℝ} (hs : 0 < s) (hσ : |σ| = 1)
    (hx : (medium h).Char x) (hp : 0 < σ*inner ℝ east x.2)
    (hf : Antipodal east north (frequency r) σ x ((medium h).frozen lee 1 0 s x))
    (hz : ∀ t ∈ Icc 0 s, plateau h ((medium h).frozen lee 1 0 t x).1)
    (hm : ∀ t ∈ Icc 0 s, inner ℝ east ((medium h).frozen lee 1 0 t x).2 =
      inner ℝ east x.2)
    (hX : 2*inner ℝ east x.2*s = σ*π/(frequency r)) :
    opticalTime (medium h) lee (frequency r) x s = π := by
  let l := frequency r
  let M := medium h
  let a := σ*inner ℝ east x.2
  let F := fun t => M.frozen lee 1 0 t x
  let y := fun t => inner ℝ north (F t).1
  let v := fun t => inner ℝ north (F t).2
  let b := fun t => rho (l*y t)
  let T := fun t => 2*l*a*t + correction a (b t) (v t)
  have he (t : ℝ) (ht : t ∈ Icc 0 s) :
      1+M.r (F t).1 = 1-(b t)^2 := by
    have hw := (strip_chart h).profile _ (hz t ht)
    have hi : (b t)^2 + 1/Real.cosh (l*y t)^2 = 1 := rho_index _
    exact hw.trans (by linarith)
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 s) : a^2+(v t)^2 = 1-(b t)^2 := by
    have hσ' : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    unfold a v F
    rw [mul_pow,hσ',one_mul,← hm t ht,(strip_chart h).basis,M.char_flow lee hx,he t ht]
  have hd (t : ℝ) (ht : t ∈ uIcc 0 s) : HasDerivAt T (2*l*(1+M.r (F t).1)) t := by
    rw [uIcc_of_le hs.le] at ht
    have hy : HasDerivAt y (2*v t) t := M.axis_pos lee north x t
    have hb : HasDerivAt b (2*l*(1-(b t)^2)*v t) t := by
      convert (rho_derivative (l*y t)).comp t (hy.const_mul l) using 1 <;> try rfl
      have hr : P1Strip.index (l*y t) = 1-(b t)^2 := by
        have : (b t)^2 + P1Strip.index (l*y t) = 1 := rho_index _
        linarith
      rw [hr]
      ring
    have hv : HasDerivAt v (-(2*l*(1-(b t)^2)*b t)) t := by
      have hm' := M.axis_mom lee north x t
      rw [M.chart_force (strip_chart h) (hz t ht)] at hm'
      convert hm' using 1 <;> try rfl
      rw [← he t ht,(strip_chart h).profile _ (hz t ht)]
      change -(2*l*(1/Real.cosh (l*y t)^2)*rho (l*y t)) =
        -(2*l*Real.sinh (l*y t))/Real.cosh (l*y t)^3
      unfold P1Strip.rho
      ring
    have hr := correction_rate (p:=a) hp (h₂ t ht) hb hv
    convert ((hasDerivAt_id' t).const_mul (2*l*a)).add hr using 1 <;> try rfl
    rw [he t ht]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (M.frozen_ode lee 1 0 t x).continuousAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun t => 2*l*(1+M.r (F t).1)) from
      continuous_const.mul (continuous_const.add (M.sr.continuous.comp hc.fst))).intervalIntegrable _ _)
  have h₀ : F 0 = x := M.frozen_init lee 1 0 x
  have hv : v s = -v 0 := by unfold v;rw [h₀];exact hf.2.2.2
  have hy : y s = -y 0 := by unfold y;rw [h₀];exact hf.2.1
  have hb : b s = -b 0 := by simp [b,hy,P1Strip.rho,Real.sinh_neg,Real.cosh_neg,neg_div]
  have hh : 2*l*a*s = π := by
    have hn := (eq_div_iff (frequency_pos r).ne').mp hX
    have hσ' : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
    unfold l a
    linear_combination σ*hn + π*hσ'
  refine hint.trans ?_
  simp only [T,hh,hb,hv,correction,neg_mul_neg,neg_sq,mul_zero,zero_add,add_sub_cancel_right]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end

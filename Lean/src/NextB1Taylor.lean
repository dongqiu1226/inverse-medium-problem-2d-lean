import NextB1Density
import WFB1Taylor
import Helmholtz.P1S5HalfUpper

/-! Second-order expansion of the two endpoint multipliers. The
linear term uses the same coefficient as the optical distance slope.
In particular the two order-zero Riesz contributions cancel. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Jets
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.P1S5Polar (Polar Coeffs)
open Helmholtz.P1S5Symbol (fourth)
open Helmholtz.P1S5Gain (fourth_pos fourth_smooth)
open Helmholtz.WFB1.Paths (base quotient quotient_exact quotient_zero quotient_smooth)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

def r : Polar →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Plane).comp (ContinuousLinearMap.snd ℝ Plane (ℝ × Plane))
def e : Polar := (0,1,0)
def face (p : Polar) : Polar := (p.1,0,p.2.2)

theorem base_eq (p : Polar) : base r e p = face p := by
  change p - p.2.1 • ((0,1,0) : Polar) = (p.1,0,p.2.2)
  ext <;> simp

def a (n : Medium) (p : Polar) := Real.sqrt (n.n p.1)
def ell (n : Medium) (p : Polar) := fderiv ℝ n.n p.1 p.2.2 / (4*a n p)
def W (n : Medium) (p : Polar) := (fourth n p.1)⁻¹ * (fourth n (endPoint p))⁻¹
def b₂ (n : Medium) := quotient r e (quotient r e (W n))

variable {n : Medium} {p : Polar}

theorem a_pos (n : Medium) (p : Polar) : 0 < a n p := Real.sqrt_pos.mpr (n.pos _)

theorem a_regular (hn : ContDiff ℝ 4 n.n) : ContDiff ℝ 4 (a n) :=
  (hn.sqrt (fun x => (n.pos x).ne')).comp contDiff_fst

theorem ell_regular (hn : ContDiff ℝ 4 n.n) : ContDiff ℝ 3 (ell n) := by
  have hd : ContDiff ℝ 3 (fderiv ℝ n.n) := hn.fderiv_right (by norm_num)
  exact ((hd.comp contDiff_fst).clm_apply (contDiff_snd.comp contDiff_snd)).div
    (contDiff_const.mul ((a_regular hn).of_le (by norm_num)))
    (fun q => mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (a_pos _ q).ne')

theorem W_regular (hn : ContDiff ℝ 4 n.n) : ContDiff ℝ 4 (W n) := by
  have hg := (fourth_smooth hn).inv (fun x => (fourth_pos n x).ne')
  have he : ContDiff ℝ 4 endPoint := by unfold endPoint Helmholtz.P1S5Polar.endpoint; fun_prop
  exact (hg.comp contDiff_fst).mul (hg.comp he)

theorem b₂_regular (hn : ContDiff ℝ 4 n.n) : ContDiff ℝ 2 (b₂ n) :=
  quotient_smooth r e (n:=2) (quotient_smooth r e (n:=3) (W_regular hn))

theorem W_zero (n : Medium) (p : Polar) : W n (face p) = (a n p)⁻¹ := by
  have he : endPoint (face p) = p.1 := by simp [endPoint,Helmholtz.P1S5Polar.endpoint,face]
  rw [W,he]
  change (fourth n p.1)⁻¹ * (fourth n p.1)⁻¹ = _
  rw [← sq,inv_pow,fourth,Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

theorem W_linear (hn : ContDiff ℝ 4 n.n) (p : Polar) :
    fderiv ℝ (W n) (face p) e = -ell n p / (a n p)^2 := by
  let x := p.1
  let θ := p.2.2
  let Y := fun t : ℝ => x + t • θ
  have hy : HasDerivAt Y θ 0 := by
    simpa only [Y,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const θ).const_add x)
  have hy₀ : Y 0 = x := by simp [Y]
  have hd : HasDerivAt (fun t => n.n (Y t)) (fderiv ℝ n.n x θ) 0 := by
    have h := (hn.differentiable (by norm_num) (Y 0)).hasFDerivAt.comp_hasDerivAt 0 hy
    rw [hy₀] at h
    exact h
  have hp : 0 < n.n (Y 0) := n.pos _
  have hf : 0 < fourth n (Y 0) := fourth_pos _ _
  have hg := ((hd.sqrt hp.ne').sqrt (Real.sqrt_pos.mpr hp).ne').inv hf.ne'
  let T : ℝ → Polar := fun t => (x,t,θ)
  have hT : HasDerivAt T e 0 :=
    (hasDerivAt_const 0 x).prodMk ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 θ))
  have hh := ((W_regular hn).differentiable (by norm_num) (T 0)).hasFDerivAt.comp_hasDerivAt 0 hT
  have hh' : HasDerivAt (fun t => (fourth n x)⁻¹ * (fourth n (Y t))⁻¹)
      (fderiv ℝ (W n) (face p) e) 0 := hh
  rw [hh'.unique (hg.const_mul (fourth n x)⁻¹),hy₀]
  have h₀ : 0 < a n p := a_pos n p
  have h₁ : 0 < fourth n x := fourth_pos _ _
  have he : (fourth n x)^2 = a n p := Real.sq_sqrt (Real.sqrt_nonneg _)
  unfold ell
  change _ = -(fderiv ℝ n.n x θ / (4*a n p)) / (a n p)^2
  simp only [show Real.sqrt (n.n x) = a n p from rfl,
    show Real.sqrt (a n p) = fourth n x from rfl]
  rw [← he]
  field_simp
  <;> ring

theorem weight_formula (hn : ContDiff ℝ 4 n.n) (p : Polar) :
    W n p = (a n p)⁻¹ - p.2.1 * ell n p / (a n p)^2 + p.2.1^2 * b₂ n p := by
  have h₁ := quotient_exact r e ((W_regular hn).of_le (by norm_num)) p
  have h₂ := quotient_exact r e
    ((quotient_smooth r e (n:=3) (W_regular hn)).of_le (by norm_num)) p
  rw [base_eq,quotient_zero r e _ (show r (face p) = 0 from rfl),W_linear hn] at h₂
  rw [h₁,base_eq,W_zero,h₂]
  change (a n p)⁻¹ + p.2.1 * (-ell n p / (a n p)^2 + p.2.1*b₂ n p) = _
  ring

#print axioms W_linear
#print axioms weight_formula
end Helmholtz.Simple.Upper.Incoming.Boundary.Jets
end

import FinishAInterior

/-! Linear splitting of the first two coefficients into a compact
principal symbol and a compact adjoint correction. Here the two
scalar placements differ in the last derivative only. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {a b q d e : Pair → ℝ} {h R : ℝ}

def Side.velocity (s : Side) (q : Pair → ℝ) (z : Pair) : Pair :=
  match s with
  | .before => (dp q z,0)
  | .after => (0,-dx q z)

def Side.combine (s : Side) (X Z : Op) :=
  match s with
  | .before => X-Z
  | .after => X+Z

theorem Side.combine_add (s : Side) (X Y Z W : Op) :
    s.combine (X+Y) (Z+W) = s.combine X Z + s.combine Y W := by
  cases s <;> simp only [Side.combine] <;> abel

theorem Side.combine_smul (s : Side) (c : ℝ) (X Z : Op) :
    s.combine (c • X) (c • Z) = c • s.combine X Z := by
  cases s <;> simp only [Side.combine,smul_add,smul_sub]

def cross (s : Side) (q a : Pair → ℝ) (z : Pair) := fderiv ℝ a z (s.velocity q z)

def correction (q a d : Pair → ℝ) := mixedTrace q * a + q * ((2:ℝ) • d)

def leading (s : Side) (h : ℝ) (q a d : Pair → ℝ) :=
  s.combine (action h (q*a) - Complex.I • ((h/2:ℝ) • action h (correction q a d)))
    (Complex.I • (h • action h (cross s q a)))

theorem limited_cross (s : Side) (hq : ContDiff ℝ ∞ q) (ha : Limited R a) :
    Limited R (cross s q a) := by
  have hd : ContDiff ℝ ∞ (s.velocity q) := by
    cases s
    · exact (smooth_dp hq).prodMk contDiff_const
    exact contDiff_const.prodMk (smooth_dx hq).neg
  refine ⟨(contDiff_infty_iff_fderiv.mp ha.smooth).2.clm_apply hd,?_⟩
  intro z hz
  rw [cross,exterior ha hz,ContinuousLinearMap.zero_apply]

theorem limited_correction (hq : ContDiff ℝ ∞ q) (ha : Limited R a) (hd : Limited R d) :
    Limited R (correction q a d) :=
  (pin ha (trace_smooth hq)).add (pin (hd.smul _) hq)

theorem leading_add (s : Side) (hh : 0 < h) (hq : ContDiff ℝ ∞ q)
    (ha : Limited R a) (hb : Limited R b) (hd : Limited R d) (he : Limited R e) :
    leading s h q (a+b) (d+e) = leading s h q a d + leading s h q b e := by
  have h₁ : cross s q (a+b) = cross s q a + cross s q b := by
    funext z
    exact congrFun (dir_add ha.smooth hb.smooth (s.velocity q z)) z
  have h₂ : correction q (a+b) (d+e) = correction q a d + correction q b e := by
    unfold correction
    rw [mul_add,smul_add,mul_add,add_add_add_comm]
  unfold leading
  rw [h₁,h₂,mul_add,action_add hh (pin ha hq) (pin hb hq),
    action_add hh (limited_correction hq ha hd) (limited_correction hq hb he),
    action_add hh (limited_cross s hq ha) (limited_cross s hq hb)]
  simp only [smul_add]
  rw [add_sub_add_comm,s.combine_add]

theorem leading_smul (s : Side) (hh : 0 < h) (hq : ContDiff ℝ ∞ q)
    (ha : Limited R a) (hd : Limited R d) (v : ℝ) :
    leading s h q (v • a) (v • d) = v • leading s h q a d := by
  have h₁ : cross s q (v • a) = v • cross s q a := by
    funext z
    exact DFunLike.congr_fun
      (((ha.smooth.differentiable (by simp) z).hasFDerivAt.const_smul v).fderiv)
      (s.velocity q z)
  have h₂ : correction q (v • a) (v • d) = v • correction q a d := by
    unfold correction
    rw [smul_comm (2:ℝ) v,mul_smul_comm,mul_smul_comm,smul_add]
  unfold leading
  rw [h₁,h₂,mul_smul_comm,action_smul hh (pin ha hq),
    action_smul hh (limited_correction hq ha hd),
    action_smul hh (limited_cross s hq ha),
    smul_comm (h/2:ℝ) v,smul_comm Complex.I v,← smul_sub,
    smul_comm h v,smul_comm Complex.I v,s.combine_smul]

theorem reduced (s : Side) (h : ℝ) (Q : Op) (q a b : Pair → ℝ) (c : ℝ) :
    zeroAndOne s h Q q a b c = c • Q +
      leading s h q (residue c (a*b)) (adjointTerm a b) := by
  have ht : (fun z => 2 * adjointTerm a b z) = (2:ℝ) • adjointTerm a b := rfl
  have hd (z : Pair) : fderiv ℝ (residue c (a*b)) z = fderiv ℝ (a*b) z := by
    unfold residue
    simp only [fderiv_sub_const]
  have he (z : Pair) : fderiv ℝ (a*b) z (0,-dx q z) = -fderiv ℝ (a*b) z (0,dx q z) := by
    rw [← map_neg]
    change fderiv ℝ (a*b) z (0,-dx q z) = fderiv ℝ (a*b) z (-(0:Plane),-dx q z)
    rw [neg_zero]
  unfold leading cross
  cases s <;>
    simp only [zeroAndOne,Side.combine,correction,Side.velocity,dir,hd,ht,he] <;>
    abel

end Helmholtz.StaticConstruction.Standard.Fixed
end

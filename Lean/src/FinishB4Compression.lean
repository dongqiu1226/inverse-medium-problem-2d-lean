import FinishB4Average

/-! §5. The rescaling of the convolution costs (1+r)^j in order j.
If the approximants must belong to the original closed Hölder ball,
multiply the contrast by (1+r)^(-(l+1)). This prevents an enlargement
of the admissible class, including at the Lipschitz endpoint. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Concentration.Virial
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2500000

variable {w f : Plane → ℝ} {r β ε : ℝ} {j l : ℕ} {n : Medium}

structure Kernel (w : Plane → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  support : LocalWeight w (r/2)
  smooth : ContDiff ℝ ∞ w

theorem kernel_exists (hr : 0 < r) : ∃ w, Kernel w r := by
  obtain ⟨w,hw,hs⟩ := weight_exists (half_pos hr)
  exact ⟨w,hr,hw,hs⟩

theorem Kernel.large (h : Kernel w r) : LocalWeight w r :=
  ⟨h.support.cont,h.support.nn,
    h.support.supp.trans (closedBall_subset_closedBall (half_le_self h.pos.le)),h.support.mass⟩

def factor (l : ℕ) (r : ℝ) := ((1+r)^(l+1))⁻¹
def cost (l j : ℕ) (r : ℝ) := factor l r * (1+r)^j
def raw (w f : Plane → ℝ) (r : ℝ) (x : Plane) := convolve w f ((1+r) • x)
def scale (w f : Plane → ℝ) (l : ℕ) (r : ℝ) (x : Plane) := factor l r • raw w f r x
def adjusted (w : Plane → ℝ) (n : Medium) (l : ℕ) (r : ℝ) (x : Plane) :=
  1 + scale w (fun y => n.n y-1) l r x

theorem cost_pos (l j : ℕ) (hr : 0 < r) : 0 < cost l j r := by
  unfold cost factor
  positivity

theorem cost_le_one (hr : 0 < r) (hj : j ≤ l+1) : cost l j r ≤ 1 := by
  unfold cost factor
  rw [inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_right₀ (by linarith) hj

theorem factor_le_one (l : ℕ) (hr : 0 < r) : factor l r ≤ 1 := by
  simpa only [cost,pow_zero,mul_one] using cost_le_one hr (Nat.zero_le (l+1))

theorem cost_top (hr : 0 < r) (hv : β ≤ 1) (l : ℕ) :
    cost l l r * (1+r)^β ≤ 1 := by
  have hb : (1+r)^β ≤ 1+r :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+r) hv).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left hb (cost_pos l l hr).le).trans ?_
  rw [cost,mul_assoc,← pow_succ]
  exact cost_le_one hr le_rfl

theorem Kernel.inf (h : Kernel w r) (hf : Continuous f) :
    ContDiff ℝ ∞ (convolve w f) := smoothed_smooth h.support h.smooth hf

theorem Kernel.raw_smooth (h : Kernel w r) (hf : Continuous f) : ContDiff ℝ ∞ (raw w f r) :=
  (h.inf hf).comp (contDiff_id.const_smul (1+r))

theorem Kernel.smooth_scale (h : Kernel w r) (hf : Continuous f) (l : ℕ) :
    ContDiff ℝ ∞ (scale w f l r) := (h.raw_smooth hf).const_smul (factor l r)

theorem Kernel.smooth_adjusted (h : Kernel w r) (n : Medium) (l : ℕ) :
    ContDiff ℝ ∞ (adjusted w n l r) :=
  contDiff_const.add (h.smooth_scale (n.cont.sub continuous_const) l)

theorem Kernel.raw_jet (h : Kernel w r) (hf : ContDiff ℝ j f) (x : Plane) :
    iteratedFDeriv ℝ j (raw w f r) x =
      (1+r)^j • convolve w (iteratedFDeriv ℝ j f) ((1+r) • x) := by
  rw [← convolution_jet h.support hf]
  exact congrFun (iteratedFDeriv_comp_const_smul (1+r)
    (contDiff_infty.mp (h.inf hf.continuous) j)) x

theorem Kernel.scale_jet (h : Kernel w r) (hf : ContDiff ℝ j f) (l : ℕ) (x : Plane) :
    iteratedFDeriv ℝ j (scale w f l r) x =
      cost l j r • convolve w (iteratedFDeriv ℝ j f) ((1+r) • x) := by
  unfold scale
  rw [iteratedFDeriv_const_smul_apply'
    (contDiff_infty.mp (h.raw_smooth hf.continuous) j).contDiffAt,h.raw_jet hf,smul_smul,cost]

theorem Kernel.lower (h : Kernel w r) (hf : ContDiff ℝ j f) (hj : j ≤ l)
    {M : ℝ} (hb : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) (x : Plane) :
    ‖iteratedFDeriv ℝ j (scale w f l r) x‖ ≤ M := by
  rw [h.scale_jet hf,norm_smul,Real.norm_of_nonneg (cost_pos _ _ h.pos).le]
  have hc : cost l j r ≤ 1 := cost_le_one h.pos (by omega)
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  exact convolution_bound h.support (hf.continuous_iteratedFDeriv le_rfl) hb _

theorem Kernel.high (h : Kernel w r) (hf : ContDiff ℝ l f) (hv : β ≤ 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hh : ∀ x y, ‖iteratedFDeriv ℝ l f x-iteratedFDeriv ℝ l f y‖ ≤ D * ‖x-y‖^β)
    (x y : Plane) : ‖iteratedFDeriv ℝ l (scale w f l r) x -
      iteratedFDeriv ℝ l (scale w f l r) y‖ ≤ D * ‖x-y‖^β := by
  have hp := h.pos
  rw [h.scale_jet hf,h.scale_jet hf,← smul_sub,norm_smul,
    Real.norm_of_nonneg (cost_pos _ _ hp).le]
  have hi := convolution_control (q:=fun t => D*t^β) h.support
    (hf.continuous_iteratedFDeriv le_rfl) hh ((1+r) • x) ((1+r) • y)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _)] at hi
  apply (mul_le_mul_of_nonneg_left hi (cost_pos _ _ hp).le).trans
  calc
    _ = (cost l l r * (1+r)^β) * (D * ‖x-y‖^β) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (cost_top hp hv l)

theorem adjusted_sub (w : Plane → ℝ) (n : Medium) (l : ℕ) (r : ℝ) :
    (fun x => adjusted w n l r x - 1) = scale w (fun y => n.n y-1) l r := by
  funext x
  exact add_sub_cancel_left _ _

theorem Kernel.regular (h : Kernel w r) (hn : n ∈ regular l β ε)
    (hv : β ≤ 1) {m : Medium} (hm : m.n = adjusted w n l r) :
    m ∈ regular l β ε := by
  obtain ⟨hf,B,D,hD,hb,hd,ht⟩ := hn
  unfold Diff.regular
  simp only [mem_setOf_eq,hm,adjusted_sub]
  exact ⟨contDiff_infty.mp (h.smooth_scale hf.continuous l) l,B,D,hD,hb,
    fun j hj => h.lower (hf.of_le (by exact_mod_cast hj)) hj (hd j hj),h.high hf hv hD ht⟩

#print axioms Kernel.regular
end Helmholtz.Simple.Diff.Smoothing
end

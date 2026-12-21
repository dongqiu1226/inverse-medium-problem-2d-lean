import Helmholtz.CauchyTrace
import Helmholtz.PencilDecay

/- Appendix B.1. Select the jump on each real sheet, including the endpoints
of the pole interval. No transversality or choice of approach angle is assumed. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

def side (s : ℝ) : ℝ := if s < 0 then -1 else 1

theorem side_cases (s : ℝ) : side s = 1 ∨ side s = -1 := by
  unfold side
  split <;> simp

theorem oriented_sum {u v w A B D : ℝ} (hp : |cubic u v w| ≤ 1)
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) :
    0 < side (cubicSlope u v w) * (A*(v*w-1)+B*(u*w-1)+D*(u*v-1)) := by
  have h₁ : 0 < (u*v-1)*(u*w-1) := lt_of_lt_of_le (by norm_num) (cofactor_product hp)
  have h₂ : 0 < (u*v-1)*(v*w-1) := by
    have h := cofactor_product (u := v) (v := u) (w := w)
      (by rw [show cubic v u w = cubic u v w by unfold cubic; ring]; exact hp)
    rw [mul_comm v u] at h
    exact lt_of_lt_of_le (by norm_num) h
  unfold side cubicSlope
  rcases mul_pos_iff.mp h₁ with ⟨h₁,h₂'⟩ | ⟨h₁,h₂'⟩ <;>
    rcases mul_pos_iff.mp h₂ with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · rw [if_neg (by linarith),one_mul]
    exact add_pos (add_pos (mul_pos ha h₄) (mul_pos hb h₂')) (mul_pos hd h₁)
  · linarith
  · linarith
  · rw [if_pos (by linarith),neg_one_mul]
    exact neg_pos.mpr (add_neg (add_neg (mul_neg_of_pos_of_neg ha h₄)
      (mul_neg_of_pos_of_neg hb h₂')) (mul_neg_of_pos_of_neg hd h₁))

def transverse (x v a b d : ℝ) (z : ℂ) : ℝ :=
  (1+a*v)*((shifted x v b z).re*(shifted x v d z).re-1) +
  (1+b*v)*((shifted x v a z).re*(shifted x v d z).re-1) +
  (1+d*v)*((shifted x v a z).re*(shifted x v b z).re-1) -
  z.im^2*(1+a*v)*(1+b*v)*(1+d*v)

theorem polynomial_im (x v a b d : ℝ) (z : ℂ) :
    (polynomialLine x v a b d z).im = z.im * transverse x v a b d z := by
  have hs (j : ℝ) : (shifted x v j z).im = (1+j*v)*z.im := by
    simp [shifted,Complex.mul_im] <;> ring
  simp only [polynomialLine, triple, transverse, sub_im, mul_im, mul_re, hs]
  ring

theorem positive_factor {c v j : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (hj : |j| < c) : 0 < 1+j*v := by
  have hp : |j*v| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hj.le (abs_nonneg v)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hv)
  linarith [(abs_lt.mp hp).1]

theorem transverse_at {c v a b d : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (ha : |a| < c) (hb : |b| < c) (hd : |d| < c) (x t : ℝ)
    (hp : |Poles.poly a b d (shear v (x,t))| ≤ 1) :
    0 < side (Poles.slope a b d (shear v (x,t))) * transverse x v a b d t := by
  have hs (j : ℝ) : (shifted x v j t).re = t+j*(v*t+x) := by
    simp [shifted,mul_re, add_comm x (v*t)] <;> ring_nf <;> simp
  simp only [transverse,hs,ofReal_im,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero]
  exact oriented_sum hp (positive_factor hc hv ha)
    (positive_factor hc hv hb) (positive_factor hc hv hd)

theorem oriented_approach {c v a b d : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (ha : |a| < c) (hb : |b| < c) (hd : |d| < c) (x t : ℝ)
    (hp : |Poles.poly a b d (shear v (x,t))| ≤ 1) :
    ∀ᶠ z in 𝓝[interiorUpper] (t:ℂ),
      0 < side (Poles.slope a b d (shear v (x,t))) * (polynomialLine x v a b d z).im := by
  let e := side (Poles.slope a b d (shear v (x,t)))
  have h : Continuous (fun z : ℂ => e * transverse x v a b d z) := by
    unfold transverse shifted
    fun_prop
  have he : ∀ᶠ z in 𝓝[interiorUpper] (t:ℂ), 0 < e * transverse x v a b d z :=
    (h.continuousWithinAt.tendsto).eventually
      (Ioi_mem_nhds (transverse_at hc hv ha hb hd x t hp))
  filter_upwards [he,self_mem_nhdsWithin] with z hz hz'
  rw [polynomial_im,mul_left_comm]
  exact mul_pos (show 0 < z.im from hz') hz

theorem exterior_value (l : ℕ) (T : ℝ) :
    transform (jet l) (T:ℂ) = (Poles.exterior Poles.bump l T:ℂ) := by
  unfold transform Poles.exterior
  rw [← intervalIntegral.integral_ofReal]
  simp only [Poles.weight, zero_add, pow_one, ofReal_mul, ofReal_inv, ofReal_sub, jet]
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _

theorem branch_boundary {c v a b d : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (ha : |a| < c) (hb : |b| < c) (hd : |d| < c) (l : ℕ) (x t : ℝ) :
    Tendsto (branch l x v a b d) (𝓝[interiorUpper] (t:ℂ))
      (𝓝 (Poles.boundary l a b d (shear v (x,t)))) := by
  let T := Poles.poly a b d (shear v (x,t))
  let s := Poles.slope a b d (shear v (x,t))
  have hc' : Continuous (polynomialLine x v a b d) := by
    unfold polynomialLine triple shifted
    fun_prop
  have hw : Tendsto (polynomialLine x v a b d) (𝓝[interiorUpper] (t:ℂ)) (𝓝 (T:ℂ)) := by
    rw [show (T:ℂ) = polynomialLine x v a b d t from (polynomial_real _ _ _ _ _ _).symm]
    exact hc'.continuousWithinAt.tendsto
  by_cases h : 1 < |T|
  · have hne (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : (T:ℂ) ≠ (y:ℂ) := by
      intro he
      have ht : T = y := Complex.ofReal_injective he
      apply not_le.mpr h
      rw [ht]
      exact abs_le.mpr hy
    have hz : jet l T = 0 := Poles.jets_zero bump_support l
      (fun ht => not_le.mpr h (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
    have he : Poles.boundary l a b d (shear v (x,t)) = transform (jet l) (T:ℂ) := by
      rw [exterior_value]
      change (⟨Poles.principal l T,(if s < 0 then Real.pi else -Real.pi)*jet l T⟩ : ℂ) = _
      rw [Poles.principal,if_pos h,hz,mul_zero]
      rfl
    rw [he]
    exact (transform_holomorphic (jet_continuous l) hne).continuousAt.tendsto.comp hw
  · have ht := le_of_not_gt h
    have hj := cauchy_trace l (side_cases s) ht hw (oriented_approach hc hv ha hb hd x t ht)
    have he : Poles.boundary l a b d (shear v (x,t)) =
        (Poles.principal l T:ℂ) - (side s:ℂ)*Real.pi*(jet l T:ℂ)*I := by
      change (⟨Poles.principal l T,(if s < 0 then Real.pi else -Real.pi)*jet l T⟩ : ℂ) = _
      by_cases hn : s < 0 <;> apply Complex.ext <;>
        simp [side,hn,mul_re,mul_im] <;> ring
    rw [he]
    exact hj

theorem shear_continuous (x v : ℝ) :
    Continuous (fun z : ℂ => shear v (x,z.re)) := by
  have h : Continuous (fun z : ℂ => ![v*z.re+x,z.re]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

theorem extension_continuous {c v : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    {l : ℕ} (hG : Continuous (Poles.candidate c l)) (x : ℝ) :
    ContinuousOn (extension c l x v) upper := by
  intro z hz
  rcases lt_or_eq_of_le (show 0 ≤ z.im from hz) with hi | he
  · have hopen : IsOpen interiorUpper := isOpen_lt continuous_const continuous_im
    exact ((extension_holomorphic hc hv l x).continuousOn.continuousAt
      (hopen.mem_nhds hi)).continuousWithinAt
  have hz' : (z.re:ℂ) = z := Complex.ext rfl he
  let t := z.re
  have ht : (t:ℂ) = z := hz'
  rw [← ht]
  have h₁ := branch_boundary hc hv (a := -c/2) (b := 0) (d := c/2)
    (by rw [abs_lt]; constructor <;> linarith) (by rwa [abs_zero])
    (by rw [abs_lt]; constructor <;> linarith) l x t
  have h₂ := branch_boundary hc hv (a := c/4) (b := c/3) (d := 3*c/4)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) l x t
  have hin : ContinuousWithinAt (extension c l x v) interiorUpper (t:ℂ) := by
    unfold ContinuousWithinAt
    rw [extension_real]
    apply (h₁.mul h₂).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (if_pos (show 0 < w.im from hw)).symm
  have hout : ContinuousWithinAt (extension c l x v) interiorUpperᶜ (t:ℂ) := by
    unfold ContinuousWithinAt
    have h := (hG.comp (shear_continuous x v)).continuousWithinAt
      (s := interiorUpperᶜ) (x := (t:ℂ))
    rw [extension_real]
    have hr := h.tendsto
    simp only [Function.comp_apply,ofReal_re] at hr
    apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (if_neg (show ¬ 0 < w.im from hw)).symm
  exact (hin.union hout).mono (by simp)

/-- B.1. The boundary condition has been discharged, with both signs derived
from the actual cubic. The hypotheses on the real estimates remain visible. -/
theorem candidate_after_trace {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hG : ContDiff ℝ D (Poles.candidate c (2*D)))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))))
    (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |reconstructed (imagPart (Poles.candidate c (2*D))) !₂[x,y]| *
      (1 + |y|)^2 ≤ K) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  exact candidate_from_boundary hc hr hD hG hg
    (fun _ hv x => extension_continuous hc hv hG.continuous x) hh hq hK hdec

#print axioms side_cases
#print axioms oriented_sum
#print axioms polynomial_im
#print axioms positive_factor
#print axioms transverse_at
#print axioms oriented_approach
#print axioms exterior_value
#print axioms branch_boundary
#print axioms shear_continuous
#print axioms extension_continuous
#print axioms candidate_after_trace
end Helmholtz.Concentration.Lines
end

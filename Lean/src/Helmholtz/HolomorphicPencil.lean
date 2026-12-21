import Helmholtz.LineContour

/-!
Appendix B.1, lines 2902–2906. Class C.
Multiply the scalar Schur complement by the conjugate cofactor to exclude
the entire closed pole interval, including the endpoints.
-/
noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology Interval ComplexConjugate
namespace Helmholtz.Concentration.Lines

theorem positive_cofactor (u : ℂ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    0 < normSq u + 1 + t*u.re := by
  rw [normSq_apply]
  have h₁ : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  nlinarith [sq_nonneg (2*u.re+t),sq_nonneg u.im]

def triple (u v w : ℂ) : ℂ := u*v*w-u-v-w

/-- If the determinant vanished, two equal imaginary parts would be
respectively nonnegative and strictly negative. No division is needed. -/
theorem triple_avoids {u v w : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) (hw : 0 < w.im)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : triple u v w ≠ (t:ℂ) := by
  intro he
  unfold triple at he
  have hid : (u*v-1)*w = u+v+(t:ℂ) := by linear_combination he
  have hm : w * ((normSq (u*v-1):ℝ):ℂ) = (u+v+(t:ℂ))*conj (u*v-1) := by
    rw [← Complex.mul_conj, ← hid]
    ring
  have hi : ((u+v+(t:ℂ))*conj (u*v-1)).im =
      -((normSq u+1+t*u.re)*v.im + (normSq v+1+t*v.re)*u.im) := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_im,
      Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_im,Complex.one_re,Complex.normSq_apply]
    ring
  have him := congrArg Complex.im hm
  rw [hi, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,zero_add] at him
  have h₀ := mul_nonneg hw.le (normSq_nonneg (u*v-1))
  have h₁ := mul_pos (positive_cofactor u ht) hv
  have h₂ := mul_pos (positive_cofactor v ht) hu
  linarith

def shifted (x v d : ℝ) (z : ℂ) : ℂ := z + (d:ℂ) * ((x:ℂ)+(v:ℂ)*z)

def polynomialLine (x v a b d : ℝ) (z : ℂ) : ℂ :=
  triple (shifted x v a z) (shifted x v b z) (shifted x v d z)

theorem shifted_upper {c v d : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (hd : |d| < c) (x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (shifted x v d z).im := by
  have hdv : |d*v| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hd.le (abs_nonneg v)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hv)
  have h₀ : 0 < 1 + d*v := by linarith [(abs_lt.mp hdv).1]
  have he : (shifted x v d z).im = (1+d*v)*z.im := by
    simp [shifted,Complex.mul_im] <;> ring
  rw [he]
  exact mul_pos h₀ hz

theorem polynomial_avoids {c v a b d : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (ha : |a| < c) (hb : |b| < c) (hd : |d| < c)
    (x : ℝ) {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    polynomialLine x v a b d z ≠ (t:ℂ) :=
  triple_avoids (shifted_upper hc hv ha x hz) (shifted_upper hc hv hb x hz)
    (shifted_upper hc hv hd x hz) ht

theorem polynomial_real (x v a b d t : ℝ) :
    polynomialLine x v a b d (t:ℂ) = (Poles.poly a b d (shear v (x,t)):ℂ) := by
  change triple (shifted x v a t) (shifted x v b t) (shifted x v d t) =
    (cubic (t+a*(v*t+x)) (t+b*(v*t+x)) (t+d*(v*t+x)) : ℂ)
  unfold triple shifted cubic
  push_cast
  ring

def transform (g : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ t in (-1:ℝ)..1, (g t : ℂ) * (w-(t:ℂ))⁻¹

/-- Differentiate under the integral off the compact pole interval. -/
theorem transform_holomorphic {g : ℝ → ℝ} (hg : Continuous g) {w : ℂ}
    (hw : ∀ t ∈ Icc (-1:ℝ) 1, w ≠ (t:ℂ)) :
    DifferentiableAt ℂ (transform g) w := by
  let J := Icc (-1:ℝ) 1
  let E := (fun t : ℝ => (t:ℂ)) '' J
  have hE : IsClosed E := (isCompact_Icc.image continuous_ofReal).isClosed
  have hw' : w ∈ Eᶜ := by
    rintro ⟨t,ht,he⟩
    exact hw t ht he.symm
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hE.isOpen_compl.mem_nhds hw')
  let B := closedBall w r
  have hm : B ∈ 𝓝 w := closedBall_mem_nhds _ hr
  have hw₀ : w ∈ B := mem_of_mem_nhds hm
  have hn (u : ℂ) (hu : u ∈ B) (t : ℝ) (ht : t ∈ J) : u-(t:ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun he => hsub hu ⟨t,ht,he.symm⟩
  let F := fun (u : ℂ) (t : ℝ) => (g t : ℂ)*(u-(t:ℂ))⁻¹
  let G := fun (u : ℂ) (t : ℝ) => (g t : ℂ)*(-1 / (u-(t:ℂ))^2)
  have hF (u : ℂ) (hu : u ∈ B) : ContinuousOn (F u) J := by
    unfold F
    exact (continuous_ofReal.comp hg).continuousOn.mul
      ((continuous_const.sub continuous_ofReal).continuousOn.inv₀ (fun t ht => hn u hu t ht))
  have hG : ContinuousOn (fun p : ℂ × ℝ => G p.1 p.2) (B ×ˢ J) := by
    unfold G
    exact (continuous_ofReal.comp (hg.comp continuous_snd)).continuousOn.mul
      (continuousOn_const.div ((continuous_fst.sub
        (continuous_ofReal.comp continuous_snd)).pow 2).continuousOn
        (fun p hp => pow_ne_zero 2 (hn p.1 hp.1 p.2 hp.2)))
  have hG₀ : ContinuousOn (G w) J :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hw₀,ht⟩)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall w r).prod
    (isCompact_Icc : IsCompact J)).exists_bound_of_continuousOn hG
  have hu : [[(-1:ℝ),1]] = J := uIcc_of_le (by norm_num)
  have hv : Ι (-1:ℝ) 1 ⊆ J := by
    rw [uIoc_of_le (by norm_num)]
    exact Ioc_subset_Icc_self
  have hf : HasDerivAt (transform g) (∫ t in (-1:ℝ)..1, G w t) w := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (x₀ := w) (s := B)
      (bound := fun _ => M) (μ := volume) (a := -1) (b := 1) hm ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_).2
    · filter_upwards [hm] with u hu'
      exact ((hF u hu').mono hv).aestronglyMeasurable measurableSet_uIoc
    · exact ContinuousOn.intervalIntegrable (by rw [hu]; exact hF w hw₀)
    · exact (hG₀.mono hv).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards with t
      intro ht u hu'
      exact hM (u,t) ⟨hu',hv ht⟩
    · filter_upwards with t
      intro ht u hu'
      have h := ((hasDerivAt_id' u).sub_const (t:ℂ)).inv (hn u hu' t (hv ht))
      exact h.const_mul (g t : ℂ)
  exact hf.differentiableAt

def jet (l : ℕ) := iteratedDeriv l (Poles.bump : ℝ → ℝ)
def branch (l : ℕ) (x v a b d : ℝ) (z : ℂ) :=
  transform (jet l) (polynomialLine x v a b d z)

theorem jet_continuous (l : ℕ) : Continuous (jet l) := by
  have h : ContDiff ℝ l (Poles.bump : ℝ → ℝ) := by
    rw [← WithTop.coe_natCast]
    exact Poles.bump.contDiff
  exact h.continuous_iteratedDeriv' l

theorem branch_holomorphic {c v a b d : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (ha : |a| < c) (hb : |b| < c) (hd : |d| < c) (l : ℕ) (x : ℝ) :
    DifferentiableOn ℂ (branch l x v a b d) interiorUpper := by
  have hp : Differentiable ℂ (polynomialLine x v a b d) := by
    unfold polynomialLine triple shifted
    fun_prop
  intro z hz
  have hh := transform_holomorphic (jet_continuous l) (w := polynomialLine x v a b d z)
    (fun _ ht => polynomial_avoids hc hv ha hb hd x hz ht)
  exact (hh.comp z (hp z)).differentiableWithinAt

/-- The real-axis values are prescribed. Continuity at them must be proved separately. -/
def extension (c : ℝ) (l : ℕ) (x v : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then branch l x v (-c/2) 0 (c/2) z * branch l x v (c/4) (c/3) (3*c/4) z
  else Poles.candidate c l (shear v (x,z.re))

theorem extension_real (c : ℝ) (l : ℕ) (x v t : ℝ) :
    extension c l x v (t:ℂ) = Poles.candidate c l (shear v (x,t)) := by
  simp [extension]

theorem extension_holomorphic {c v : ℝ} (hc : 0 < c) (hv : |v| < 1/c)
    (l : ℕ) (x : ℝ) : DifferentiableOn ℂ (extension c l x v) interiorUpper := by
  have h₁ := branch_holomorphic hc hv (a := -c/2) (b := 0) (d := c/2)
    (by rw [abs_lt]; constructor <;> linarith) (by rwa [abs_zero])
    (by rw [abs_lt]; constructor <;> linarith) l x
  have h₂ := branch_holomorphic hc hv (a := c/4) (b := c/3) (d := 3*c/4)
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) l x
  exact (h₁.mul h₂).congr (fun z hz => if_pos (show 0 < z.im from hz))

#print axioms positive_cofactor
#print axioms triple_avoids
#print axioms shifted_upper
#print axioms polynomial_avoids
#print axioms polynomial_real
#print axioms transform_holomorphic
#print axioms jet_continuous
#print axioms branch_holomorphic
#print axioms extension_real
#print axioms extension_holomorphic
end Helmholtz.Concentration.Lines
end

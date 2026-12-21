import InxSample
import InxFamily

/-!
Paper 2044–2046. Fractional Sobolev norms are the actual Fourier
integrals with the factor 1/(2π) in two dimensions. A two-coordinate
integer Plancherel identity is the only analytic input here. It is
stated on all compactly supported smooth functions, independently of
the medium, the angular construction and the exponent s.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration Helmholtz.Optimality.AngularParity.Disk.Wide

def powerDensity (f : Plane → ℝ) (ξ : Plane) :=
  ‖hat (fun z ↦ (f z:ℂ)) ξ‖^2

def sobolevDensity (s : ℝ) (f : Plane → ℝ) (ξ : Plane) :=
  (1+‖ξ‖^2)^s * powerDensity f ξ

def sobolevNorm (s : ℝ) (f : Plane → ℝ) :=
  Real.sqrt (∫ ξ : Plane, sobolevDensity s f ξ)

def axisVector (i : Fin 2) : Plane :=
  !₂[if i=0 then (1:ℝ) else 0,if i=1 then (1:ℝ) else 0]

theorem axis_norm (i : Fin 2) : ‖axisVector i‖ = 1 := by
  have h : ‖axisVector i‖^2 = 1 := by
    rw [norm_formula]
    fin_cases i <;> norm_num [axisVector]
  nlinarith [norm_nonneg (axisVector i)]

def momentDensity (f : Plane → ℝ) (j : ℕ) (i : Fin 2) (ξ : Plane) :=
  ((ξ i)^2)^j * powerDensity f ξ

def pureDerivative (f : Plane → ℝ) (j : ℕ) (i : Fin 2) (z : Plane) :=
  iteratedFDeriv ℝ j f z (fun _ ↦ axisVector i)

/-- Classical derivative Fourier formula and Plancherel, with both
integrability assertions explicit. At j=0 the formula is ordinary
unitary Plancherel. The derivative vanishes off the closed support. -/
def AxisPlancherel : Prop :=
  ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → (∀ z, 1 ≤ ‖z‖ → f z = 0) →
  ∀ j : ℕ, ∀ i : Fin 2,
    Integrable (momentDensity f j i) ∧
    Integrable (fun z ↦ ‖pureDerivative f j i z‖^2) unitDisk ∧
    (∫ ξ : Plane, momentDensity f j i ξ) =
      ∫ z, ‖pureDerivative f j i z‖^2 ∂unitDisk

theorem derivative_size (f : Plane → ℝ) (j : ℕ) (i : Fin 2) (z : Plane) :
    ‖pureDerivative f j i z‖ ≤ ‖iteratedFDeriv ℝ j f z‖ := by
  simpa only [pureDerivative,axis_norm,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ j f z).le_opNorm (fun _ ↦ axisVector i)

theorem moment_limit (hp : AxisPlancherel) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hz : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (j : ℕ) (i : Fin 2) {A : ℝ}
    (ha : ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) :
    Integrable (momentDensity f j i) ∧
    (∫ ξ : Plane, momentDensity f j i ξ) ≤ area unitDisk * A^2 := by
  obtain ⟨hi,hd,he⟩ := hp f hf hz j i
  refine ⟨hi,he.le.trans ?_⟩
  calc
    _ ≤ ∫ _ : Plane, A^2 ∂unitDisk := by
      refine integral_mono hd (integrable_const _) ?_
      intro z
      exact pow_le_pow_left₀ (norm_nonneg _) ((derivative_size f j i z).trans (ha z)) _
    _ = _ := by rw [integral_const,smul_eq_mul]; rfl

def upScale (N s : ℝ) := N^(2*s)
def downScale (N s : ℝ) (r : ℕ) := N^(2*(s-r))

theorem power_split {N x s : ℝ} (hN : 1 ≤ N) (hx : N^2 ≤ x)
    {r : ℕ} (hs : s ≤ (r:ℝ)) :
    x^s ≤ downScale N s r * x^r := by
  have hp := zero_lt_one.trans_le hN
  have hx' := (pow_pos hp 2).trans_le hx
  have he := Real.rpow_le_rpow_of_nonpos (pow_pos hp 2) hx (sub_nonpos.mpr hs)
  have hn : (N^2)^((s-r):ℝ) = downScale N s r := by
    rw [downScale,← Real.rpow_natCast N 2,← Real.rpow_mul hp.le]
    norm_num
  rw [hn] at he
  calc
    _ = x^((s-r):ℝ) * x^r := by
      rw [← Real.rpow_natCast x r,← Real.rpow_add hx',sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

theorem sobolev_split {N s x y : ℝ} (hN : 1 ≤ N) (hs : 0 ≤ s)
    {r : ℕ} (hr : s ≤ (r:ℝ)) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+x+y)^s ≤ (3:ℝ)^r *
      (upScale N s + downScale N s r*x^r + downScale N s r*y^r) := by
  let z := max (N^2) (max x y)
  have hp := zero_lt_one.trans_le hN
  have h₀ : 1 ≤ N^2 := one_le_pow₀ hN
  have hn : N^2 ≤ z := le_max_left _ _
  have h₁ : x ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : y ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have hz : 0 ≤ z := hx.trans h₁
  have hu : 0 ≤ upScale N s := by unfold upScale; positivity
  have hd : 0 ≤ downScale N s r := by unfold downScale; positivity
  calc
    _ ≤ (3*z)^s := Real.rpow_le_rpow (by positivity) (by linarith) hs
    _ = (3:ℝ)^s * z^s := Real.mul_rpow (by norm_num) hz
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [← Real.rpow_natCast (3:ℝ) r]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      · rcases le_total (max x y) (N^2) with h|h
        · have he : z = N^2 := max_eq_left h
          have hw : z^s = upScale N s := by
            rw [he,upScale,← Real.rpow_natCast N 2,← Real.rpow_mul hp.le]
            norm_num
          rw [hw]
          exact (le_add_of_nonneg_right (by positivity)).trans
            (le_add_of_nonneg_right (by positivity))
        · have he : z = max x y := max_eq_right h
          rw [he]
          refine (power_split hN h hr).trans ?_
          rcases le_total y x with hxy|hxy
          · rw [max_eq_left hxy]
            exact (le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right (by positivity))
          · rw [max_eq_right hxy]
            exact le_add_of_nonneg_left (by positivity)


def scaledMoment (N s : ℝ) (f : Plane → ℝ) (j : ℕ) (i : Fin 2) (ξ : Plane) :=
  downScale N s j * momentDensity f j i ξ

theorem scaled_moment (hp : AxisPlancherel) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hz : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    {N s A : ℝ} (hN : 1 ≤ N) (j : ℕ) (i : Fin 2)
    (ha : ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A * N^((j:ℝ)-s)) :
    Integrable (scaledMoment N s f j i) ∧
    (∫ ξ : Plane, scaledMoment N s f j i ξ) ≤ area unitDisk * A^2 := by
  have hpN := zero_lt_one.trans_le hN
  obtain ⟨hi,he⟩ := moment_limit hp hf hz j i ha
  have hd : 0 ≤ downScale N s j := by unfold downScale; positivity
  have hw : downScale N s j * (N^((j:ℝ)-s))^2 = 1 := by
    rw [downScale,← Real.rpow_natCast (N^((j:ℝ)-s)) 2,
      ← Real.rpow_mul (by positivity),← Real.rpow_add hpN]
    push_cast
    rw [show 2*(s-(j:ℝ))+((j:ℝ)-s)*2 = 0 by ring,Real.rpow_zero]
  refine ⟨hi.const_mul (downScale N s j),?_⟩
  unfold scaledMoment
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he hd).trans_eq ?_
  calc
    _ = (area unitDisk * A^2) * (downScale N s j * (N^((j:ℝ)-s))^2) := by ring
    _ = _ := by rw [hw,mul_one]

theorem density_dominated (f : Plane → ℝ) {s N : ℝ}
    (hN : 1 ≤ N) (hs : 0 ≤ s) {r : ℕ} (hr : s ≤ (r:ℝ)) (ξ : Plane) :
    ‖sobolevDensity s f ξ‖ ≤ (3:ℝ)^r *
      (scaledMoment N s f 0 0 ξ + scaledMoment N s f r 0 ξ + scaledMoment N s f r 1 ξ) := by
  have ha : 0 ≤ powerDensity f ξ := sq_nonneg _
  have h := mul_le_mul_of_nonneg_right
    (sobolev_split hN hs hr (sq_nonneg (ξ 0)) (sq_nonneg (ξ 1))) ha
  rw [sobolevDensity,Real.norm_of_nonneg (by positivity),norm_formula,← add_assoc]
  simpa only [scaledMoment,momentDensity,downScale,upScale,Nat.cast_zero,sub_zero,
    pow_zero,one_mul,mul_assoc,add_mul] using h

def sobolevCost (r : ℕ) := Real.sqrt ((3:ℝ)^r * (3*area unitDisk))

theorem weighted_prior (hp : AxisPlancherel) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hz : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    {N s A : ℝ} (hN : 1 ≤ N) (hs : 0 ≤ s) {r : ℕ} (hr : s ≤ (r:ℝ))
    (ha : 0 ≤ A) (hb : ∀ j : ℕ, j ≤ r → ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A*N^((j:ℝ)-s)) :
    Integrable (sobolevDensity s f) ∧ sobolevNorm s f ≤ sobolevCost r * A := by
  obtain ⟨hi,h₀⟩ := scaled_moment hp hf hz hN 0 0 (hb 0 (Nat.zero_le _))
  obtain ⟨hj,h₁⟩ := scaled_moment hp hf hz hN r 0 (hb r le_rfl)
  obtain ⟨hk,h₂⟩ := scaled_moment hp hf hz hN r 1 (hb r le_rfl)
  have hd : AEStronglyMeasurable (powerDensity f) volume := by
    have he : momentDensity f 0 0 = powerDensity f := by
      funext ξ
      simp [momentDensity]
    rw [← he]
    exact (hp f hf hz 0 0).1.aestronglyMeasurable
  have hw : Continuous (fun ξ : Plane ↦ (1+‖ξ‖^2)^s) := by fun_prop
  have hg : AEStronglyMeasurable (sobolevDensity s f) volume :=
    hw.aestronglyMeasurable.mul hd
  have hsum := ((hi.add hj).add hk).const_mul ((3:ℝ)^r)
  have hdom := density_dominated f hN hs hr
  have hI := hsum.mono' hg (Filter.Eventually.of_forall hdom)
  refine ⟨hI,?_⟩
  have he : (∫ ξ : Plane, sobolevDensity s f ξ) ≤ (3:ℝ)^r * (3*area unitDisk) * A^2 := by
    refine (integral_mono hI hsum (fun ξ ↦ (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs,Pi.add_apply] using! hdom ξ))).trans ?_
    rw [integral_const_mul,integral_add' (hi.add hj) hk,integral_add' hi hj,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  unfold sobolevNorm sobolevCost
  have hau : 0 ≤ area unitDisk := ENNReal.toReal_nonneg
  exact (Real.sqrt_le_sqrt he).trans_eq (by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq ha])

#print axioms axis_norm
#print axioms derivative_size
#print axioms moment_limit
#print axioms power_split
#print axioms sobolev_split
#print axioms scaled_moment
#print axioms density_dominated
#print axioms weighted_prior

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end

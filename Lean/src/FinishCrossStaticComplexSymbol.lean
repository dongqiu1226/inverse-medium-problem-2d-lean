import FinishDComplex
import FinishAShort

/-! main.tex 952–1028, class C.
Lemma 4.4 for complex cutoffs. The output pair is bilinear.
The input pair is conjugate bilinear. We use the same real and
imaginary pieces and the same four-slot sum as in Lemma 4.6. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
open MeasureTheory Set Filter
open scoped ContDiff Topology Real
open Helmholtz.Data (Plane)
open Helmholtz.ShortSymbol
open Helmholtz.Nontrapping.ShellGain.Measured
open Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open Helmholtz.P1S4Actual (Pure)
set_option maxHeartbeats 1600000

variable {B J : CSymbol} {m n : Plane → ℝ} {χ : ℝ → ℝ}

def outputs {V : Type*} [Sub V] [SMul ℂ V] (U : Bool → Bool → V) : V :=
  splice (-Complex.I) (splice (-Complex.I) (U false false) (U false true))
    (splice (-Complex.I) (U true false) (U true true))

def lift (a : Symbol) : CSymbol := fun x ξ => (a x ξ : ℂ)

def component (m n : Plane → ℝ) (B J : CSymbol) (χ : ℝ → ℝ) (i j : Bool) :=
  principal m n (part B i) (part J j) χ

def symbol (m n : Plane → ℝ) (B J : CSymbol) (χ : ℝ → ℝ) : CSymbol :=
  outputs fun i j => lift (component m n B J χ i j)

def integrand (m n : Plane → ℝ) (B J : CSymbol) (χ : ℝ → ℝ) (x ζ ξ : Plane) :=
  B x ξ * J x (ζ-ξ) * (χ (energy m x ξ):ℂ) * (χ (energy n x (ζ-ξ)):ℂ) /
    (jac m n x ζ ξ:ℂ)

def Coarea (m n : Plane → ℝ) (B J : CSymbol) (χ : ℝ → ℝ) :=
  (∃ c : ℝ, 0 < c ∧ ∀ x ζ, ∀ ξ ∈ common m n x ζ,
    B x ξ ≠ 0 → J x (ζ-ξ) ≠ 0 → c ≤ jac m n x ζ ξ) ∧
  ∀ x ζ,
    IntegrableOn (integrand m n B J χ x ζ) (common m n x ζ) (Measure.hausdorffMeasure 1) ∧
    symbol m n B J χ x ζ = ((((2*π)^2)⁻¹ : ℝ):ℂ) *
      ∫ ξ in common m n x ζ, integrand m n B J χ x ζ ξ ∂(Measure.hausdorffMeasure 1)

theorem pure_component (hb : CPure B) (i : Bool) : Pure (part B i) := by
  cases i
  · exact hb.rePart
  exact hb.imPart

theorem choose_component {x ξ : Plane} (h : B x ξ ≠ 0) :
    ∃ i, part B i x ξ ≠ 0 := by
  by_contra! hn
  exact h (Complex.ext (hn false) (hn true))

theorem integrate {μ : Measure Plane} {a : Bool → Bool → Plane → ℂ}
    (hu : ∀ i j, Integrable (a i j) μ) :
    Integrable (outputs a) μ ∧
    (∫ ξ, outputs a ξ ∂μ) = outputs (fun i j => ∫ ξ, a i j ξ ∂μ) := by
  have h {u v : Plane → ℂ} (p : Integrable u μ) (q : Integrable v μ) :
      Integrable (splice (-Complex.I) u v) μ ∧
      (∫ ξ, splice (-Complex.I) u v ξ ∂μ) =
        splice (-Complex.I) (∫ ξ, u ξ ∂μ) (∫ ξ, v ξ ∂μ) := by
    refine ⟨p.sub (q.const_mul _),?_⟩
    simp only [splice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,integral_sub p (q.const_mul _),
      integral_const_mul]
  have x := h (hu false false) (hu false true)
  have y := h (hu true false) (hu true true)
  obtain ⟨hi,he⟩ := h x.1 y.1
  rw [x.2,y.2] at he
  exact ⟨hi,he⟩

theorem integrate_density (x ζ : Plane) :
    integrand m n B J χ x ζ = outputs (fun i j ξ =>
      (Helmholtz.ShortSymbol.density m n (part B i) (part J j) χ x ζ ξ:ℂ)) := by
  funext ξ
  simp only [integrand,outputs,splice,Pi.sub_apply,Pi.smul_apply,Helmholtz.ShortSymbol.density,part,rePart,imPart,
    smul_eq_mul,Complex.ofReal_div,Complex.ofReal_mul]
  conv_lhs =>
    rw [← Complex.re_add_im (B x ξ),← Complex.re_add_im (J x (ζ-ξ))]
  ring

theorem four_min (c : Bool → Bool → ℝ) (i j : Bool) :
    min (min (c false false) (c false true)) (min (c true false) (c true true)) ≤ c i j := by
  cases i <;> cases j
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem coarea (h : ∀ i j, RegularLevel m n (part B i) (part J j) χ) :
    Coarea m n B J χ := by
  choose c hc hlow using fun i j => (h i j).1
  refine ⟨⟨min (min (c false false) (c false true)) (min (c true false) (c true true)),
    lt_min (lt_min (hc _ _) (hc _ _)) (lt_min (hc _ _) (hc _ _)),?_⟩,?_⟩
  · intro x ζ ξ hx hb hj
    obtain ⟨i,hi⟩ := choose_component hb
    obtain ⟨j,hj⟩ := choose_component hj
    exact (four_min c i j).trans (hlow i j x ζ ξ hx hi hj)
  intro x ζ
  let μ := (Measure.hausdorffMeasure 1).restrict (common m n x ζ)
  let d := fun i j ξ => (Helmholtz.ShortSymbol.density m n (part B i) (part J j) χ x ζ ξ : ℂ)
  have hi : ∀ i j, Integrable (d i j) μ :=
    fun i j => (show Integrable (Helmholtz.ShortSymbol.density m n (part B i) (part J j) χ x ζ) μ from
      (h i j).2 _ _).ofReal
  obtain ⟨hu,he⟩ := integrate hi
  rw [integrate_density]
  refine ⟨hu,?_⟩
  rw [he]
  simp only [symbol,component,lift,outputs,splice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Helmholtz.ShortSymbol.principal,d,μ,integral_complex_ofReal,Complex.ofReal_mul]
  ring

variable {u v : ℝ → Symbol}

/-- Real and imaginary coordinates retain the same full momentum
orders and one further spatial derivative. -/
theorem jet_sum (hu : UniformDerivatives u) (hv : UniformDerivatives v) :
    UniformDerivatives (fun h => u h + v h) := by
  intro j
  obtain ⟨C,hC,h₁⟩ := hu j
  obtain ⟨D,hD,h₂⟩ := hv j
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h₁,h₂] with h a b x ζ
  have he (y : Plane) : iteratedFDeriv ℝ j ((u h+v h) y) ζ =
      iteratedFDeriv ℝ j (u h y) ζ + iteratedFDeriv ℝ j (v h y) ζ :=
    iteratedFDeriv_add_apply ((a y ζ).1.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)) ((b y ζ).1.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top))
  refine ⟨(a x ζ).1.add (b x ζ).1,?_,?_,?_⟩
  · simp_rw [he]
    exact (a x ζ).2.1.add (b x ζ).2.1
  · rw [he]
    exact (norm_add_le _ _).trans (add_le_add (a x ζ).2.2.1 (b x ζ).2.2.1)
  simp_rw [he]
  rw [fderiv_fun_add (a x ζ).2.1 (b x ζ).2.1]
  exact (norm_add_le (fderiv ℝ (fun y => iteratedFDeriv ℝ j (u h y) ζ) x)
    (fderiv ℝ (fun y => iteratedFDeriv ℝ j (v h y) ζ) x)).trans
      (add_le_add (a x ζ).2.2.2 (b x ζ).2.2.2)

theorem jet_difference (hu : UniformDerivatives u) (hv : UniformDerivatives v) :
    UniformDerivatives (fun h => u h - v h) := by
  intro j
  obtain ⟨C,hC,h₁⟩ := hu j
  obtain ⟨D,hD,h₂⟩ := hv j
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h₁,h₂] with h a b x ζ
  have he (y : Plane) : iteratedFDeriv ℝ j ((u h-v h) y) ζ =
      iteratedFDeriv ℝ j (u h y) ζ - iteratedFDeriv ℝ j (v h y) ζ :=
    iteratedFDeriv_sub_apply ((a y ζ).1.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)) ((b y ζ).1.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top))
  refine ⟨(a x ζ).1.sub (b x ζ).1,?_,?_,?_⟩
  · simp_rw [he]
    exact (a x ζ).2.1.sub (b x ζ).2.1
  · rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (a x ζ).2.2.1 (b x ζ).2.2.1)
  simp_rw [he]
  rw [fderiv_fun_sub (a x ζ).2.1 (b x ζ).2.1]
  exact (norm_sub_le (fderiv ℝ (fun y => iteratedFDeriv ℝ j (u h y) ζ) x)
    (fderiv ℝ (fun y => iteratedFDeriv ℝ j (v h y) ζ) x)).trans
      (add_le_add (a x ζ).2.2.2 (b x ζ).2.2.2)

theorem coordinates {p : ℝ → Bool → Bool → Symbol}
    (hp : ∀ i j, UniformDerivatives (fun h => p h i j)) :
    ∀ i, UniformDerivatives (fun h => part (outputs fun r s => lift (p h r s)) i) := by
  intro i
  cases i
  · have he : (fun h => part (outputs fun r s => lift (p h r s)) false) =
        fun h => p h false false - p h true true := by
      funext h x ξ
      simp [part,rePart,outputs,splice,lift,Complex.mul_re,Complex.mul_im] <;> ring
    rw [he]
    exact jet_difference (hp _ _) (hp _ _)
  have he : (fun h => part (outputs fun r s => lift (p h r s)) true) =
      fun h => p h false true + p h true false := by
    funext h x ξ
    simp [part,imPart,outputs,splice,lift,Complex.mul_im,Complex.mul_re] <;> ring
  rw [he]
  exact jet_sum (hp _ _) (hp _ _)

#print axioms pure_component
#print axioms choose_component
#print axioms integrate
#print axioms integrate_density
#print axioms four_min
#print axioms coarea
#print axioms jet_sum
#print axioms jet_difference
#print axioms coordinates
end Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
end

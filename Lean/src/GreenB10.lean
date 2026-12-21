import AlignedB9
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.P1S5Polar (Joint)
open Incoming.Boundary Defect Defect.Cone
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Set Metric MeasureTheory
open scoped Real ContDiff
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The real transport correction is in quadrature with the leading term. -/
theorem corrected_power (k t a b : ℝ) :
    ‖wkb k t a b‖^2 = a^2 + (b/k)^2 := by
  have eq : (b:ℂ)/(Complex.I*(k:ℂ)) = -Complex.I * ((b/k:ℝ):ℂ) := by
    rw [Complex.ofReal_div,div_eq_mul_inv,mul_inv_rev,Complex.inv_I,div_eq_mul_inv]
    ring
  rw [wkb,norm_mul,wave_norm,one_mul,eq,Complex.sq_norm,Complex.normSq_apply]
  simp <;> ring

variable {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ}
  {d : Collar hs γ} {o : Observation} {C B : ℝ}

/-- One real jet family and the actual Green remainder on both observation
sets. In particular subtraction of the remainder leaves a nonvanishing
corrected signal, even at the lower endpoint k = 1. -/
def GreenExpansion (d : Collar hs γ) (o : Observation) (C B : ℝ) : Prop :=
  let s := reference d
  ∃ (φ a b : ↥S → Joint → ℝ) (c : ℝ), 0 < c ∧
    Jets 5 0 (ball 0 (layout d).R) φ ∧ Jets 3 0 (ball 0 (layout d).R) a ∧
    Jets 1 0 (ball 0 (layout d).R) b ∧
    ∀ i : S, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B i.val k ∧
      ∀ x t, ObservationPair d x t →
        let y := pole s t
        let z := (y,x)
        let U := (Real.sqrt k:ℂ)*o.green i.val k x y
        let R := exactRemainder s o i.val k x t
        φ i z = OpticalVariation.distance s.b x y i.val.n ∧
        c ≤ a i z ∧ a i z = (Real.sqrt (8*π*s.j i.val y x))⁻¹ ∧
        b i z = s.correct i.val x t ∧
        U = wkb k (φ i z) (a i z) (b i z) + R ∧
        ‖U - R‖^2 = (a i z)^2 + (b i z/k)^2 ∧
        c ≤ ‖U - R‖ ∧
        ‖U - R‖ - a i z ≤ (b i z/k)^2 / (2*c)

theorem RealCoefficients.expansion (hc : RealCoefficients d)
    (hr : ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k) :
    GreenExpansion d o C B := by
  obtain ⟨φ,a,b,c,hc,hφ,ha,hb,h⟩ := hc
  refine ⟨φ,a,b,c,hc,hφ,ha,hb,?_⟩
  intro i k hk
  have rem := hr _ i.property k hk
  refine ⟨rem,?_⟩
  intro x t hp
  let s := reference d
  let z := (pole s t,x)
  obtain ⟨ht,hl,he,hs',_⟩ := h i x t hp
  refine ⟨ht,hl,he,hs',?_⟩
  have eq : (Real.sqrt k:ℂ)*o.green i.val k x (pole s t) =
      wkb k (φ i z) (a i z) (b i z) + exactRemainder s o i.val k x t := by
    unfold z
    rw [ht,he,hs']
    exact rem.1 x t hp
  refine ⟨eq,?_⟩
  rw [eq,add_sub_cancel_right]
  have e := corrected_power k (φ i z) (a i z) (b i z)
  let W := ‖wkb k (φ i z) (a i z) (b i z)‖
  have ha' : c ≤ a i z := hl
  have pos : a i z ≤ W := by
    have hn : 0 ≤ W := norm_nonneg _
    change W^2 = _ at e
    nlinarith [sq_nonneg (b i z/k)]
  refine ⟨e,ha'.trans pos,?_⟩
  change W - a i z ≤ (b i z/k)^2 / (2*c)
  apply (le_div_iff₀ (by positivity : 0 < 2*c)).mpr
  change W^2 = _ at e
  nlinarith [mul_nonneg (sub_nonneg.mpr pos) (show 0 ≤ W + a i z - 2*c by linarith)]

#print axioms RealCoefficients.expansion
end Helmholtz.Simple.Upper.Uniform
end

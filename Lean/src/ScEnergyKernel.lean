import ScRapidKernel

/-!
Lemma 4.2, lines 815 and 893–896. Factor the actual localized
spectral multiplier through the dual Fourier weights using a
one-sided positive-order Sobolev estimate on a bounded energy
band. No interpolation or kernel estimate is assumed here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


/-- Order 4(m+1), in angular frequency, with weight j^(-2). -/
def SobolevMass (m : ℕ) (h : ℝ) (u : Signal) (r : ℝ) : Prop :=
  ∃ v : Signal, ‖v‖ ≤ r ∧ ∀ᵐ ξ ∂(volume : Measure Plane),
    v ξ = ((((bessel h m ξ)^2)⁻¹ : ℝ) : ℂ) * physical u ξ

variable {m : ℕ} {h K D : ℝ} {J A C : Op}

theorem mass_preimage
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    {u : Signal} {r : ℝ} (hu : SobolevMass m h u r) :
    ∃ w : Signal, ‖w‖ ≤ r ∧ J (J w) = u := by
  obtain ⟨v,hv,he⟩ := hu
  obtain ⟨w,hw⟩ := physicalFrame.surjective v
  have h' : physical w = v := hw
  refine ⟨w,by rw [← physical.norm_map w,h']; exact hv,?_⟩
  apply physical.injective
  apply Lp.ext
  filter_upwards [hj (J w),hj w,he] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h',h₃]
  have hp : (bessel h m ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bessel_pos _ _ _).ne'
  push_cast
  field_simp

theorem bessel_injective
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J) :
    Function.Injective J := by
  intro u v he
  apply physical.injective
  apply Lp.ext
  filter_upwards [hj u,hj v] with ξ hu hv
  rw [he,hv] at hu
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (bessel_pos _ _ _).ne') hu).symm

theorem factor_mass
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hk : 0 ≤ K)
    (hs : ∀ u : Signal, SobolevMass m h (A u) (K*‖u‖)) :
    ∃ L : Op, ‖L‖ ≤ K ∧ ∀ u, J (J (L u)) = A u := by
  choose f hf he using fun x ↦ mass_preimage hj (hs x)
  have hinj := bessel_injective hj
  let L : Signal →ₗ[ℂ] Signal := {
    toFun := f
    map_add' := by
      intro u v
      apply hinj
      apply hinj
      simp only [map_add,he]
    map_smul' := by
      intro c u
      apply hinj
      apply hinj
      simp only [RingHom.id_apply,map_smul,he]
  }
  let T := L.mkContinuous K hf
  exact ⟨T,T.opNorm_le_bound hk hf,he⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ : ℝ} {P S : Op}

def EnergyRegular (Φ : Coordinates μ) (E : Ω → ℝ) (Λ h : ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∀ v : Signal, InBand Φ E Λ v → SobolevMass m h v (K*‖v‖)

def SobolevBound (A : Op) (m : ℕ) (h D : ℝ) : Prop :=
  ∀ v : Signal, ∀ r, SobolevMass m h v r → SobolevMass m h (A v) (D*r)

theorem factor_band (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hp : Mult Φ (energyMask E Λ) P) (hn : ‖P‖ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (he : EnergyRegular Φ E Λ h m K)
    (ha : SobolevBound A m h D) :
    ∃ L : Op, ‖L‖ ≤ D*K ∧ ∀ u, J (J (L u)) = A (P u) := by
  apply factor_mass (A := A.comp P) hj (by positivity)
  intro v
  obtain ⟨w,hw,hw'⟩ := ha _ _ (he _ (cut_in_band hp v))
  have hx : ‖P v‖ ≤ ‖v‖ := by simpa using energy_op_bound hn v
  exact ⟨w,hw.trans (by rw [mul_assoc]; gcongr),hw'⟩

theorem projected_multiplier {b : Ω → ℂ}
    (hp : Mult Φ (energyMask E Λ) P) (hs : Mult Φ b S)
    (hb : ∀ ξ, Λ < |E ξ| → b ξ = 0) (f : Signal) :
    P (S (P f)) = S f := by
  apply Φ.injective
  apply Lp.ext
  filter_upwards [hp (S (P f)),hs (P f),hp f,hs f] with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,energyMask]
  by_cases hξ : |E ξ| ≤ Λ
  · simp [hξ]
  · simp [hb ξ (lt_of_not_ge hξ)]


def tested (A S C : Op) := A.comp (S.comp (ContinuousLinearMap.adjoint C))

theorem adjoint_factor (hj : SymmetricMap J) (hp : SymmetricMap P)
    {R : Op} (hr : ∀ u, J (J (R u)) = C (P u)) (u : Signal) :
    ContinuousLinearMap.adjoint R (J (J u)) = P (ContinuousLinearMap.adjoint C u) := by
  apply inner_separates
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,← hj,← hj,hr,← hp,
    ContinuousLinearMap.adjoint_inner_right]

theorem factor_energy {b : Ω → ℂ} {F : ℝ}
    (hj : Mult physical (fun ξ ↦ (bessel h m ξ : ℂ)) J)
    (hp : Mult Φ (energyMask E Λ) P) (hn : ‖P‖ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (he : EnergyRegular Φ E Λ h m K)
    (ha : SobolevBound A m h D) (hc : SobolevBound C m h D)
    (hs : Mult Φ b S) (hb : ∀ ξ, Λ < |E ξ| → b ξ = 0) (hf : ‖S‖ ≤ F) :
    ∃ B : Op, ‖B‖ ≤ (D*K)^2*F ∧ sandwiched J B = tested A S C := by
  obtain ⟨L,hL,hl⟩ := factor_band hj hp hn hk hd he ha
  obtain ⟨R,hR,hr⟩ := factor_band hj hp hn hk hd he hc
  have hps := symmetric_multiplier hp (by
    intro ξ
    unfold energyMask
    split_ifs <;> simp)
  let B := L.comp (S.comp (ContinuousLinearMap.adjoint R))
  have haR : ‖ContinuousLinearMap.adjoint R‖ ≤ D*K := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hR
  refine ⟨B,(comp_bound hL (comp_bound hf haR)).trans_eq (by ring),?_⟩
  ext u : 1
  change J (J (L (S (ContinuousLinearMap.adjoint R (J (J u)))))) =
    A (S (ContinuousLinearMap.adjoint C u))
  rw [hl,adjoint_factor (bessel_symmetric hj) hps hr,projected_multiplier hp hs hb]

theorem tested_pointwise (inv : InverseL1 physicalFrame)
    (hh : 0 < h) {b : Ω → ℂ} {F : ℝ}
    (hp : Mult Φ (energyMask E Λ) P) (hn : ‖P‖ ≤ 1)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (he : EnergyRegular Φ E Λ h m K)
    (ha : SobolevBound A m h D) (hc : SobolevBound C m h D)
    (hs : Mult Φ b S) (hb : ∀ ξ, Λ < |E ξ| → b ξ = 0) (hf : ‖S‖ ≤ F) :
    ∃ W : Plane → Plane → ℂ,
      (∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane),
        Integrable (fun y ↦ W x y * f y) ∧ tested A S C f x = ∫ y, W x y * f y) ∧
      (∀ x y, ‖W x y‖ ≤ ((D*K)^2 * F * sourceCost 1^2) * (h⁻¹)^2) ∧
      ∀ M L : ℝ, 0 ≤ L → ‖tested A S C‖ ≤ L*h^(3*(M+2)) →
        ∀ x y, ‖W x y‖ ≤ (2*((D*K)^2*F)+L)*(sourceCost 1)^2*h^M := by
  obtain ⟨J,q,hJ,hj,hq,hW⟩ := regularized_kernel inv hh m
  obtain ⟨B,hB,heq⟩ := factor_energy hj hp hn hk hd he ha hc hs hb hf
  obtain ⟨hbasic,hrep⟩ := hW B
  rw [heq] at hrep
  refine ⟨weightedKernel J B q,hrep,?_,?_⟩
  · exact fun x y ↦ (hbasic x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (sq_nonneg _)) (sq_nonneg _))
  · intro M L hL hu
    rw [← heq] at hu
    exact lifted_kernel hh hj hJ hB hL hu hq

#print axioms mass_preimage
#print axioms bessel_injective
#print axioms factor_mass
#print axioms factor_band
#print axioms projected_multiplier
#print axioms adjoint_factor
#print axioms factor_energy
#print axioms tested_pointwise

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

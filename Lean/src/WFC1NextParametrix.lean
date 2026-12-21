import WFC1NextEgorov

/-! Construct both microlocal cutoffs on the same chart. The elliptic
input is the local parametrix identity for D+ν on its graph. No choice
of sets or final graph inequality occurs in that identity. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {k : ℕ → ℝ} {M : Model ℂ} {«λ₀» : ℝ} {D : Set ℂ}
    {Ψ : MicrolocalClass E}

structure ChartSymbols (M : Model ℂ) (D : Set ℂ) (k : ℕ → ℝ)
    (Ψ : MicrolocalClass E) : Prop where
  compact : ∀ Q, Ψ.admissible Q → IsCompact (Ψ.support Q)
  inside : ∀ Q, Ψ.admissible Q → Ψ.core Q ⊆ Ψ.support Q
  region : ∀ Q, Ψ.admissible Q → IsOpen (Ψ.core Q)
  bounded : ∀ Q, Ψ.admissible Q → Moderate (scale k) Q
  quantize : ∀ q : Slice ℂ, ContDiff ℝ ∞ q → HasCompactSupport q →
    tsupport q ⊆ phaseOpen M D →
    ∃ Q, Ψ.admissible Q ∧ Ψ.support Q ⊆ tsupport q ∧
      ∀ x, (∀ᶠ y in 𝓝 x, q y = 1) → x ∈ Ψ.core Q

theorem ChartSymbols.cut (a : ChartSymbols M D k Ψ) : CutoffLaws M D k Ψ := by
  refine ⟨a.inside,a.region,a.bounded,?_⟩
  intro K U hc ho hK hs
  obtain ⟨q,hq,hc',ht,he⟩ := plateau hc ho hK
  obtain ⟨Q,had,hsub,hcore⟩ := a.quantize q hq hc' (ht.trans hs)
  exact ⟨Q,had,fun x hx => hcore x (he x hx),hsub.trans ht⟩

def EllipticInverse (S : SphereChart E) («λ₀» : ℝ) (k : ℕ → ℝ)
    (Ψ : MicrolocalClass E) :=
  ∀ Q B, Ψ.admissible Q → Ψ.admissible B → Ψ.support Q ⊆ Ψ.core B →
    ∃ P R : Family E, Moderate (scale k) P ∧ Negligible (scale k) R ∧
      ∀ n x y, Graph S.D x y →
        Q n x = P n (B n (y + (parameter «λ₀» (k n):ℂ) • x)) + R n x

theorem elliptic (a : ChartSymbols M D k Ψ) (inv : EllipticInverse S «λ₀» k Ψ) :
    EllipticLaw S M D «λ₀» k Ψ := by
  intro U ho hu Q hQ hs
  obtain ⟨B,hB,hcore,hsub⟩ := a.cut.cutoff _ U (a.compact _ hQ) ho hs hu
  obtain ⟨P,R,hP,hR,he⟩ := inv Q B hQ hB hcore
  refine ⟨B,fun n => ‖P n‖,fun n => ‖R n‖,hB,hsub,?_,?_,?_⟩
  · simpa only [Moderate,norm_norm] using hP
  · intro d
    simpa only [Helmholtz.Instability.P1Flow.Small,norm_norm] using hR d
  · intro n x y hxy
    rw [he n x y hxy]
    exact (norm_add_le _ _).trans (add_le_add ((P n).le_opNorm _) ((R n).le_opNorm _))

/-- Functional calculus before restricting the spectral parameter to the
characteristic shell of the actual differential operator. -/
def FunctionalSymbol (S : SphereChart E) (M : Model ℂ) («λ₀» : ℝ) (k : ℕ → ℝ)
    (Ψ : MicrolocalClass E) :=
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∃ a : ℝ, 0 < a ∧ ∀ s ≤ a, χ s = 0) →
    ∀ C, SpectralAction S k χ C → ∀ J, Ψ.admissible J →
      Ψ.admissible (fun n => (J n).comp (C n)) ∧
      ∀ x ∈ Ψ.core J, (∀ᶠ z in 𝓝 x, χ (radialNorm M z / «λ₀») = 1) →
        x ∈ Ψ.core (fun n => (J n).comp (C n))

theorem functional (bg : M.Background) (h : FunctionalSymbol S M «λ₀» k Ψ) :
    FunctionalLaw S M «λ₀» k Ψ := by
  rintro C ⟨χ,hs,hc,hz,hχ,hC⟩ J hJ
  obtain ⟨ha,hcore⟩ := h χ hs hc hz C hC J hJ
  refine ⟨ha,?_⟩
  intro x hx hchar
  apply hcore x hx
  have ht : Tendsto (fun z => radialNorm M z / «λ₀») (𝓝 x) (𝓝 «λ₀»⁻¹) := by
    simpa only [ContinuousAt,radial_char bg hchar,one_div] using
      ((radial_cont bg).div_const «λ₀»).continuousAt (x:=x)
  exact ht.eventually hχ

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end

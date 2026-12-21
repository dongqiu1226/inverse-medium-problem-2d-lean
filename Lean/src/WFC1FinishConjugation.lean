import WFC1NextRules

/-! main.tex 2399–2422. Split conjugation of one operator from the
negligible-composition argument for a second operator. First commute
the specified spectral multiplier, then pull back the microsupport of
the resulting product by the wave group. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
open Helmholtz.Optimality.AngularParity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {k : ℕ → ℝ} {M : Model ℂ} {«λ₀» : ℝ}
    {D : Set ℂ} {Ψ : MicrolocalClass E} {χ : ℝ → ℝ} {C : Family E}

theorem commute_wave (d : Resolution S) (hc : SpectralAction S k χ C)
    (n : ℕ) (s : ℝ) (v : E) : S.U s (C n v) = C n (S.U s v) := by
  have hh : (S.U s).comp (C n) = (C n).comp (S.U s) := by
    apply d.extend
    intro j x hx
    rw [comp_apply,comp_apply,hc n j x hx,(S.degrees.2 j x hx).2,map_smul,map_smul,
      (S.degrees.2 j x hx).2,hc n j x hx,smul_comm]
  exact congrArg (fun T : E →L[ℂ] E => T v) hh

def transported (S : SphereChart E) {T : ℝ} (σ : ℕ → Icc 0 T)
    (Q : Family E) : Family E :=
  fun n => (S.U (-(σ n).val)).comp ((Q n).comp (S.U (σ n).val))

def restricted (Q B : Family E) : Family E :=
  fun n => (Q n).comp (ContinuousLinearMap.id ℂ E - B n)

/-- Zworski, Ch. 11 and 14. The input to Egorov is an arbitrary
compact annular operator, with all its backward trajectories remaining
in the given open phase region throughout the compact time interval.
There is no half-turn, spectral cutoff, second operator or remainder
estimate for a particular detector in this hypothesis. -/
structure Conjugation (S : SphereChart E) (M : Model ℂ) («λ₀» : ℝ) (D : Set ℂ)
    (Ψ : MicrolocalClass E) : Prop where
  confined : ∀ Q, Ψ.admissible Q → Ψ.support Q ⊆ phaseOpen M D
  pull : ∀ (T : ℝ), 0 < T → ∀ Q, Ψ.admissible Q → ∀ V, IsOpen V → V ⊆ phaseOpen M D →
    (∀ x ∈ Ψ.support Q, Trace M «λ₀» T x V) →
    ∀ σ : ℕ → Icc 0 T, Ψ.admissible (transported S σ Q) ∧ Ψ.support (transported S σ Q) ⊆ V

/-- Zworski, Ch. 4, 8, 14. Microsupport of a product with a compact
spectral multiplier, and the zero-symbol case of composition to all orders. -/
structure SupportProducts (S : SphereChart E) (k : ℕ → ℝ) (Ψ : MicrolocalClass E) : Prop where
  contract : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∃ a : ℝ, 0 < a ∧ ∀ s ≤ a, χ s = 0) →
    ∀ C, SpectralAction S k χ C → ∀ Q, Ψ.admissible Q →
      Ψ.support (fun n => (Q n).comp (C n)) ⊆ Ψ.support Q
  separated : ∀ Q B, Ψ.admissible Q → Ψ.admissible B →
    Ψ.support Q ⊆ Ψ.core B → Negligible (scale k) (restricted Q B)

theorem transported_norm (d : Resolution S) (hc : SpectralAction S k χ C)
    {T : ℝ} (σ : ℕ → Icc 0 T) (J B : Family E) (n : ℕ) :
    let Q := fun m => (J m).comp (C m)
    ‖remainder S C J B n (σ n).val‖ =
      ‖restricted (transported S σ Q) B n‖ := by
  intro Q
  have he (v : E) :
      ‖restricted (transported S σ Q) B n v‖ = ‖remainder S C J B n (σ n).val v‖ := by
    simp only [restricted,transported,Q,remainder,comp_apply,d.unitary,commute_wave d hc]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [← he]
    exact ContinuousLinearMap.le_opNorm _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [he]
  exact ContinuousLinearMap.le_opNorm _ _

theorem off_relation (d : Resolution S) (a : ChartSymbols M D k Ψ)
    (op : FunctionalSymbol S M «λ₀» k Ψ) (prod : SupportProducts S k Ψ)
    (eg : Conjugation S M «λ₀» D Ψ) : OffRelation S M «λ₀» k Ψ := by
  rintro T ht C ⟨χ,hs,hc,hz,_,hc'⟩ J B hJ hB htrace σ
  have had := (op χ hs hc hz C hc' J hJ).1
  have hsub := prod.contract χ hs hc hz C hc' J hJ
  obtain ⟨hQ,hV⟩ := eg.pull T ht _ had _ (a.region _ hB)
    ((a.inside _ hB).trans (eg.confined _ hB)) (fun x hx => htrace x (hsub hx)) σ
  intro j
  obtain ⟨L,hL⟩ := prod.separated _ _ hQ hB hV j
  refine ⟨L,?_⟩
  filter_upwards [hL] with n hn
  rw [transported_norm d hc' σ J B n]
  exact hn

#print axioms off_relation
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end

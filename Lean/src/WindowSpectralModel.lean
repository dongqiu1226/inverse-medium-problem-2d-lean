import WindowStoneLimit
import WindowTimeCut

/-!
Section 4.2–4.3. Construct the spectral operators from a full
isometric spectral representation. All previous results remain
available for embeddings with invariant range. The surjectivity
hypothesis is used only for the full-space construction here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {k ε σ h Λ : ℝ}

theorem spectral_pointwise (Φ : Coordinates μ) (onto : Function.Surjective Φ) {m : Ω → ℂ}
    (hm : Measurable m) {D : ℝ} (hd : 0 ≤ D) (hb : ∀ ξ, ‖m ξ‖ ≤ D)
    (f : Signal) :
    ∃ v : Signal, ∀ᵐ ξ ∂μ, Φ v ξ = m ξ * Φ f ξ := by
  let z := fun ξ => m ξ * Φ f ξ
  have hi : MemLp z 2 μ := by
    apply (Lp.memLp ((D : ℂ) • Φ f)).mono
      (hm.aestronglyMeasurable.mul (Lp.memLp (Φ f)).aestronglyMeasurable)
    filter_upwards [Lp.coeFn_smul (D : ℂ) (Φ f)] with ξ hs
    change ‖m ξ * Φ f ξ‖ ≤ ‖((D : ℂ) • Φ f) ξ‖
    rw [hs,Pi.smul_apply,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)
  obtain ⟨v,hv⟩ := onto (hi.toLp z)
  exact ⟨v,by rw [hv]; exact hi.coeFn_toLp⟩

theorem spectral_multiplier (Φ : Coordinates μ) (onto : Function.Surjective Φ) {m : Ω → ℂ}
    (hm : Measurable m) {D : ℝ} (hd : 0 ≤ D) (hb : ∀ ξ, ‖m ξ‖ ≤ D) :
    ∃ A : Op, ‖A‖ ≤ D ∧ Mult Φ m A := by
  choose T ht using spectral_pointwise Φ onto hm hd hb
  let S : Signal →ₗ[ℂ] Signal := {
    toFun := T
    map_add' := by
      intro f g
      apply Φ.injective
      rw [map_add]
      apply Lp.ext
      filter_upwards [ht (f+g),ht f,ht g,Lp.coeFn_add (Φ (T f)) (Φ (T g)),
        Lp.coeFn_add (Φ f) (Φ g)] with ξ h₁ h₂ h₃ h₄ h₅
      rw [h₁,h₄,Pi.add_apply,h₂,h₃,map_add,h₅,Pi.add_apply,mul_add]
    map_smul' := by
      intro z f
      apply Φ.injective
      simp only [RingHom.id_apply,map_smul]
      apply Lp.ext
      filter_upwards [ht (z • f),ht f,Lp.coeFn_smul z (Φ (T f)),
        Lp.coeFn_smul z (Φ f)] with ξ h₁ h₂ h₃ h₄
      rw [h₁,h₃,Pi.smul_apply,h₂,map_smul,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      ring }
  have hbound (f : Signal) : ‖S f‖ ≤ D*‖f‖ := by
    have hn : ‖Φ (T f)‖ ≤ ‖(D : ℂ) • Φ f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [ht f,Lp.coeFn_smul (D : ℂ) (Φ f)] with ξ he hs
      rw [he,hs,Pi.smul_apply,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd] at hn
    change ‖T f‖ ≤ D * ‖f‖
    simpa only [Φ.norm_map] using hn
  let A := S.mkContinuous D hbound
  exact ⟨A,A.opNorm_le_bound hd hbound,ht⟩



def energyMask (E : Ω → ℝ) (Λ : ℝ) (x : Ω) : ℂ :=
  if |E x| ≤ Λ then 1 else 0

theorem spectral_cutoffs (onto : Function.Surjective Φ) (hE : Measurable E)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ P Q : Op, ‖P‖ ≤ 1 ∧ Mult Φ (energyMask E Λ) P ∧
      ‖Q‖ ≤ Λ ∧ Mult Φ (clipped E Λ) Q := by
  have hs : MeasurableSet {x | |E x| ≤ Λ} := measurableSet_le hE.abs measurable_const
  have hm : Measurable (energyMask E Λ) :=
    Measurable.ite hs measurable_const measurable_const
  have hc : Measurable (clipped E Λ) := by
    unfold clipped
    exact Measurable.ite hs (Complex.continuous_ofReal.measurable.comp hE) measurable_const
  have h1 (x : Ω) : ‖energyMask E Λ x‖ ≤ 1 := by
    unfold energyMask
    split_ifs <;> simp
  have h2 (x : Ω) : ‖clipped E Λ x‖ ≤ Λ := by
    by_cases h : |E x| ≤ Λ
    · simpa [clipped,h,Real.norm_eq_abs] using h
    · simpa [clipped,h] using hΛ
  obtain ⟨P,hp,hmask⟩ := spectral_multiplier Φ onto hm zero_le_one h1
  obtain ⟨Q,hq,hclip⟩ := spectral_multiplier Φ onto hc hΛ h2
  exact ⟨P,Q,hp,hmask,hq,hclip⟩

theorem spectral_flow (onto : Function.Surjective Φ) (hE : Measurable E)
    (σ h : ℝ) :
    ∃ U : ℝ → Op, ∀ t, Mult Φ (phase E (σ*t) h) (U t) := by
  have hm (t : ℝ) : Measurable (phase E (σ*t) h) := by
    unfold phase
    fun_prop
  have hb (t : ℝ) (x : Ω) : ‖phase E (σ*t) h x‖ ≤ 1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  choose U hnorm hu using fun t => spectral_multiplier Φ onto (hm t) zero_le_one (hb t)
  exact ⟨U,hu⟩

theorem spectral_resolvents (onto : Function.Surjective Φ) (hE : Measurable E)
    (hσ : |σ| = 1) :
    ∃ R : ℝ → ℝ → Op, ∀ ε : ℝ, 0 < ε → ∀ k,
      Mult Φ (symbol E σ k ε) (R ε k) := by
  classical
  have hx (ε k : ℝ) : ∃ A : Op, 0 < ε → Mult Φ (symbol E σ k ε) A := by
    by_cases he : 0 < ε
    · have hm : Measurable (symbol E σ k ε) := by unfold symbol; fun_prop
      have hb (x : Ω) : ‖symbol E σ k ε x‖ ≤ ε⁻¹ := by
        rw [symbol,norm_inv]
        simpa only [one_div] using one_div_le_one_div_of_le he (pole_distance hσ he (E x) k)
      obtain ⟨A,_,hA⟩ := spectral_multiplier Φ onto hm (inv_nonneg.mpr he.le) hb
      exact ⟨A,fun _ => hA⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose R hR using hx
  exact ⟨R,fun ε he k => hR ε k he⟩

/-- This is the graph of the maximal multiplication operator. Its
domain consists precisely of f for which a physical output g exists. -/
def spectralGraph (Φ : Coordinates μ) (E : Ω → ℝ) (f g : Signal) : Prop :=
  ∀ᵐ x ∂μ, Φ g x = (E x : ℂ) * Φ f x

/-- For an arbitrary input, including unbounded spectral support,
the constructed inverse lies in the maximal domain and is unique. -/
theorem resolvent_iff {R : Op} (hσ : |σ| = 1) (he : 0 < ε)
    (hR : Mult Φ (symbol E σ k ε) R) (f v : Signal) :
    spectralGraph Φ E v (f + pole σ k ε • v) ↔ R f = v := by
  constructor
  · intro h
    apply Φ.injective
    apply Lp.ext
    unfold spectralGraph at h
    rw [map_add,map_smul] at h
    filter_upwards [hR f,h,Lp.coeFn_add (Φ f) (pole σ k ε • Φ v),
      Lp.coeFn_smul (pole σ k ε) (Φ v)] with x hr hx ha hs
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul] at hx
    have h₁ : Φ f x = ((E x : ℂ)-pole σ k ε)*Φ v x := by
      rw [sub_mul,← hx,add_sub_cancel_right]
    rw [hr,symbol,h₁,← mul_assoc,inv_mul_cancel₀ (denominator_ne hσ he (E x) k),one_mul]
  · rintro rfl
    unfold spectralGraph
    rw [map_add,map_smul]
    filter_upwards [hR f,Lp.coeFn_add (Φ f) (pole σ k ε • Φ (R f)),
      Lp.coeFn_smul (pole σ k ε) (Φ (R f))] with x hr ha hs
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hr,symbol]
    have h₁ := denominator_ne hσ he (E x) k
    field_simp [h₁] <;> ring

#print axioms spectral_pointwise
#print axioms spectral_multiplier
#print axioms spectral_cutoffs
#print axioms spectral_flow
#print axioms spectral_resolvents
#print axioms resolvent_iff

end Helmholtz.Nontrapping.WindowCommutators.Stone
end

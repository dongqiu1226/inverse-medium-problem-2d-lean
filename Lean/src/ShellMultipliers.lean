import EscapeAnnulus
import EscapeIteration

/-!
Proposition 4.1. Construction of L² multipliers for the annular
decomposition in the proof around line 1294. Class C application.
The physical Fourier transform in the original convention uses
2π h ξ. The spectral lemmas also work with any complex linear
isometric coordinate equivalence of the same L² space.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory
open scoped ContDiff

abbrev Frame := Signal ≃ₗᵢ[ℂ] Signal

def scaled (h : ℝ) (ξ : Plane) := (2*Real.pi*h) • ξ

def Acts (Φ : Frame) (A : ℝ → L2Op) (m : Plane → ℂ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ f : Signal, ∀ᵐ ξ ∂(volume : Measure Plane),
    Φ (A h f) ξ = m (scaled h ξ) * Φ f ξ

theorem norm_from_symbol (Φ : Frame) (v f : Signal)
    {m : Plane → ℂ} {D : ℝ} (hd : 0 ≤ D) (hm : ∀ ξ, ‖m ξ‖ ≤ D)
    (rep : ∀ᵐ ξ ∂(volume : Measure Plane), Φ v ξ = m ξ * Φ f ξ) :
    ‖v‖ ≤ D * ‖f‖ := by
  have h : ‖Φ v‖ ≤ ‖(D : ℂ) • Φ f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [rep,Lp.coeFn_smul (D : ℂ) (Φ f)] with ξ he hs
    rw [he,hs,Pi.smul_apply,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hm ξ) (norm_nonneg _)
  rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at h

theorem pointwise_exists (Φ : Frame) {m : Plane → ℂ}
    (hm : Measurable m) {D : ℝ} (hd : 0 ≤ D) (hb : ∀ ξ, ‖m ξ‖ ≤ D)
    (f : Signal) :
    ∃ v : Signal, ∀ᵐ ξ ∂(volume : Measure Plane), Φ v ξ = m ξ * Φ f ξ := by
  let z := fun ξ => m ξ * Φ f ξ
  have hi : MemLp z 2 (volume : Measure Plane) := by
    apply (Lp.memLp ((D : ℂ) • Φ f)).mono
      (hm.aestronglyMeasurable.mul (Lp.memLp (Φ f)).aestronglyMeasurable)
    filter_upwards [Lp.coeFn_smul (D : ℂ) (Φ f)] with ξ hs
    change ‖m ξ * Φ f ξ‖ ≤ _
    rw [hs,Pi.smul_apply,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _)
  refine ⟨Φ.symm (hi.toLp z),?_⟩
  rw [Φ.apply_symm_apply]
  exact hi.coeFn_toLp

theorem multiplier_exists (Φ : Frame) {m : Plane → ℂ}
    (hm : Measurable m) {D : ℝ} (hd : 0 ≤ D) (hb : ∀ ξ, ‖m ξ‖ ≤ D) :
    ∃ A : L2Op, ‖A‖ ≤ D ∧
      ∀ f : Signal, ∀ᵐ ξ ∂(volume : Measure Plane), Φ (A f) ξ = m ξ * Φ f ξ := by
  choose T ht using pointwise_exists Φ hm hd hb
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
  have hbound (f : Signal) : ‖S f‖ ≤ D*‖f‖ := norm_from_symbol Φ _ _ hd hb (ht f)
  let A := S.mkContinuous D hbound
  exact ⟨A,A.opNorm_le_bound hd hbound,ht⟩

theorem scaled_exists (Φ : Frame) {m : Plane → ℂ}
    (hm : Measurable m) {D : ℝ} (hd : 0 ≤ D) (hb : ∀ ξ, ‖m ξ‖ ≤ D) :
    ∃ A : ℝ → L2Op, Acts Φ A m ∧ ∀ h, ‖A h‖ ≤ D := by
  have hs (h : ℝ) : Measurable (scaled h) :=
    by unfold scaled; fun_prop
  choose A ha hr using fun h =>
    multiplier_exists Φ (hm.comp (hs h)) hd (fun ξ => hb (scaled h ξ))
  exact ⟨A,fun h _ => hr h,ha⟩

theorem compact_sup {φ : Plane → ℂ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ξ, ‖φ ξ‖ ≤ D := by
  let K := insert (0 : Plane) (tsupport φ)
  have hK : IsCompact K := (show IsCompact (tsupport φ) from hk).insert _
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn ⟨0,mem_insert _ _⟩ hc.norm.continuousOn
  refine ⟨‖φ x‖+1,by positivity,?_⟩
  intro ξ
  by_cases he : φ ξ = 0
  · rw [he,norm_zero]; positivity
  · exact (hx (mem_insert_of_mem _ (subset_closure he))).trans (le_add_of_nonneg_right zero_le_one)


theorem frame_sum {ι : Type*} (Φ : Frame) (u : ι → Signal) (s : Finset ι) :
    ∀ᵐ ξ ∂(volume : Measure Plane), Φ (∑ j ∈ s, u j) ξ = ∑ j ∈ s, Φ (u j) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,map_zero]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure Plane)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,map_add]
    filter_upwards [ih,Lp.coeFn_add (Φ (u j)) (Φ (∑ i ∈ s, u i))] with ξ he ha
    rw [Finset.sum_insert hj,ha,Pi.add_apply,he]

theorem scaled_comp (s h : ℝ) (ξ : Plane) : scaled (s*h) ξ = s • scaled h ξ := by
  unfold scaled
  rw [smul_smul]
  congr 1
  ring

/-- A direct L² version of the scalar identity. No representatives of
general L² signals are evaluated outside the common full measure set. -/
theorem split_action {q : ℕ} {Φ : Frame} (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    {P U : ℝ → L2Op} {D : Fin q → ℝ → L2Op}
    {φ ℓ : Plane → ℂ} {ψ : Fin q → Plane → ℂ}
    (hp : Acts Φ P φ) (hu : Acts Φ U ℓ) (hd : ∀ j, Acts Φ (D j) (ψ j))
    (split : ∀ ξ, φ ξ = ∑ j, ψ j ξ * ℓ (σ j • ξ))
    {h : ℝ} (hh : 0 < h) (f : Signal) :
    P h f = ∑ j, D j h (U (σ j*h) f) := by
  apply Φ.injective
  apply Lp.ext
  have h₁ : ∀ᵐ ξ ∂(volume : Measure Plane), ∀ j,
      Φ (U (σ j*h) f) ξ = ℓ (scaled (σ j*h) ξ) * Φ f ξ :=
    ae_all_iff.mpr fun j => hu _ (mul_pos (hσ j) hh) f
  have h₂ : ∀ᵐ ξ ∂(volume : Measure Plane), ∀ j,
      Φ (D j h (U (σ j*h) f)) ξ = ψ j (scaled h ξ) * Φ (U (σ j*h) f) ξ :=
    ae_all_iff.mpr fun j => hd j h hh _
  filter_upwards [hp h hh f,h₁,h₂,frame_sum Φ (fun j => D j h (U (σ j*h) f)) Finset.univ]
    with ξ h₃ h₄ h₅ h₆
  rw [h₃,h₆,split,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [h₅,h₄,scaled_comp,mul_assoc]

/-- Construct the annular operator P, its pieces D and all scales for a
fixed multiplier U. All operator norm bounds are independent of h. -/
theorem construct_shell (Φ : Frame) (φ : Plane → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (h0 : (0 : Plane) ∉ tsupport φ)
    {ℓ : Plane → ℂ} {U : ℝ → L2Op} (hu : Acts Φ U ℓ)
    (hℓ : ∀ ξ, ‖ξ‖ ∈ Icc (1:ℝ) 2 → ℓ ξ = 1) :
    ∃ (q : ℕ) (σ : Fin q → ℝ) (ψ : Fin q → Plane → ℂ)
      (P : ℝ → L2Op) (D : Fin q → ℝ → L2Op) (K : ℝ),
      0 < K ∧ (∀ j, 0 < σ j) ∧ Acts Φ P φ ∧ (∀ h, ‖P h‖ ≤ K) ∧
      (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ tsupport φ ∩ openShell (σ j) ∧
        Acts Φ (D j) (ψ j) ∧ ∀ h, ‖D j h‖ ≤ K) ∧
      ∀ h : ℝ, 0 < h → ∀ f : Signal, P h f = ∑ j, D j h (U (σ j*h) f) := by
  classical
  obtain ⟨q,σ,ψ,hσ,hψ,split⟩ := annulus_partition φ hφ hk h0
  obtain ⟨B,hb,hbd⟩ := compact_sup hφ.continuous hk
  obtain ⟨P,hp,hpb⟩ := scaled_exists Φ hφ.continuous.measurable hb.le hbd
  choose C hc hcb using fun j => compact_sup (hψ j).1.continuous (hψ j).2.1
  choose D hd hdb using fun j =>
    scaled_exists Φ (hψ j).1.continuous.measurable (hc j).le (hcb j)
  have hs : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hc j).le
  refine ⟨q,σ,ψ,P,D,B+∑ j, C j,by positivity,hσ,hp,
    fun h => (hpb h).trans (le_add_of_nonneg_right hs),?_,?_⟩
  · intro j
    refine ⟨(hψ j).1,(hψ j).2.1,(hψ j).2.2,hd j,?_⟩
    intro h
    exact (hdb j h).trans ((Finset.single_le_sum (f := C)
      (fun i _ => (hc i).le) (Finset.mem_univ j)).trans (le_add_of_nonneg_left hb.le))
  · exact fun h hh => split_action σ hσ hp hu hd (split ℓ hℓ) hh

/-- The physical Fourier instance of the preceding construction. -/
abbrev physicalFrame : Frame := Lp.fourierTransformₗᵢ Plane ℂ


#print axioms norm_from_symbol
#print axioms pointwise_exists
#print axioms multiplier_exists
#print axioms scaled_exists
#print axioms compact_sup
#print axioms frame_sum
#print axioms scaled_comp
#print axioms split_action
#print axioms construct_shell

end Helmholtz.Nontrapping.EscapeGraph
end

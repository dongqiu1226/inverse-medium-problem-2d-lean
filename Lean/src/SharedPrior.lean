import WeightedField
import RealPropagation
import CloseDetection

noncomputable section
open MeasureTheory Filter FourierTransform
open scoped Real ContDiff
namespace Helmholtz.Nontrapping.ShellGain
open LongChain
open Helmholtz.Instability.Strip.Band (angular transfer)

/-- The very same spectral prior as in the stability inequality supplies
the second-order Fourier vector needed to treat the large contrast branch.
No smoothness above order two is used. -/
theorem signal_from_prior {a b : Data.Medium} {s C : ℝ}
    (hs : 2 ≤ s) (hc : 0 ≤ C)
    (hi : Integrable (priorDensity s (mediumProfile a b)))
    (hb : (∫ z, priorDensity s (mediumProfile a b) z) ≤ C^2) :
    ∃ g : Signal, ‖g‖ ≤ C ∧ ∀ᵐ ξ ∂(volume : Measure Plane),
      ‖g ξ‖ = (turn * ‖ξ‖)^2 * ‖FT (contrast a b) ξ‖ := by
  let V := mediumProfile a b
  let f := mediumDifference a b
  let w := fun x : ℝ => (x^2)^2
  let d := fun z : ℂ => w ‖z‖ * density V z
  have bound (z : ℂ) : d z ≤ priorDensity s V z := by
    have hw := (weight_bounds z).1
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      w ‖z‖ ≤ (weight z ^ 2)^2 :=
        pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (weight_bounds z).2.1 2) 2
      _ = weight z ^ ((4:ℕ):ℝ) := by rw [Real.rpow_natCast,← pow_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw (by norm_num <;> linarith)
  have hd : Integrable d := by
    have hV : Continuous V := profile_continuous a b
    have hd' : Continuous d := by unfold d w density; fun_prop
    refine hi.mono' hd'.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ d z from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact bound z
  let g := fun ξ : Plane => (angular ξ)^2 • 𝓕 f ξ
  have ht : 0 < turn := by unfold turn; positivity
  have hg : Continuous g := by
    have hf : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner (difference_integrable a b)
    exact (Helmholtz.Instability.Strip.Band.angular_continuous.pow 2).smul hf
  have hp : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    have h := ((MeasureTheory.integrable_comp chart d).mpr hd).comp_smul ht.ne'
    refine (h.const_mul (turn^2)).congr ?_
    filter_upwards with ξ
    change turn^2 * d (chart (turn • ξ)) = ‖g ξ‖^2
    unfold d density V mediumProfile g
    rw [chart.norm_map,chart.symm_apply_apply,inv_smul_smul₀ ht.ne']
    change turn^2 * (w (angular ξ) * ‖turn⁻¹ • 𝓕 f ξ‖^2) = _
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      Real.norm_of_nonneg (sq_nonneg _)]
    unfold w
    field_simp
  let G : Signal := hp.toLp g
  have he : (G : Plane → ℂ) =ᵐ[volume] g := hp.coeFn_toLp
  refine ⟨G,?_,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) hc).mp
    refine le_trans ?_ ((integral_mono hd hi bound).trans hb)
    change ‖G‖^2 ≤ ∫ z, w ‖z‖ * density (mediumProfile a b) z
    rw [signal_energy,transfer]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [he] with ξ hξ
    rw [hξ]
    change ‖angular ξ ^ 2 • 𝓕 f ξ‖^2 = (angular ξ ^ 2)^2 * ‖𝓕 f ξ‖^2
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  · have hi' := (difference_integrable a b).congr (difference_ae a b)
    filter_upwards [he,fourier_ae (contrast a b) hi'] with ξ hξ hf
    change ‖G ξ‖ = (turn * ‖ξ‖)^2 * ‖(𝓕 (contrast a b)) ξ‖
    rw [hξ,hf,← Real.fourier_congr_ae (difference_ae a b)]
    change ‖‖turn • ξ‖ ^ 2 • 𝓕 f ξ‖ = (turn * ‖ξ‖)^2 * ‖𝓕 f ξ‖
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),norm_smul,Real.norm_of_nonneg ht.le]

open Metric
variable {ι : Type*}
theorem radial_from_prior (S : Set Data.Medium) (F : Data.Forward)
    (pair : ι → Data.Medium × Data.Medium)
    (U : ℝ → Op) (ℓ : ℝ → ℂ) (ok : ι → Signal → Prop)
    (V : Signal → ℝ) (ev : ι → Signal → ℝ → ℝ)
    {A B H d C C₁ ε d' D : ℝ} (ha : 0 < A) (hab : A < B) (hH : 0 < H)
    (hd : 0 < d) (hc : 0 < C) (hc₁ : 0 < C₁) (hε : 0 < ε) (hd' : 0 < d')
    (hℓ : ∀ r ∈ Set.Icc (1:ℝ) 2, ℓ r = 1) (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖))
    (hD : 0 ≤ D) (hl : ∀ r : ℝ, 0 ≤ r → ‖ℓ r‖ ≤ D * r^2)
    (L : ℝ → Op) (β : Plane → ℂ) (hlow : SymbolOf L β)
    (hellc : Continuous ℓ) (hbetac : Continuous β)
    (hell₀ : ∀ r, 4 ≤ r → ℓ r = 0) (hB : 1 < B) (hb₁ : ∀ z, ‖z‖ ≤ 5*B → β z = 1)
    {μ : ℝ} (hμ : 0 ≤ μ)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hmℓ : ∀ r, ‖ℓ r‖ ≤ T₀) (hmβ : ∀ r, ‖1 - β r‖ ≤ T₀)
    (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) (hone : ∀ x : Plane, ‖x‖ ≤ 1 → W x = 1)
    {s : ℝ} (hs : 2 ≤ s)
    (prior : ∀ x ∈ S, ∀ y ∈ S, Integrable (priorDensity s (mediumProfile x y)) ∧
      (∫ z, priorDensity s (mediumProfile x y) z) ≤ C^2)
    (aux : Auxiliary U ok V ev A B H d) (hv : ∀ i v, ok i v → 0 ≤ V v)
    (continuous : ∀ x ∈ S, ContinuousOn (F x) (Set.Ioi 0))
    (physical : ∀ x ∈ S, ∀ y ∈ S, ∀ h : ℝ, 0 < h → h < d' →
      let f := mediumProfile x y
      let Y := negativeNorm f
      (∃ i v, pair i = (x,y) ∧ ok i v ∧
        IntegrableOn (fun k => ev i v k ^ 2) (Set.Icc (A/h) (B/h)) ∧
        (∀ k ∈ Set.Icc (A/h) (B/h), ∃ D E : Data.Pattern,
          ev i v k = ‖D‖ ∧ ‖E‖ ≤ C * Data.mismatch F x y k ∧
          FieldMoments L β B C μ h x y D E) ∧
        V v ≤ C * quarterClosed f (C₁/h) ∧
        (∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast x y) z)) ∨
      ε ≤ Y) :
    ∃ b : Helmholtz.Main.RadialBlocks S F,
      b.a = A ∧ b.b = B ∧ b.C₁ = C₁ ∧ b.ℓ = ℓ ∧
      b.op = fun x y h => U h (contrast x y) := by
  refine radial_from_fields S F pair U ℓ ok V ev ha hab hH hd hc hc₁ hε (lt_min hd' zero_lt_one)
    hℓ hu hD hl L β hlow hellc hbetac hell₀ hB hb₁ hμ hT₀ hmℓ hmβ W hw hout hone
    ?_ aux hv ?_ ?_
  · intro x hx y hy
    obtain ⟨hi,hb⟩ := prior x hx y hy
    exact signal_from_prior hs hc.le hi hb
  · intro x hx y hy κ K hκ
    have hcont : ContinuousOn (Data.mismatch F x y) (Set.Icc κ K) :=
      ((continuous x hx).sub (continuous y hy)).norm.mono fun _ ht => hκ.trans_le ht.1
    exact (hcont.pow 2).integrableOn_compact isCompact_Icc
  · intro x hx y hy h hh hdsmall
    obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hdsmall
    rcases physical x hx y hy h hh hd₁ with ⟨i,v,hp,hok,hint,hpairs,hv',hloc⟩ | hlarge
    · refine Or.inl ⟨i,v,hp,hok,hint,?_,hv',hloc⟩
      intro k hk
      obtain ⟨D,E,hD',hE,hm⟩ := hpairs k hk
      exact ⟨D,E,hD',hE,contracted_of_moments hbetac hc hh hd₂.le hm⟩
    · exact Or.inr hlarge
end Helmholtz.Nontrapping.ShellGain
end

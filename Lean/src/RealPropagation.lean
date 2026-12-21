import Helmholtz.ShellGain

/-! Section 4, lines 1334–1350. Test the measured pattern against
an angular Hilbert–Schmidt kernel. The physical decomposition and the
contracted high-field Sobolev estimate remain explicit obligations.
The low pairing and the negative-order duality are proved here. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Metric FourierTransform LongChain
open scoped ComplexConjugate ContDiff

variable {L : ℝ → Op} {β : Plane → ℂ} {h : ℝ}

theorem low_pair_zero (hl : SymbolOf L β) (hh : 0 < h)
    (u low : Signal)
    (disjoint : ∀ᵐ ξ ∂(volume : Measure Plane), β (h • ξ) = 1 ∨ ang low ξ = 0) :
    inner ℂ low (u - L h u) = 0 := by
  rw [← angular_inner]
  have hz : (fun ξ => ang (u - L h u) ξ * conj (ang low ξ)) =ᵐ[volume]
      (fun _ : Plane => (0:ℂ)) := by
    filter_upwards [high_pass hl hh u,disjoint] with ξ he hsep
    rw [he]
    rcases hsep with hb | hb <;> simp [hb]
  rw [integral_congr_ae hz, integral_zero]

theorem weighted_pair (hl : SymbolOf L β) (hh : 0 < h)
    (x y : Data.Medium) (high g : Signal)
    (hg : ∀ᵐ ξ ∂(volume : Measure Plane),
      g ξ = conj (1-β (h • ξ)) * (Wgt ξ:ℂ) * ang high ξ) :
    ‖inner ℂ high (contrast x y - L h (contrast x y))‖ ≤
      ‖g‖ * negativeNorm (mediumProfile x y) := by
  obtain ⟨f,hf,hw⟩ := negative_signal x y
  have he : inner ℂ high (contrast x y - L h (contrast x y)) = inner ℂ g f := by
    rw [← angular_inner,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [high_pass hl hh (contrast x y),hg,hw] with ξ hs ht hu
    change ang (contrast x y - L h (contrast x y)) ξ * conj (ang high ξ) =
      f ξ * conj (g ξ)
    rw [hs,ht,← hu,map_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    ring
  rw [he,← hf]
  exact norm_inner_le_norm _ _

/-- The scaled first derivative controls half an unscaled derivative at
the cost of exactly h^(-1/2). The multiplier (1-β) is included in r. -/
theorem scaled_weight (hh : 0 < h) (hu : h ≤ 1) (ξ : Plane) :
    Real.sqrt h * Wgt ξ ≤ 1 + h*‖ξ‖ := by
  have ht := (weight_bounds (chart ξ)).2.2
  rw [chart.norm_map] at ht
  have hw := zero_le_one.trans (weight_bounds (chart ξ)).1
  have hs : (Real.sqrt h * Wgt ξ)^2 ≤ (1 + h*‖ξ‖)^2 := by
    rw [mul_pow,Real.sq_sqrt hh.le,Wgt,Real.sq_sqrt hw]
    exact (mul_le_mul_of_nonneg_left ht hh.le).trans (by
      nlinarith [mul_nonneg hh.le (norm_nonneg ξ),sq_nonneg (h*‖ξ‖)])
  nlinarith [show 0 ≤ 1+h*‖ξ‖ by positivity]

theorem scaled_pair_control (hh : 0 < h) (hu : h ≤ 1)
    {g r high : Signal} {C : ℝ}
    (hg : ∀ᵐ ξ ∂(volume : Measure Plane),
      g ξ = conj (1-β (h • ξ)) * (Wgt ξ:ℂ) * ang high ξ)
    (hr : ∀ᵐ ξ ∂(volume : Measure Plane),
      ‖r ξ‖ = (1+h*‖ξ‖) * ‖1-β (h • ξ)‖ * ‖ang high ξ‖)
    (hb : ‖r‖ ≤ Real.sqrt h * C) : ‖g‖ ≤ C := by
  have hs : ‖(Real.sqrt h : ℂ) • g‖ ≤ ‖r‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg,hr,Lp.coeFn_smul (Real.sqrt h : ℂ) g] with ξ hx hy hz
    rw [hz,Pi.smul_apply,norm_smul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      hx,hy,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_of_nonneg (weight_pos ξ).le]
    calc
      _ = Real.sqrt h * Wgt ξ * ‖1-β (h • ξ)‖ * ‖ang high ξ‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (scaled_weight hh hu ξ) (norm_nonneg _)) (norm_nonneg _)
  rw [norm_smul,Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
  exact le_of_mul_le_mul_left (hs.trans hb) (Real.sqrt_pos.mpr hh)

/-- D and E include k^(3/2). The L² norms are over the actual angular
pair measure. The support radius uses the original B, not the dyadic shell. -/
def ContractedFields (L : ℝ → Op) (β : Plane → ℂ) (B C μ h : ℝ)
    (x y : Data.Medium) (D E : Data.Pattern) : Prop :=
  ∀ A : Data.Pattern, ∃ low high g r : Signal,
    inner ℂ A (D - E) =
      inner ℂ low (contrast x y - L h (contrast x y)) +
      inner ℂ high (contrast x y - L h (contrast x y)) ∧
    (∀ᵐ ξ ∂(volume : Measure Plane), 4*B < ‖h • ξ‖ → ang low ξ = 0) ∧
    (∀ᵐ ξ ∂(volume : Measure Plane),
      g ξ = conj (1-β (h • ξ)) * (Wgt ξ:ℂ) * ang high ξ) ∧
    (∀ᵐ ξ ∂(volume : Measure Plane),
      ‖r ξ‖ = (1+h*‖ξ‖) * ‖1-β (h • ξ)‖ * ‖ang high ξ‖) ∧
    ‖r‖ ≤ Real.sqrt h * (C*h^μ*‖A‖)

theorem measurement_gain {x y : Data.Medium} {D E : Data.Pattern} {B C μ : ℝ}
    (hb : 0 < B) (hc : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    (hl : SymbolOf L β) (flat : ∀ ξ, ‖ξ‖ ≤ 5*B → β ξ = 1)
    (fields : ContractedFields L β B C μ h x y D E) :
    ‖D-E‖ ≤ C*h^μ*negativeNorm (mediumProfile x y) := by
  have hy : 0 ≤ negativeNorm (mediumProfile x y) := Real.sqrt_nonneg _
  by_cases hz : D-E = 0
  · rw [hz,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hz
  obtain ⟨low,high,g,r,hpair,hs,hg,hr,hscaled⟩ := fields (D-E)
  have hcost := scaled_pair_control hh hu hg hr hscaled
  have hzero : inner ℂ low (contrast x y - L h (contrast x y)) = 0 := by
    apply low_pair_zero hl hh
    filter_upwards [hs] with ξ hξ
    exact (le_or_gt ‖h • ξ‖ (4*B)).imp (fun ht => flat (h • ξ) (by linarith)) hξ
  rw [hzero,zero_add] at hpair
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ‖inner ℂ (D-E) (D-E)‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), sq]
    _ ≤ ‖g‖ * negativeNorm (mediumProfile x y) := by
      rw [hpair]
      exact weighted_pair hl hh x y high g hg
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcost hy).trans_eq (by ring)

variable {ι : Type*}
theorem radial_from_fields (S : Set Data.Medium) (F : Data.Forward)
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
    (prior : ∀ x ∈ S, ∀ y ∈ S, ∃ g : Signal, ‖g‖ ≤ C ∧
      ∀ᵐ ξ ∂(volume : Measure Plane), ‖g ξ‖ = (turn * ‖ξ‖)^2 * ‖FT (contrast x y) ξ‖)
    (aux : Auxiliary U ok V ev A B H d) (hv : ∀ i v, ok i v → 0 ≤ V v)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ κ K : ℝ, 0 < κ →
      IntegrableOn (fun k => Data.mismatch F x y k ^ 2) (Set.Icc κ K))
    (physical : ∀ x ∈ S, ∀ y ∈ S, ∀ h : ℝ, 0 < h → h < d' →
      let f := mediumProfile x y
      let Y := negativeNorm f
      (∃ i v, pair i = (x,y) ∧ ok i v ∧
        IntegrableOn (fun k => ev i v k ^ 2) (Set.Icc (A/h) (B/h)) ∧
        (∀ k ∈ Set.Icc (A/h) (B/h), ∃ D E : Data.Pattern,
          ev i v k = ‖D‖ ∧ ‖E‖ ≤ C * Data.mismatch F x y k ∧
          ContractedFields L β B C μ h x y D E) ∧
        V v ≤ C * quarterClosed f (C₁/h) ∧
        (∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast x y) z)) ∨
      ε ≤ Y) :
    ∃ b : Helmholtz.Main.RadialBlocks S F,
      b.a = A ∧ b.b = B ∧ b.C₁ = C₁ ∧ b.ℓ = ℓ ∧
      b.op = fun x y h => U h (contrast x y) := by
  have hpos := zero_lt_one.trans hB
  refine radial_of_projected S F pair U ℓ ok V ev ha hab hH hd hc hc₁ hε
    (lt_min hd' zero_lt_one) hℓ hu hD hl L β hlow hellc hbetac hell₀
    (fun z hz => hb₁ z (by linarith)) hT₀ hmℓ hmβ W hw hout hone prior aux hv hi ?_
  intro x hx y hy h hh hs
  obtain ⟨hdh,hu'⟩ := lt_min_iff.mp hs
  rcases physical x hx y hy h hh hdh with ⟨i,v,hp,hok,hint,hcomp,htr,he⟩ | hfar
  · refine Or.inl ⟨i,v,hp,hok,hint,?_,htr,he⟩
    intro k hk
    obtain ⟨D,E,hev,hE,hfields⟩ := hcomp k hk
    rw [hev]
    refine ⟨norm_nonneg _,?_⟩
    have hy' : 0 ≤ negativeNorm (mediumProfile x y) := Real.sqrt_nonneg _
    have hpow := Real.rpow_le_one hh.le hu'.le hμ
    have hDE := measurement_gain hpos hc hh hu'.le hlow hb₁ hfields
    have ht := hDE.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.le hpow) hy')
    rw [mul_add,add_comm]
    exact (norm_le_norm_sub_add D E).trans (add_le_add ht hE)
  · exact Or.inr hfar

end Helmholtz.Nontrapping.ShellGain
end

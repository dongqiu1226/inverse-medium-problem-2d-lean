import HourAVolume
import ScFilterBump

/-!
The last step of Proposition 4.1. The test cutoff is chosen only after
fixing the enlarged frequency window. Neither the aperture radius B
nor the short observation interval is identified with the other.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter Set LongChain
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (TwoAngles circleBasis tensor_continuous tensorVector angularPair ResolvingRows fieldData
    dataError interaction plateau plateau_exists)
open scoped ContDiff ComplexConjugate Real

abbrev MediumPair := Data.Medium × Data.Medium

structure AngularFamily where
  left : MediumPair → ResolvingRows
  right : MediumPair → ResolvingRows
  left_meas : ∀ p, StronglyMeasurable (Function.uncurry (left p))
  right_meas : ∀ p, StronglyMeasurable (Function.uncurry (right p))

def AngularFamily.error (U : AngularFamily) (p : MediumPair) :=
  dataError (U.left p) (U.right p)

theorem AngularFamily.meas_error (U : AngularFamily) (p : MediumPair) (v : Signal) :
    Measurable (U.error p v) := by
  have ht := tensor_continuous.comp_stronglyMeasurable
    ((U.left_meas p).prodMk (U.right_meas p))
  have ha : StronglyMeasurable (fun a : ℝ × Plane =>
      angularPair (U.left p a.1 a.2) (U.right p a.1 a.2)) :=
    (show StronglyMeasurable (fun _ : ℝ × Plane => (((2*Real.pi:ℝ):ℂ)⁻¹)) from
      stronglyMeasurable_const).smul ht
  have hb := ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).smul ha
  have hc : StronglyMeasurable (fieldData (U.left p) (U.right p) v) := hb.integral_prod_right'
  have hp : Measurable (fun k : ℝ => k^(3/2:ℝ)) := by fun_prop
  exact hp.mul hc.norm.measurable

/-- The cutoffs are generated in the physical Fourier frame.
In particular the contractive low-pass and its complement use
the same real-valued scalar symbol. -/
theorem low_filter {B : ℝ} (hb : 0 < B) :
    ∃ (L : ℝ → Op) (β : Plane → ℂ), SymbolOf L β ∧ Continuous β ∧
      (∀ ξ, β (-ξ) = conj (β ξ)) ∧ (∀ ξ, ‖β ξ‖ ≤ 1) ∧
      (∀ ξ, ‖1-β ξ‖ ≤ 1) ∧ (∀ ξ, ‖ξ‖ ≤ 5*B → β ξ = 1) ∧
      ∀ ξ, 10*B < ‖ξ‖ → β ξ = 0 := by
  obtain ⟨p,hp⟩ := plateau_exists (by positivity : 0 < 5*B) (show 5*B < 10*B by linarith)
  let β := fun ξ => (p ξ : ℂ)
  have hc : Continuous β := Complex.continuous_ofReal.comp hp.1.continuous
  have hn (ξ : Plane) : ‖β ξ‖ ≤ 1 := by
    unfold β
    rw [Complex.norm_of_nonneg (hp.2.1 ξ).1]
    exact (hp.2.1 ξ).2
  obtain ⟨L,hL,_⟩ := EscapeGraph.scaled_exists EscapeGraph.physicalFrame
    hc.measurable zero_le_one hn
  refine ⟨L,β,hL,hc,?_,hn,?_,?_,?_⟩
  · intro ξ
    simp [β,hp.2.2.1]
  · intro ξ
    unfold β
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr (hp.2.1 ξ).2)]
    exact sub_le_self _ (hp.2.1 ξ).1
  · intro ξ hξ
    simp [β,hp.2.2.2.1 ξ hξ]
  · intro ξ hξ
    simp [β,hp.2.2.2.2 ξ hξ.le]

theorem squareMask_properties {γ : Plane → ℝ} (hg : plateau γ (9/8) (5/4)) :
    ContDiff ℝ ∞ (squareMask γ) ∧ (∀ z, ‖squareMask γ z‖ ≤ 1) ∧
      (∀ z, 5/4 ≤ ‖z‖ → squareMask γ z = 0) ∧
      (∀ z, ‖z‖ ≤ 1 → squareMask γ z = 1) ∧ ∀ z, conj (squareMask γ z) = squareMask γ z := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (hg.1.mul hg.1),?_,?_,?_,fun _ => Complex.conj_ofReal _⟩
  · intro z
    obtain ⟨h₀,h₁⟩ := hg.2.1 z
    rw [squareMask,Complex.norm_of_nonneg (mul_nonneg h₀ h₀)]
    exact (mul_le_of_le_one_right h₀ h₁).trans h₁
  · intro z hz
    simp [squareMask,hg.2.2.2.2 z hz]
  · intro z hz
    simp [squareMask,hg.2.2.2.1 z (by linarith)]

/-- Single-frequency estimate with the normalization from the physical
volume solution. No auxiliary angular vectors are assumed. -/
theorem field_observation {F : Data.Forward} {x y : Data.Medium} {v : Signal}
    {γ : Plane → ℝ} {h B D A b μ k : ℝ} {e : ℕ → CircleL2}
    {L : ℝ → Op} {β : Plane → ℂ} (U : AngularFamily)
    (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 ≤ k) (hwin : h*k ≤ b)
    (ha : 0 ≤ A) (hb : 0 < B) (hd : 0 ≤ D) (hμ : 0 ≤ μ)
    (hfields : FieldSplit γ h B D (A*h^(2+μ)) (U.left (x,y) k) (U.right (x,y) k))
    (hdata : volumeData F x y k (U.left (x,y) k) (U.right (x,y) k))
    (hl : SymbolOf L β) (hc : Continuous β)
    (hβ : ∀ ξ, ‖1-β ξ‖ ≤ 1) (flat : ∀ ξ, ‖ξ‖ ≤ 5*B → β ξ = 1)
    (hone : ∀ a : Plane, ‖a‖ ≤ 1 → squareMask γ a = 1)
    (hv : realTest v)
    (hdef : ∀ᵐ a ∂(volume : Measure Plane), v a = squareMask γ a * L h (contrast x y) a) :
    0 ≤ U.error (x,y) v k ∧ U.error (x,y) v k ≤
      Real.sqrt (2/π) * Data.mismatch F x y k +
      gainCost D A b * negativeNorm (mediumProfile x y) := by
  let r := U.left (x,y) k
  let s := U.right (x,y) k
  have hp : 0 ≤ k^(3/2:ℝ) := by positivity
  have hy : 0 ≤ negativeNorm (mediumProfile x y) := Real.sqrt_nonneg _
  have ht := turn_pos
  have hb' := (mul_nonneg hh.le hk).trans hwin
  have hg : 0 ≤ gainCost D A b := by unfold gainCost; positivity
  have hgain := observation_gain he hh hu hk hwin ha hb hd hfields hl hc hβ flat hone hv hdef
  have hloss := hgain.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hg
    (Real.rpow_le_one hh.le hu hμ)) hy)
  have hi := volume_error hk hfields.1 hfields.2.1.1 hdata
  refine ⟨mul_nonneg hp (norm_nonneg _),?_⟩
  change k^(3/2:ℝ) * ‖interaction r s v‖ ≤ _
  have hh' := norm_le_norm_sub_add (interaction r s v) (interaction r s (contrast x y))
  rw [norm_sub_rev,add_comm] at hh'
  exact (mul_le_mul_of_nonneg_left hh' hp).trans
    ((mul_add _ _ _).trans_le (add_le_add hi.le hloss))

/-- The full near-diagonal part of the observation argument at the
enlarged window [a/h,b/h]. -/
def FieldWindow (S : Set Data.Medium) (F : Data.Forward) (U : AngularFamily)
    (near : MediumPair → Prop) (a b : ℝ) : Prop :=
  ∀ γ, plateau γ (9/8) (5/4) →
    ∃ B D A μ d : ℝ, 1 < B ∧ 0 ≤ D ∧ 0 ≤ A ∧ 0 ≤ μ ∧ 0 < d ∧
    ∀ x ∈ S, ∀ y ∈ S, near (x,y) → ∀ h : ℝ, 0 < h → h < d →
    ∀ k ∈ Icc (a/h) (b/h),
      FieldSplit γ h B D (A*h^(2+μ)) (U.left (x,y) k) (U.right (x,y) k) ∧
      volumeData F x y k (U.left (x,y) k) (U.right (x,y) k)

def AnnularShell (ℓ : ℝ → ℂ) : Prop :=
  Continuous ℓ ∧ (∀ r, ‖ℓ r‖ ≤ 1) ∧ (∀ r ∈ Icc (1:ℝ) 2, ℓ r = 1) ∧
    (∀ r, r ≤ 1/2 → ℓ r = 0) ∧ ∀ r, 4 ≤ r → ℓ r = 0

theorem AnnularShell.small {ℓ : ℝ → ℂ} (hℓ : AnnularShell ℓ) (r : ℝ) (hr : 0 ≤ r) :
    ‖ℓ r‖ ≤ 4*r^2 := by
  rcases le_total r (1/2) with h|h
  · rw [hℓ.2.2.2.1 _ h,norm_zero]
    positivity
  exact (hℓ.2.1 _).trans (by nlinarith)

theorem radial_from_rows {S : Set Data.Medium} {F : Data.Forward}
    {e : ℕ → CircleL2} (he : circleBasis e) (U : AngularFamily)
    {near : MediumPair → Prop} {ε : ℝ} (hε : 0 < ε)
    (hn : ∀ x ∈ S, ∀ y ∈ S, negativeNorm (mediumProfile x y) < ε → near (x,y))
    {T : ℝ → Op} {ℓ : ℝ → ℂ} (hT : SymbolOf T (fun ξ => ℓ ‖ξ‖)) (hℓ : AnnularShell ℓ)
    {a b H d : ℝ} (ha : 0 < a) (hab : a < b) (hH : 0 < H) (hd : 0 < d)
    (aux : Auxiliary T (fun i v => near i ∧ realTest v) qNorm U.error a b H d)
    (hwin : FieldWindow S F U near a b)
    {s P : ℝ} (hs : 2 ≤ s) (hp : 0 ≤ P)
    (prior : ∀ x ∈ S, ∀ y ∈ S, Integrable (priorDensity s (mediumProfile x y)) ∧
      (∫ z, priorDensity s (mediumProfile x y) z) ≤ P^2)
    (cont : ∀ x ∈ S, ContinuousOn (F x) (Ioi 0)) :
    ∃ Z : Helmholtz.Main.RadialBlocks S F, Z.a = a ∧ Z.b = b ∧ Z.ℓ = ℓ ∧
      Z.op = fun x y h => T h (contrast x y) := by
  obtain ⟨γ,hγ⟩ := plateau_exists (by norm_num : (0:ℝ) < 9/8)
    (by norm_num : (9:ℝ)/8 < 5/4)
  obtain ⟨hw,hW,hout,hone,hr⟩ := squareMask_properties hγ
  obtain ⟨B,D,A,μ,d',hB,hD,hA,hμ,hd',fields⟩ := hwin γ hγ
  have hb := zero_lt_one.trans hB
  obtain ⟨L,β,hl,hc,hb',hβ,hβ',flat,hsupp⟩ := low_filter hb
  obtain ⟨J,hJ,tests⟩ := test_exists hl hc hb' hβ hsupp _ hw hW hout hr
  let C := max (max P J) (max (Real.sqrt (2/π)) (gainCost D A b))
  have hP : P ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hj : J ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC := hJ.trans_le hj
  have h₁ : Real.sqrt (2/π) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : gainCost D A b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have selection : ∀ x ∈ S, ∀ y ∈ S, ∀ h : ℝ, 0 < h → h < min d' 1 →
      let f := mediumProfile x y
      let Y := negativeNorm f
      (∃ i v, id i = (x,y) ∧ (near i ∧ realTest v) ∧
        IntegrableOn (fun k => U.error i v k ^ 2) (Icc (a/h) (b/h)) ∧
        (∀ k ∈ Icc (a/h) (b/h), 0 ≤ U.error i v k ∧
          U.error i v k ≤ C * (Data.mismatch F x y k + Y)) ∧
        qNorm v ≤ C * quarterClosed f (10*B/h) ∧
        (∀ᵐ z ∂(volume : Measure Plane), v z = squareMask γ z * L h (contrast x y) z)) ∨
      ε ≤ Y := by
    intro x hx y hy h hh ht
    obtain ⟨ht',hu⟩ := lt_min_iff.mp ht
    rcases lt_or_ge (negativeNorm (mediumProfile x y)) ε with hn'|hfar
    · have hnear := hn x hx y hy hn'
      obtain ⟨v,hv,hq,heq⟩ := tests x y h hh
      let I := Icc (a/h) (b/h)
      let Y := negativeNorm (mediumProfile x y)
      have hy' : 0 ≤ Y := Real.sqrt_nonneg _
      have hobs (k : ℝ) (hk : k ∈ I) : 0 ≤ U.error (x,y) v k ∧
          U.error (x,y) v k ≤ C * (Data.mismatch F x y k + Y) := by
        obtain ⟨hfields,hdata⟩ := fields x hx y hy hnear h hh ht' k hk
        have hpos := (div_pos ha hh).trans_le hk.1
        have hbound : h*k ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hh).mp hk.2
        obtain ⟨h₀,hle⟩ := field_observation U he hh hu.le hpos.le hbound hA hb hD hμ
          hfields hdata hl hc hβ' flat hone hv heq
        rw [mul_add]
        exact ⟨h₀,hle.trans (add_le_add
          (mul_le_mul_of_nonneg_right h₁ (Data.mismatch_nonneg _ _ _ _))
          (mul_le_mul_of_nonneg_right h₂ hy'))⟩
      have hm : ContinuousOn (Data.mismatch F x y) I :=
        ((cont x hx).sub (cont y hy)).norm.mono fun _ hk => (div_pos ha hh).trans_le hk.1
      have hmajor : ContinuousOn (fun k => (C*(Data.mismatch F x y k + Y))^2) I :=
        (continuousOn_const.mul (hm.add continuousOn_const)).pow 2
      refine Or.inl ⟨(x,y),v,rfl,⟨hnear,hv⟩,?_,hobs,
        hq.trans (mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg _)),heq⟩
      refine (hmajor.integrableOn_compact isCompact_Icc).integrable.mono_nonneg
        ((U.meas_error _ v).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ => sq_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
      exact pow_le_pow_left₀ (hobs k hk).1 (hobs k hk).2 2
    · exact Or.inr hfar
  obtain ⟨Z,hZa,hZb,_,hZℓ,hZ⟩ := radial_of_projected S F id T ℓ
    (fun i v => near i ∧ realTest v) qNorm U.error ha hab hH hd hC
    (by positivity : 0 < 10*B) hε (lt_min hd' zero_lt_one) hℓ.2.2.1 hT
    (by norm_num : (0:ℝ) ≤ 4) hℓ.small L β hl hℓ.1 hc hℓ.2.2.2.2
    (fun z hz => flat z (by linarith)) zero_le_one hℓ.2.1 hβ' _ hw hout hone
    (by
      intro x hx y hy
      obtain ⟨hi,hm⟩ := prior x hx y hy
      obtain ⟨g,hg,hg'⟩ := signal_from_prior hs hp hi hm
      exact ⟨g,hg.trans hP,hg'⟩)
    aux (fun _ _ _ => Real.sqrt_nonneg _) (by
      intro x hx y hy κ K hκ
      have hcont : ContinuousOn (Data.mismatch F x y) (Icc κ K) :=
        ((cont x hx).sub (cont y hy)).norm.mono fun _ ht => hκ.trans_le ht.1
      exact (hcont.pow 2).integrableOn_compact isCompact_Icc) selection
  exact ⟨Z,hZa,hZb,hZℓ,hZ⟩

end Helmholtz.Nontrapping.ShellGain
end

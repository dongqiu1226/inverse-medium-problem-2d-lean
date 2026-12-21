import HourAQuarter

/-! The test in the proof of Proposition 4.1 is an actual real L²
function. The reality argument is carried out in angular Fourier variables,
including the spatial window. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Metric Filter LongChain
open scoped ComplexConjugate ContDiff

def HermitianSpectrum (u : Signal) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure Plane), ang u (-ξ) = conj (ang u ξ)

theorem tr_conj (p : Plane → ℂ) (ξ : Plane) :
    tr (fun x => conj (p x)) ξ = conj (tr p (-ξ)) := by
  rw [tr,tr,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  have h : conj (phase x (-ξ)) = phase x ξ := by
    rw [phase,phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
        inner_neg_right]
    push_cast
    congr 1
    ring
  rw [map_mul,h]

theorem contrast_hermitian (a b : Data.Medium) : HermitianSpectrum (contrast a b) := by
  have ht := angular_integral (contrast a b) (difference_integrable a b) (difference_ae a b).symm
  have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
  have hm : (fun x => conj (mediumDifference a b x)) = mediumDifference a b := by
    funext x
    exact Complex.conj_ofReal _
  filter_upwards [ht,hn.tendsto_ae.eventually ht] with ξ hξ hξ'
  change ang _ (-ξ) = turn⁻¹ • tr (mediumDifference a b) (-ξ) at hξ'
  have he := tr_conj (mediumDifference a b) (-ξ)
  rw [hm,neg_neg] at he
  rw [hξ,hξ',he,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]

theorem low_hermitian {L : ℝ → Op} {β : Plane → ℂ}
    (hL : SymbolOf L β) (hs : ∀ ξ, β (-ξ) = conj (β ξ)) {h : ℝ} (hh : 0 < h)
    {u : Signal} (hu : HermitianSpectrum u) : HermitianSpectrum (L h u) := by
  have ht := angular_action hL hh u
  have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
  filter_upwards [ht,hn.tendsto_ae.eventually ht,hu] with ξ hξ hξ' he
  change ang (L h u) (-ξ) = β (h • -ξ) * ang u (-ξ) at hξ'
  rw [hξ,hξ',smul_neg,hs,he,map_mul]

theorem cut_hermitian {W : Plane → ℂ} (hw : ContDiff ℝ ∞ W)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) (hr : ∀ x, conj (W x) = W x)
    {u v : Signal} (hu : HermitianSpectrum u)
    (hv : ∀ᵐ z ∂(volume : Measure Plane), v z = W z * u z) :
    Integrable (v : Plane → ℂ) ∧ HermitianSpectrum v := by
  obtain ⟨Γ,hΓ⟩ := window_spectrum W hw hout
  obtain ⟨t,ht,_⟩ := modulated_test W hw hout Γ hΓ 0
  constructor
  · refine (L2.integrable_inner (𝕜 := ℂ) t u).congr ?_
    filter_upwards [hv,ht] with z hz hz'
    change u z * conj (t z) = v z
    rw [hz,hz']
    simp [phase,mul_comm]
  have hg (x : Plane) : Γ (-x) = conj (Γ x) := by
    have h := tr_conj W (-x)
    rw [show (fun z => conj (W z)) = W from funext hr,neg_neg] at h
    rw [hΓ,hΓ,h,map_mul,map_pow,map_inv₀,Complex.conj_ofReal]
  have hp := window_product W hw hout Γ hΓ u v hv
  have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
  filter_upwards [hp,hn.tendsto_ae.eventually hp] with ξ hξ hξ'
  change ang v (-ξ) = ∫ η, Γ (-ξ-η) * ang u η at hξ'
  rw [hξ,hξ',← integral_conj,← integral_neg_eq_self (fun η => Γ (-ξ-η) * ang u η) volume]
  apply integral_congr_ae
  filter_upwards [hu] with η hη
  rw [show -ξ - -η = -(ξ-η) by abel,hg,hη,map_mul]

theorem hermitian_real {v : Signal} (hi : Integrable (v : Plane → ℂ))
    (hs : HermitianSpectrum v) : ∀ᵐ x ∂(volume : Measure Plane), (v x).im = 0 := by
  let g := fun z => conj (v z)
  have hg : AEStronglyMeasurable g volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable hi.1
  have hgi : Integrable g := hi.norm.mono' hg
    (Eventually.of_forall fun z => by simp [g])
  have hm : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg]
    simpa only [g,Complex.norm_conj] using (Lp.memLp v).norm.integrable_sq
  let w : Signal := hm.toLp g
  have hw : (w : Plane → ℂ) =ᵐ[volume] g := hm.coeFn_toLp
  have ha : ang w =ᵐ[volume] ang v := by
    have hn := (Measure.measurePreserving_neg (volume : Measure Plane)).quasiMeasurePreserving
    have ht := angular_integral v hi EventuallyEq.rfl
    filter_upwards [angular_integral w hgi hw, hs,hn.tendsto_ae.eventually ht] with ξ he hξ ht'
    change ang v (-ξ) = turn⁻¹ • tr (v : Plane → ℂ) (-ξ) at ht'
    change ang w ξ = turn⁻¹ • tr (fun z => conj (v z)) ξ at he
    rw [he,tr_conj]
    calc
      _ = conj (ang v (-ξ)) := by
        rw [ht',Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]
      _ = _ := by rw [hξ,starRingEnd_self_apply]
  have he : w = v := by
    have hi' : inner ℂ (w-v) w = inner ℂ (w-v) v := by
      rw [← angular_inner,← angular_inner]
      apply integral_congr_ae
      filter_upwards [ha] with ξ hξ
      rw [hξ]
    have hz : inner ℂ (w-v) (w-v) = 0 := by rw [inner_sub_right,hi',sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rw [he] at hw
  filter_upwards [hw] with x hx
  have hp := congrArg Complex.im hx
  change (v x).im = (conj (v x)).im at hp
  rw [Complex.conj_im] at hp
  linarith

/-- The predicates used on *all* scales of the finite iteration. -/
def realTest (v : Signal) : Prop :=
  Integrable (qMass v) ∧ (∀ᵐ x ∂(volume : Measure Plane), (v x).im = 0) ∧
    ∀ᵐ x ∂(volume : Measure Plane), 5/4 ≤ ‖x‖ → v x = 0

theorem test_exists {L : ℝ → Op} {β : Plane → ℂ} {C₁ : ℝ}
    (hL : SymbolOf L β) (hc : Continuous β) (hr : ∀ ξ, β (-ξ) = conj (β ξ))
    (hb : ∀ ξ, ‖β ξ‖ ≤ 1) (hs : ∀ ξ, C₁ < ‖ξ‖ → β ξ = 0)
    (W : Plane → ℂ) (hw : ContDiff ℝ ∞ W) (hW : ∀ z, ‖W z‖ ≤ 1)
    (hout : ∀ x : Plane, 5/4 ≤ ‖x‖ → W x = 0) (hw' : ∀ x, conj (W x) = W x) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Data.Medium, ∀ h : ℝ, 0 < h → ∃ v : Signal,
      realTest v ∧ qNorm v ≤ C * quarterClosed (mediumProfile a b) (C₁/h) ∧
      ∀ᵐ z ∂(volume : Measure Plane), v z = W z * L h (contrast a b) z := by
  obtain ⟨C,hC,hq⟩ := projected_quarter hL hc hb hs W hw hout
  refine ⟨C,hC,?_⟩
  intro a b h hh
  obtain ⟨v,hv⟩ := cut_signal hw.continuous hW (L h (contrast a b))
  obtain ⟨hi,ht⟩ := hq a b h hh v hv
  obtain ⟨hint,hher⟩ := cut_hermitian hw hout hw'
    (low_hermitian hL hr hh (contrast_hermitian a b)) hv
  refine ⟨v,⟨hi,hermitian_real hint hher,?_⟩,ht,hv⟩
  filter_upwards [hv] with z hz
  intro hm
  rw [hz,hout _ hm,zero_mul]

end Helmholtz.Nontrapping.ShellGain
end

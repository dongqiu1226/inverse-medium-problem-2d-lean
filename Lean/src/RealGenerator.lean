import CloseGenerator
import Helmholtz.P1S6LinearPull

/-! main.tex §6, L2537. The uncut Weyl pairing (Zworski, chapter 4)
on ordinary bounded smooth symbols is a named external convention.
Prove its marginal and the position operator on the actual measurement
disk. No position operator identity or geometric optics estimate is
included in the pairing convention. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter FourierTransform
open scoped ContDiff InnerProduct ComplexConjugate Real SchwartzMap
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def UncutPairing (A : Op ℂ DiskOp) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ a : Slice ℂ, SymbolSequence (fun _ => 1) (fun _ => a) →
    ∀ f g : CompactTest,
      inner ℂ (insertTest f) (realOp A t a (insertTest g)) =
        (((2*π*t:ℝ)^2)⁻¹:ℝ) • ∫ z, ∫ ξ, (a (z,ξ):ℂ) * wigner f g z t ξ

theorem UncutPairing.decay {A : Op ℂ DiskOp} (w : UncutPairing A) : WignerIdentity A := by
  intro t ht a ha
  apply w t ht a
  refine ⟨ha.1,?_⟩
  intro j
  obtain ⟨c,hc⟩ := ha.2 j
  refine ⟨max 0 c,?_⟩
  intro i x
  have hx : 0 ≤ orderMinusTwo x ∧ orderMinusTwo x ≤ 1 := by
    have h : 1 ≤ orderTwo x := le_add_of_nonneg_right (sq_nonneg _)
    exact ⟨inv_nonneg.mpr (zero_le_one.trans h),inv_le_one_of_one_le₀ h⟩
  exact (hc i x).trans (mul_le_mul (le_max_right _ _) hx.2 hx.1 (le_max_left _ _))

theorem position_jets (v : ℂ → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    SymbolSequence (fun _ => 1) (fun _ => fun x : ℂ × ℂ => v x.1) := by
  let L : (ℂ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
  refine ⟨fun _ => hv.comp L.contDiff,?_⟩
  intro n
  obtain ⟨c,_,h⟩ := compact_diff hv hc n
  refine ⟨c * ‖L‖^n,?_⟩
  intro _ x
  rw [mul_one]
  exact (pull hv L n x).trans (mul_le_mul_of_nonneg_right (h n le_rfl _) (by positivity))

section
open Complex SchwartzMap
theorem wigner_marginal (f g : CompactTest) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (((2*π*t:ℝ)^2)⁻¹:ℝ) • (∫ ξ, wigner f g z t ξ) = conj (f.val z) * g.val z := by
  let u : 𝓢(ℂ,ℂ) := (window_compact f g z).toSchwartzMap (window_smooth f g z)
  let c := (2*π*t)⁻¹
  have he : wigner f g z t = fun ξ => 𝓕 u (c • ξ) := by
    funext ξ
    rw [wigner,oscillatory,SchwartzMap.fourier_coe,Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [plane,osc]
    rw [smul_eq_mul,real_inner_smul_right]
    change Complex.exp _ * window f g z y = Complex.exp _ * window f g z y
    congr 2
    unfold c
    push_cast
    have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hi : Integrable (𝓕 (⇑u)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 u).integrable
  have h := u.integrable.fourierInv_fourier_eq hi (u.continuous.continuousAt (x:=(0:ℂ)))
  rw [Real.fourierInv_eq',← SchwartzMap.fourier_coe] at h
  have h0 : (∫ ξ, 𝓕 u ξ) = u 0 := by simpa using h
  rw [he,Measure.integral_comp_smul_of_nonneg volume (fun ξ : ℂ => 𝓕 u ξ) c
    (hR:=by unfold c; positivity),Complex.finrank_real_complex,h0,smul_smul]
  have hs : ((2*π*t)^2)⁻¹ * (c^2)⁻¹ = 1 := by
    unfold c
    rw [inv_pow,inv_inv,inv_mul_cancel₀ (by positivity)]
  rw [hs,one_smul]
  change window f g z 0 = _
  simp [window]
end

theorem UncutPairing.position {A : Op ℂ DiskOp} (w : UncutPairing A) :
    Position area coordinates A := by
  intro t ht v hv hc
  change realOp A t (fun x => v x.1) = pointwise area (positionValue v hv)
  apply ContinuousLinearMap.ext
  refine congrFun (test_dense.equalizer (realOp A t (fun x => v x.1)).continuous
    (pointwise area (positionValue v hv)).continuous ?_)
  funext g
  apply test_eq test_dense
  intro f
  simp only [Function.comp_apply]
  rw [w t ht _ (position_jets v hv hc) f g,← integral_smul]
  let p := fun z : ℂ => (v z:ℂ) * (conj (f.val z) * g.val z)
  trans ∫ z, p z
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [p]
    rw [integral_const_mul, ← mul_smul_comm, wigner_marginal f g z ht]
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4, p z = 0 := by
    intro z h
    have h' : 4 < ‖z‖ := by simpa [Metric.mem_closedBall] using h
    simp [p,g.property.2 z h']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← coord_area,
    coord_embed.measurableEmbedding.integral_map,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [embed_ae area (f.val.comp coordinates),embed_ae area (g.val.comp coordinates),
    pointwise_ae area (positionValue v hv) (insertTest g)] with y hf hg hq
  rw [hq]
  simp only [insertTest, hf, hg, RCLike.inner_apply]
  change (v (coordinates y):ℂ) * (conj (f.val (coordinates y)) * g.val (coordinates y)) =
    (v (coordinates y):ℂ) * g.val (coordinates y) * conj (f.val (coordinates y))
  ring

structure ProductRules (A : Op ℂ DiskOp) (P D : CompOp ℂ DiskOp) : Prop where
  product : ∀ t : ℝ, 0 < t → ∀ a : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    ∀ f : CompactTest, ∃ g : SmoothPlane, realOp A t a (insertTest f) = Helmholtz.Instability.P1HS.sample g.val ∧
      (P t kineticSymbol a (insertTest f) : Disk → ℂ) =ᵐ[area] fun y => kinetic t g.val (coordinates y)
  multiplier : ∀ t : ℝ, 0 < t → ∀ a : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    ∀ v : ℂ → ℝ, ∀ hv : ContDiff ℝ ∞ v, HasCompactSupport v →
      P t (fun p => v p.1) a = pointwise area (positionValue v hv) ∘L realOp A t a
  dual : ∀ t : ℝ, 0 < t → ∀ a b : Slice ℂ, SymbolSequence orderMinusTwo (fun _ => a) →
    SymbolSequence orderTwo (fun _ => b) → (D t a b)† = P t b a

theorem UncutPairing.model {A : Op ℂ DiskOp} {P D : CompOp ℂ DiskOp}
    (w : UncutPairing A) (p : ProductRules A P D) :
    Position area coordinates A ∧ WeylDefinitions A P D :=
  ⟨w.position,w.decay,p.product,p.multiplier,p.dual⟩

end Helmholtz.Instability.P1HS.Cone
end

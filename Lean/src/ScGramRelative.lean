import ScTwoTimes

/-!
Lemma 4.6 relative to Lemmas 4.2–4.4 and equation (903).
No product estimate, operator boundedness for the density
product, or long-time estimate is an input to the theorem.
The final cross bound is lemma_4_6_cross.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {a b h : ℝ} {χ : ℝ → ℝ} {R U : FieldPair} {M N : Signal →L[ℂ] BandData a b}

def gramOperator (h : ℝ) (M N : Signal →L[ℂ] BandData a b) : Op :=
  ((gramScale h:ℂ)⁻¹) • ((adjoint M).comp N)

theorem gram_acts (hh : 0 < h) (hm : measuresRows χ R M) (hn : measuresRows χ U N) :
    kernelAction (gramOperator h M N) (productKernel a b h χ R U) := by
  obtain ⟨r,hv,hr⟩ := hm
  obtain ⟨s,hw,hs⟩ := hn
  have heq := physical_gram hv hw
  rw [adjoint_adjoint] at heq
  unfold gramOperator
  apply equal_kernel (scale_kernel heq _)
  intro x y
  rw [product_pointwise hh hr hs,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (scale_pos hh).ne')]

theorem profile_on_positive (hχ : Continuous χ)
    (h0 : ∀ E, E ≤ 0 → ∀ᶠ t in 𝓝 E, χ t = 0)
    (h₁ : ∀ p : Plane × ℝ, 0 < p.2 → ContinuousAt (fun z : Plane × ℝ ↦ R.1 z.2 z.1) p)
    (h₂ : ∀ p : Plane × ℝ, 0 < p.2 → ContinuousAt (fun z : Plane × ℝ ↦ R.2 z.2 z.1) p) :
    Continuous (bandProfile χ R) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : 0 < p.2
  · have ht := tensor_continuous.continuousAt.comp
      ((h₁ p hp).prodMk (h₂ p hp))
    exact (Complex.continuous_ofReal.comp (hχ.comp continuous_snd)).continuousAt.smul
      ((continuous_const (y := (((2*Real.pi:ℝ):ℂ)⁻¹))).continuousAt.smul ht)
  have he : bandProfile χ R =ᶠ[𝓝 p] (fun _ ↦ (0:TwoAngles)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually (h0 _ (le_of_not_gt hp))]
      with q hq
    simp [bandProfile,hq]
  exact continuousAt_const.congr he.symm

def testCost (K C A D J T : ℝ) (S : Set Plane) (a b : ℝ) :=
  diagonalCost (K + twoLoss a b A (timeCap T D C)) C J T S

theorem lemma_4_6_relative (pair : BilinearPlancherel)
    {m f : Fn} {Z : Set Phase} {C₀ ρ c τ : ℝ}
    (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hb : Bounds m C₀) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, 0 < sampledEnergy m z)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hτ : 0 < τ)
    (T : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ S : Set Plane, IsCompact S →
      ∀ K C A D J : ℝ, 0 ≤ K → 0 ≤ C → 0 ≤ A → 0 ≤ D → 0 ≤ J →
      ∀ a b h : ℝ, 0 < h → h ≤ 1 → ∀ χ «ω» α : ℝ → ℝ,
      ∀ R : FieldPair, Continuous (bandProfile χ R) →
      (∀ x ∉ S, ∀ E, R.1 E x = 0) →
      Continuous «ω» → Continuous α →
      (∀ t ∉ Icc (-T) T, «ω» t = 0) → (∀ t, «ω» (-t) = «ω» t) →
      (∀ t ∈ Icc (-T) T, |«ω» t| ≤ D) →
      (∀ t ∈ Icc (-T) T, |t| < τ → α t = 1) →
      (∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ J) →
      ∀ x ∈ Z, ∀ F G : Set Phase,
      F ⊆ Metric.closedBall x d → G ⊆ Metric.closedBall x d →
      ∀ W V : Kernel, joint W → joint V → (∀ t, supportedPair S (W t)) →
      (∀ t ∈ Icc (-T) T, ¬ FlowNear m d t F G → ∀ x y, ‖W t x y‖ ≤ C*h) →
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2) →
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2) →
      windowLoss a b h 0 A χ «ω» R.1 R.1 W → windowLoss a b h 0 A χ «ω» R.2 R.2 V →
      ∀ Q : Op, kernelAction Q (piece h T (shortWeight «ω» α) W V) → ‖Q‖ ≤ K →
      ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ R M ∧
        kernelAction (gramOperator h M M) (productKernel a b h χ R R) ∧
        ‖M‖ ≤ (4*Real.pi*h)*Real.sqrt (testCost K C A D J T S a b) := by
  obtain ⟨d,hp,hu⟩ := lemma_4_6_diagonal hf hd hb hflat hk hx he hc hv hτ T
  refine ⟨d,hp,?_⟩
  intro S hs K C A D J hK hC hA hD hJ a b h hh hle χ «ω» α R hR hS hω ha
    hsupport heven hcap hleft hweight x hX F G hF hG W V hW hV hcomp hprop h₁ h₂
    h₃ h₄ Q hq hshort
  let L := twoLoss a b A (timeCap T D C)
  have hL : 0 ≤ L := two_loss_nn _ _ hA (time_cap_nn _ hD hC)
  have htime (x y : Plane) : ‖productKernel a b h χ R R x y -
        piece h T (wholeWeight «ω») W V x y‖ ≤ K+L := by
    have h := two_times pair hh hle le_rfl hA hC hD hR hR hW hV hω
      hsupport heven hcap h₁ h₂ h₃ h₄ x y
    rw [Real.rpow_zero,mul_one] at h
    exact h.trans (le_add_of_nonneg_left hK)
  obtain ⟨M,hM⟩ := create_measurement a b hR hs (fun x hx E ↦ Or.inl (hS x hx E))
  have hp' := gram_acts hh hM hM
  have hnorm := hu S hs (K+L) C J (add_nonneg hK hL) hC hJ a b h hh χ «ω» α R
    hR hS hω ha hleft hweight x hX F G hF hG W V hW hV hcomp hprop h₂ htime
    (gramOperator h M M) Q hp' hq (hshort.trans (le_add_of_nonneg_right hL))
  exact ⟨M,hM,hp',hnorm.2 M hM⟩

#print axioms gram_acts
#print axioms profile_on_positive
#print axioms lemma_4_6_relative

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

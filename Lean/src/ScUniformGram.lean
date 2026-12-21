import ScAngleChoice

/-!
Lemma 4.6 in the notation of the actual masks. The time
depends on the original angular gap and momentum annulus.
The support size is uniform over the compact reference family.
Either coefficient can be used as the first one.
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


def commonAngle (r B k : ℝ) (f g : Phase → ℝ) : Prop :=
  ∀ x p q : Plane, (x,p) ∈ tsupport f → (x,q) ∈ tsupport g →
    ‖p‖ ∈ Icc r B ∧ ‖q‖ ∈ Icc r B ∧ k ≤ ‖unitDir p + unitDir q‖

theorem mask_outside {S : Set Plane} (h : ℝ) (κ : SpatialKernel)
    {g : Phase → ℝ} (mg : ∀ z ∈ tsupport g, z.1 ∈ S)
    (n : Fn) (u : ResolvingRows) {x : Plane} (hx : x ∉ S) (E : ℝ) :
    maskRow h κ (spatialPatch g) n u E x = 0 := by
  refine masked_zero h κ (spatialPatch g) n u x rfl ?_ E
  intro ξ
  change g (x,ξ) = 0
  by_contra hn
  exact hx (mg (x,ξ) (subset_closure (show (x,ξ) ∈ Function.support g from hn)))

/-- An arbitrary positive time, to be taken smaller if required by
the short-time estimate. The radius is chosen after the time. -/
theorem family_gram_at (pair : BilinearPlancherel)
    {𝒩 : Set Fn} {Z : Set Phase} {C₀ ρ r B k : ℝ}
    (hK : compactC1 𝒩) (hf : ∀ m ∈ 𝒩, CompleteFlow m)
    (hd : ∀ m ∈ 𝒩, ContDiff ℝ 1 m) (hb : ∀ m ∈ 𝒩, Bounds m C₀)
    (hρ : 1 < ρ) (flat : ∀ m ∈ 𝒩, flatOutside m ρ)
    (hl : ∀ m ∈ 𝒩, LocalPotential m)
    (hz : IsCompact Z) (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    {τ : ℝ} (ht : 0 < τ) (T : ℝ) :
    0 < τ ∧ ∃ d : ℝ, 0 < d ∧
    ∀ S : Set Plane, IsCompact S → ∀ K C A D J : ℝ,
    0 ≤ K → 0 ≤ C → 0 ≤ A → 0 ≤ D → 0 ≤ J →
    ∀ a b : ℝ, ∃ L : ℝ, 0 < L ∧
    ∀ n ∈ 𝒩, ∀ m m' : Fn, C1Close m n d → ContDiff ℝ 1 m →
    ∀ x ∈ Z, ∀ f g : Phase → ℝ, commonAngle r B k f g →
    tsupport f ⊆ Metric.closedBall x d → (∀ z ∈ tsupport f, z.1 ∈ S) →
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ κ : SpatialKernel, ∀ u v : ResolvingRows,
    let R := maskPair h κ (spatialPatch f,spatialPatch g) m m' u v
    ∀ χ «ω» α : ℝ → ℝ, Continuous (bandProfile χ R) →
    Continuous «ω» → Continuous α → (∀ t ∉ Icc (-T) T, «ω» t = 0) →
    (∀ t, «ω» (-t) = «ω» t) → (∀ t ∈ Icc (-T) T, |«ω» t| ≤ D) →
    (∀ t ∈ Icc (-T) T, |t| < τ → α t = 1) →
    (∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ J) →
    ∀ W V : Kernel, joint W → joint V → (∀ t, supportedPair S (W t)) →
    (∀ t ∈ Icc (-T) T, ¬ FlowNear m d t (tsupport f) (tsupport f) →
      ∀ x y, ‖W t x y‖ ≤ C*h) →
    (∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2) →
    (∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2) →
    windowLoss a b h 0 A χ «ω» R.1 R.1 W → windowLoss a b h 0 A χ «ω» R.2 R.2 V →
    (commonAngle r B k f g →
      ∃ Q : Op, kernelAction Q (piece h T (shortWeight «ω» α) W V) ∧ ‖Q‖ ≤ K) →
    ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ R M ∧
      kernelAction (gramOperator h M M) (productKernel a b h χ R R) ∧
      ‖M‖ ≤ (4*Real.pi*h)*L := by
  obtain ⟨d,hp,hmiss⟩ := family_phase_miss_near hK hf hd hb hρ flat hl hz hx he ht T
  refine ⟨ht,d,hp,?_⟩
  intro S hs K C A D J hK' hC hA hD hJ a b
  let X := twoLoss a b A (timeCap T D C)
  let Y := diagonalCost (K+X) C J T S
  have hX : 0 ≤ X := two_loss_nn _ _ hA (time_cap_nn _ hD hC)
  refine ⟨Real.sqrt Y + 1,by positivity,?_⟩
  intro n hn m m' hm hdm x hx' f g hang hbox hproj h hh hle κ u v
  intro R χ «ω» α hR hω ha hsupport heven hcap hleft hweight W V hW hV hcomp
    hprop h₁ h₂ h₃ h₄ hshort
  have hS (y : Plane) (hy : y ∉ S) (E : ℝ) : R.1 E y = 0 :=
    mask_outside h κ hproj m u hy E
  obtain ⟨M,hM⟩ := create_measurement a b hR hs (fun y hy E ↦ Or.inl (hS y hy E))
  have hp' := gram_acts hh hM hM
  obtain ⟨Q,hq,hQ⟩ := hshort hang
  have hm' (t : ℝ) (ht : τ ≤ |t|) (ht' : |t| ≤ T) :=
    hmiss n hn m hm hdm x hx' t ht ht' _ _ hbox hbox
  have hlong := diagonal_from_miss hh hC hJ hω ha hleft hweight hW hV hm' hprop h₂
  have htime (x y : Plane) : ‖productKernel a b h χ R R x y -
        piece h T (wholeWeight «ω») W V x y‖ ≤ K+X := by
    have h' := two_times pair hh hle le_rfl hA hC hD hR hR hW hV hω
      hsupport heven hcap h₁ h₂ h₃ h₄ x y
    rw [Real.rpow_zero,mul_one] at h'
    exact h'.trans (le_add_of_nonneg_left hK')
  have hnorm : ‖gramOperator h M M‖ ≤ Y :=
    diagonal_product hh (add_nonneg hK' hX) hJ hR hs hS hω ha hW hV hcomp
      hp' hq (hQ.trans (le_add_of_nonneg_right hX)) htime hlong
  refine ⟨M,hM,hp',?_⟩
  exact (norm_factor hh (diagonal_cost_nonneg (add_nonneg hK' hX) hJ S C T)
    hM hp' hnorm).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity))

theorem family_gram (pair : BilinearPlancherel)
    {𝒩 : Set Fn} {Z : Set Phase} {C₀ ρ r B k : ℝ}
    (hK : compactC1 𝒩) (hf : ∀ m ∈ 𝒩, CompleteFlow m)
    (hd : ∀ m ∈ 𝒩, ContDiff ℝ 1 m) (hb : ∀ m ∈ 𝒩, Bounds m C₀)
    (hρ : 1 < ρ) (flat : ∀ m ∈ 𝒩, flatOutside m ρ)
    (hl : ∀ m ∈ 𝒩, LocalPotential m)
    (hz : IsCompact Z) (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hr : 0 < r) (hk : 0 < k) (hC₀ : 0 < C₀) (T : ℝ) :
    let τ := angleTime r B k C₀
    0 < τ ∧ ∃ d : ℝ, 0 < d ∧
    ∀ S : Set Plane, IsCompact S → ∀ K C A D J : ℝ,
    0 ≤ K → 0 ≤ C → 0 ≤ A → 0 ≤ D → 0 ≤ J →
    ∀ a b : ℝ, ∃ L : ℝ, 0 < L ∧
    ∀ n ∈ 𝒩, ∀ m m' : Fn, C1Close m n d → ContDiff ℝ 1 m →
    ∀ x ∈ Z, ∀ f g : Phase → ℝ, commonAngle r B k f g →
    tsupport f ⊆ Metric.closedBall x d → (∀ z ∈ tsupport f, z.1 ∈ S) →
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ κ : SpatialKernel, ∀ u v : ResolvingRows,
    let R := maskPair h κ (spatialPatch f,spatialPatch g) m m' u v
    ∀ χ «ω» α : ℝ → ℝ, Continuous (bandProfile χ R) →
    Continuous «ω» → Continuous α → (∀ t ∉ Icc (-T) T, «ω» t = 0) →
    (∀ t, «ω» (-t) = «ω» t) → (∀ t ∈ Icc (-T) T, |«ω» t| ≤ D) →
    (∀ t ∈ Icc (-T) T, |t| < τ → α t = 1) →
    (∀ t ∈ Icc (-T) T, |longWeight «ω» α t| ≤ J) →
    ∀ W V : Kernel, joint W → joint V → (∀ t, supportedPair S (W t)) →
    (∀ t ∈ Icc (-T) T, ¬ FlowNear m d t (tsupport f) (tsupport f) →
      ∀ x y, ‖W t x y‖ ≤ C*h) →
    (∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2) →
    (∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2) →
    windowLoss a b h 0 A χ «ω» R.1 R.1 W → windowLoss a b h 0 A χ «ω» R.2 R.2 V →
    (commonAngle r B k f g →
      ∃ Q : Op, kernelAction Q (piece h T (shortWeight «ω» α) W V) ∧ ‖Q‖ ≤ K) →
    ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ R M ∧
      kernelAction (gramOperator h M M) (productKernel a b h χ R R) ∧
      ‖M‖ ≤ (4*Real.pi*h)*L := by
  exact family_gram_at (r := r) (B := B) (k := k) pair hK hf hd hb hρ flat hl
    hz hx he (angle_time_pos hr hk hC₀ B) T

#print axioms mask_outside
#print axioms family_gram_at
#print axioms family_gram

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

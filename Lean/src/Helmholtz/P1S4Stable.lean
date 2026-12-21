import Helmholtz.P1S4Energy
import Helmholtz.P1S4Jet
import Helmholtz.P1S4Approx

/-! Lemmas 4.2 and 4.7, C. A C¹ comparison on one compact spatial
set suffices for all perturbed trajectories in a fixed bounded window
with positive initial momentum. The estimate does not require any
modulus for the perturbed Hamiltonian or a second derivative of a. -/
noncomputable section
open Set Filter Helmholtz.Interfaces
open scoped Topology
namespace Helmholtz.P1S4Stable

theorem compact
    (m : ℝ → Data.Plane → ℝ) (hu : LimitUniqueness m)
    (σ : ℕ → ℝ) (a : Data.Plane → ℝ)
    (hσ : Tendsto σ atTop (𝓝[>] 0)) (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x)
    (hc : ∀ K : Set Data.Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (σ j) x - a x| + ‖fderiv ℝ (m (σ j)) x - fderiv ℝ a x‖ < ε)
    (Φ : ℝ → Pair → Pair) (hΦ : Continuous (Function.uncurry Φ))
    (hf : ∀ z, Trajectory a z (fun t => Φ t z))
    {c D R T r ε : ℝ} (hc' : 0 < c) (hT : 0 ≤ T) (hr : 0 < r) (he : 0 < ε) :
    ∃ (S : Set Data.Plane) (δ : ℝ), IsCompact S ∧ 0 < δ ∧
      ∀ b : Data.Plane → ℝ, Differentiable ℝ b → (∀ x, c ≤ b x) → (∀ x, b x ≤ D) →
      (∀ x ∈ S, |b x - a x| + ‖fderiv ℝ b x - fderiv ℝ a x‖ < δ) →
      ∀ z : Pair, ‖z‖ ≤ R → r ≤ ‖z.2‖ → ∀ u, Trajectory b z u →
      ∀ t, |t| ≤ T → dist (u t) (Φ t z) ≤ ε/2 := by
  let P := Real.sqrt (R^2/c*D)
  let K := Metric.closedBall (0:Pair) (max (2/c * P * T + R) P)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hy := P1S4Jet.continuous ha hp
  obtain ⟨B,ω,hB,hY,hw,ho,hz,hm⟩ := P1S4Jet.modulus hk (Hamilton a) hy
  obtain ⟨d,hd,hdep⟩ := P1S4Approx.dependence m hu σ a hσ ha hp hc Φ hΦ hf hy hw ho hz hk
    hT hB hr he hY hm
  obtain ⟨δ,hδ,hclose⟩ := P1S4Jet.closeness hk ha hp hd
  refine ⟨Prod.fst '' K,δ,hk.image continuous_fst,hδ,?_⟩
  intro b hb hl hh hj z hz' hpos u hu' t ht
  have hch (x : Pair) (hx : x ∈ K) : ‖Hamilton b x - Hamilton a x‖ ≤ d :=
    hclose b x hx (hj _ ⟨x,hx,rfl⟩)
  have huK (s : ℝ) (hs : |s| ≤ T) : u s ∈ K :=
    P1S4Energy.compact_control hb hc' hl hh hz' hu' hs
  have H := hdep (Hamilton b) hch u hu'.2 huK (by rwa [hu'.1]) t ht
  rwa [hu'.1] at H

theorem along
    (m : ℝ → Data.Plane → ℝ) (hu : LimitUniqueness m)
    (σ : ℕ → ℝ) (a : Data.Plane → ℝ)
    (hσ : Tendsto σ atTop (𝓝[>] 0)) (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x)
    (hc : ∀ K : Set Data.Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (σ j) x - a x| + ‖fderiv ℝ (m (σ j)) x - fderiv ℝ a x‖ < ε)
    (Φ : ℝ → Pair → Pair) (hΦ : Continuous (Function.uncurry Φ))
    (hf : ∀ z, Trajectory a z (fun t => Φ t z))
    (hs : Smoothing m) (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {R T r ε : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : Pair, ‖z‖ ≤ R → r ≤ ‖z.2‖ →
      ∀ t, |t| ≤ T → dist (Ψ (σ j) t z) (Φ t z) ≤ ε/2 := by
  obtain ⟨c,D,hc',_,hm⟩ := hs.1
  obtain ⟨S,δ,hS,hδ,hcompact⟩ := compact m hu σ a hσ ha hp hc Φ hΦ hf
    (D:=D) (R:=R) hc' hT hr he
  filter_upwards [hσ.eventually hm,hσ.eventually hΨ,hc S hS δ hδ] with j hj ht hnear
  intro z hz hpos t ht'
  exact hcompact (m (σ j)) (hj.1.differentiable (by simp))
    (fun x => (hj.2 x).1) (fun x => (hj.2 x).2) hnear z hz hpos _ (ht z) t ht'

#print axioms compact
#print axioms along
end Helmholtz.P1S4Stable
end

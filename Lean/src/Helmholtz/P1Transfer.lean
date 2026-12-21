import Helmholtz.P1Segment
import Helmholtz.Interfaces

/-! Lemma 4.2, 845–891, C. Apply the discrete proof to the actual
Hamiltonian and the separation relation of Interfaces. Continuity
of the limiting flow and closeness of the two flows are explicit
premises. Neither a grid exclusion nor a graph norm estimate is used
as input. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Polygon
open scoped Topology
namespace Helmholtz.P1Transfer

def separated (Φ : ℝ → Pair → Pair) (r ε : ℝ) : Set (ℝ × Pair × Pair) :=
  {p | r ≤ ‖p.2.1.2‖ ∧ ε/2 ≤ dist (Φ p.1 p.2.1) p.2.2}

theorem closed {Φ : ℝ → Pair → Pair} (h : Continuous (Function.uncurry Φ))
    (r ε : ℝ) : IsClosed (separated Φ r ε) := by
  unfold separated
  have hl : IsClosed {p : ℝ × Pair × Pair | r ≤ ‖p.2.1.2‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hr : IsClosed {p : ℝ × Pair × Pair | ε/2 ≤ dist (Φ p.1 p.2.1) p.2.2} := by
    apply isClosed_le continuous_const
    have he : Continuous (fun p : ℝ × Pair × Pair => Φ p.1 p.2.1) :=
      h.comp (show Continuous (fun p : ℝ × Pair × Pair => (p.1,p.2.1)) by fun_prop)
    exact he.dist (by fun_prop)
  exact hl.inter hr

theorem uniform_exclusion
    (m : ℝ → Data.Plane → ℝ) (hu : LimitUniqueness m)
    (σ : ℕ → ℝ) (a : Data.Plane → ℝ)
    (hσ : Tendsto σ atTop (𝓝[>] 0)) (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x)
    (hc : ∀ K : Set Data.Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (σ j) x - a x| + ‖fderiv ℝ (m (σ j)) x - fderiv ℝ a x‖ < ε)
    (Φ : ℝ → Pair → Pair) (hΦ : Continuous (Function.uncurry Φ))
    (hf : ∀ z, Trajectory a z (fun t => Φ t z))
    (hy : Continuous (Hamilton a))
    {ω : ℝ → ℝ} (hw : Monotone ω) (ho : ContinuousAt ω 0) (hz : ω 0 = 0)
    {K : Set Pair} (hk : IsCompact K) {T B C r ε : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 < r) (he : 0 < ε)
    (hb : ∀ x ∈ K, ‖Hamilton a x‖ ≤ B)
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ∀ u : ℕ → Pair,
      (∀ k ≤ mesh t d, u k ∈ K) →
      (∀ k < mesh t d,
        ‖u (k+1) - u k - (t/(mesh t d:ℝ)) • Hamilton a (u k)‖ ≤ C*(d^2+d*ω (C*d))) →
      r ≤ ‖(u 0).2‖ →
      ∀ (Ψ : ℝ → ℝ → Pair → Pair) (b c : Kernel) (χ : ℝ → ℝ) (h : ℝ),
      separatedAt m Ψ b c χ ε h t →
      (∃ y ∈ tsupport (c h), dist (u 0) y < ε) →
      (∃ y ∈ tsupport (b h), dist (u (mesh t d)) y < ε) →
      (∃ E ∈ tsupport χ, |‖(u 0).2‖^2 / m h (u 0).1 - E| < ε) →
      dist (Ψ h t (u 0)) (Φ t (u 0)) ≤ ε/2 → False := by
  have hsep : ∀ (t : ℝ) (u : ℝ → Pair), |t| ≤ T →
      (∀ s ∈ Icc (0:ℝ) 1, u s ∈ K) →
      (∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Hamilton a (u s)) (Icc 0 1) s) →
      (t,u 0,u 1) ∉ separated Φ r ε := by
    intro t u _ _ hd hbad
    have hpos : 0 < ‖(u 0).2‖ := hr.trans_le hbad.1
    have huniq := hu σ a hσ ha hp hc (u 0)
      (div_pos (pow_pos hpos 2) (hp _))
    have heq := P1Segment.endpoint (Hamilton a) Φ (fun z => (hf z).1)
      (fun z => (hf z).2) u t hd
      (fun w hw hder s => congrFun (huniq.unique (show Trajectory a (u 0) w from
        ⟨hw,hder⟩) (hf (u 0))) s)
    have hdist : ε/2 ≤ dist (Φ t (u 0)) (u 1) := hbad.2
    rw [heq,dist_self] at hdist
    linarith
  filter_upwards [exclude hy hw ho hz hk hT hB hC hb hm (closed hΦ r ε) hsep] with d hx
  intro t ht u hK hstep h0 Ψ b c χ h hsep' hin hout henergy hnear
  have hfar := hsep' _ _ hin hout henergy
  have htri := dist_triangle (Ψ h t (u 0)) (Φ t (u 0)) (u (mesh t d))
  exact hx t ht u hK hstep ⟨h0,show ε/2 ≤ dist (Φ t (u 0)) (u (mesh t d)) by
    linarith only [hnear,htri,hfar]⟩

#print axioms closed
#print axioms uniform_exclusion
end Helmholtz.P1Transfer
end


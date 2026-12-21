import ShellTail

/-!
Proposition 4.1, line 1294 and the remaining elimination step.
Remove the cutoff profile and radial mass assumptions in physical_shell.
The weak measurement and geometric hypotheses remain explicit.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory
open scoped ContDiff

variable {ι : Type*} [PseudoMetricSpace ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem plane_dilation : PlaneDilation := by
  intro h hh u
  have hd := Measure.integral_comp_smul (volume : Measure Plane) u h
  simpa [Plane,Complex.real_smul,abs_of_pos hh,abs_of_nonneg (sq_nonneg h)] using! hd

/-- The only remaining general Fourier input is L² inversion when
the spectral representative is integrable. -/
theorem indexed_shell_after_fourier {I : Type*} {κ : Type*} [PseudoMetricSpace κ]
    (code : I → κ) {steps : ℕ}
    (hinv : InverseL1 physicalFrame)
    (U P : ℝ → L2Op) (L : I → ℝ → L2Op)
    {φ ℓ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ)
    (hφ₀ : (0 : Plane) ∉ tsupport φ)
    (hp : Acts physicalFrame P φ) (hu : Acts physicalFrame U ℓ)
    (hℓ : ∀ ξ, ‖ξ‖ ∈ Icc (1:ℝ) 2 → ℓ ξ = 1)
    (G : Set (Triple κ)) (hk : IsCompact G)
    (v : κ → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {l r γ B d K H a b α β : ℝ}
    (hγ : 0 < γ) (gap : r-l < (steps:ℝ)*γ) (hb : 0 ≤ B) (hd : 0 < d) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (ha : 0 < a) (hab : a < b)
    (bounds : ∀ i x, v i x ∈ Icc l r) (rise : ∀ p ∈ G, 4*γ ≤ gain v p)
    (hL : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hU : ∀ h : ℝ, 0 < h → ‖U h‖ ≤ K)
    (hoff : IndexedOffGraph (q := 1) code G (fun i h _ => L i h))
    (f : I → Signal) (V : I → ℝ)
    (R : I → ℝ → Signal) (e : I → ℝ → ℝ) (y : I → ℝ → E)
    (z : I → ℝ → Signal → ℝ → E)
    (hn : ∀ i, 0 ≤ V i)
    (hi : ∀ i, ∀ A A' : ℝ, 0 < A → IntegrableOn (fun k => e i k^2) (Icc A A'))
    (hy : ∀ i k, 0 < k → ‖y i k‖ ≤ |e i k|)
    (hr : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ H*h^β * V i)
    (test : ∀ i h, 0 < h → h < d → ∀ w : Signal,
      IntegrableOn (fun k => ‖z i h w k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z i h w k‖^2) ≤ (H*h^α*‖w‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z i h w k) (y i k)) (Icc (a/h) (b/h)) ∧
      inner ℂ w (U h (f i) + L i h (P h (f i)) - R i h) =
        ∫ k in Icc (a/h) (b/h), inner ℂ (z i h w k) (y i k)) :
    ∃ A B' C : ℝ, 0 < A ∧ A < B' ∧ 0 < C ∧
      ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖U h (f i)‖ ≤ C * (h^α * band (e i) A B' h + h^β * V i) +
          C' * h^M * ‖f i‖ := by
  obtain ⟨W,hw,wt⟩ := plane_tail
  exact physical_indexed_shell code U P L hφ hφk hφ₀ hp hu hℓ
    (physical_profiles hinv plane_dilation φ) hw wt G hk v hv
    hγ gap hb hd hK hH ha hab bounds rise hL hU hoff f V R e y z hn hi hy hr test

theorem shell_after_fourier (hinv : InverseL1 physicalFrame)
    (U P : ℝ → L2Op) (L : ι → ℝ → L2Op)
    {φ ℓ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ)
    (hφ₀ : (0 : Plane) ∉ tsupport φ)
    (hp : Acts physicalFrame P φ) (hu : Acts physicalFrame U ℓ)
    (hℓ : ∀ ξ, ‖ξ‖ ∈ Icc (1:ℝ) 2 → ℓ ξ = 1)
    (G : Set (Triple ι)) (hk : IsCompact G)
    (v : ι → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {l r τ c B d K H a b α β : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 < d) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (ha : 0 < a) (hab : a < b)
    (bounds : ∀ i x, v i x ∈ Icc l r) (traces : ∀ p ∈ G, ConformalTrace v τ c p)
    (hL : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hU : ∀ h : ℝ, 0 < h → ‖U h‖ ≤ K)
    (hoff : OffGraph (q := 1) G (fun i h _ => L i h))
    (f : ι → Signal) (V : ι → ℝ)
    (R : ι → ℝ → Signal) (e : ι → ℝ → ℝ) (y : ι → ℝ → E)
    (z : ι → ℝ → Signal → ℝ → E)
    (hn : ∀ i, 0 ≤ V i)
    (hi : ∀ i, ∀ A A' : ℝ, 0 < A → IntegrableOn (fun k => e i k^2) (Icc A A'))
    (hy : ∀ i k, 0 < k → ‖y i k‖ ≤ |e i k|)
    (hr : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ H*h^β * V i)
    (test : ∀ i h, 0 < h → h < d → ∀ w : Signal,
      IntegrableOn (fun k => ‖z i h w k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z i h w k‖^2) ≤ (H*h^α*‖w‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z i h w k) (y i k)) (Icc (a/h) (b/h)) ∧
      inner ℂ w (U h (f i) + L i h (P h (f i)) - R i h) =
        ∫ k in Icc (a/h) (b/h), inner ℂ (z i h w k) (y i k)) :
    ∃ A B' C : ℝ, 0 < A ∧ A < B' ∧ 0 < C ∧
      ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖U h (f i)‖ ≤ C * (h^α * band (e i) A B' h + h^β * V i) +
          C' * h^M * ‖f i‖ := by
  obtain ⟨steps,γ,_,hγ,gap,rise⟩ := order_from_traces (a := l) (b := r) G v hτ hc traces
  exact indexed_shell_after_fourier id hinv U P L hφ hφk hφ₀ hp hu hℓ G hk v hv
    hγ gap hb hd hK hH ha hab bounds rise hL hU hoff f V R e y z hn hi hy hr test

#print axioms plane_dilation
#print axioms indexed_shell_after_fourier
#print axioms shell_after_fourier

end Helmholtz.Nontrapping.EscapeGraph
end

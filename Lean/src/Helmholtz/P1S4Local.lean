import Helmholtz.P1S4Kernel
import Helmholtz.P1S4Propagate

/-! Lemma 4.2, lines 845–898, C. Shared parameter order for tube
propagation and kernel regularization. Mesh and box cardinality are
fixed before any requested power or number of nested cutoffs. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Polygon Helmholtz.P1S4Propagate
open Helmholtz.P1S4Kernel Helmholtz.P1S4Sandwich
open scoped Topology
namespace Helmholtz.P1S4Local

def Prepared (m : ℝ → Data.Plane → ℝ) (a : Data.Plane → ℝ)
    (Φ : ℝ → Pair → Pair) (ω : ℝ → ℝ) (K : Set Pair) (T C r ε : ℝ)
    (Ψ : ℝ → ℝ → Pair → Pair) (b c : Kernel) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op) : Prop :=
  ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ j : ℕ, ∀ N : ℕ, ∃ H D : ℝ, 0 ≤ H ∧ 0 < D ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε h t →
      (∀ z ∈ K, start m c χ r ε h z → dist (Ψ h t z) (Φ t z) ≤ ε/2) ∧
      ∃ (F V : ℕ → Op) (P : Fin j → Op) (W : Op), A h t = W * F (mesh t d) ∧
        Nonempty (Frame (start m c χ r ε h) (goal b ε h) (retained (Hamilton a) ω C t d)
          K t d h H D N F V P W)

theorem rapid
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
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖)

    (Ψ : ℝ → ℝ → Pair → Pair) (b c : Kernel) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op)
    (hprep : Prepared m a Φ ω K T C r ε Ψ b c χ A) :
    Rapid A (separatedAt m Ψ b c χ ε) T := by
  have hex := P1Transfer.uniform_exclusion m hu σ a hσ ha hp hc Φ hΦ hf hy hw ho hz
    hk hT hB hC hr he hb hm
  obtain ⟨d,hexcl,hd',hd⟩ := (hex.and (hprep.and self_mem_nhdsWithin)).exists
  obtain ⟨j,hj⟩ := hd'
  intro N
  obtain ⟨H,D,hH,hD,hdata⟩ := hj N
  let L := total H D d T N (Fintype.card (Fin j))
  have hL : 0 ≤ L := mul_nonneg (P1S4Chain.cost_nonneg hH _ _) (P1S4TubeOps.loss_pos hD _ _).le
  refine ⟨1+L,by positivity,?_⟩
  filter_upwards [hdata,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh' hh h1
  intro t ht hs
  obtain ⟨hne,F,V,P,W,hA,⟨f⟩⟩ := hh' t ht hs
  rw [hA]
  have ht' : ‖W * F (mesh t d)‖ ≤ L*h^(N:ℝ) := by
    apply frame_bound hd ht hh (le_of_lt h1) hH hD F V P W f
    intro u hK hstep hin hout
    exact hexcl t ht u hK hstep hin.1 Ψ b c χ h hs hin.2.1 hout hin.2.2
      (hne _ (hK 0 (Nat.zero_le _)) hin)
  rw [Real.rpow_natCast] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
    (pow_nonneg (le_of_lt hh) _))

theorem bounds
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
    (hm : ∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖)

    (Ψ : ℝ → ℝ → Pair → Pair) (b c : Kernel) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op)
    (hprep : Prepared m a Φ ω K T C r ε Ψ b c χ A)
    (U W : ℝ → ℝ → Pair → ℂ) (S : Set Pair)
    (hun : ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ (r : Data.Plane → Row)
      (u : Data.Plane → State), (∀ x, ‖r x‖ ≤ D/h) ∧ (∀ y, ‖u y‖ ≤ D/h) ∧
      ∀ t, |t| ≤ T → ∃ V : Op, ‖V‖ ≤ 1 ∧ ∀ x : Pair, U h t x = r x.1 (V (u x.2)))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε h t →
      ∀ j, Nonempty (Regular (W h t) (A h t) j))
    (hreg : ∀ j : ℕ, ∃ (D : ℝ) (p : ℕ), 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε h t → ∃ R : Regular (W h t) (A h t) j, Bounds R S D h p) :
    PropagationBounds U W (separatedAt m Ψ b c χ ε) S T := by
  exact transfer U W A _ S T (rapid m hu σ a hσ ha hp hc Φ hΦ hf hy hw ho hz hk hT hB hC hr
    he hb hm Ψ b c χ A hprep) hun hs hreg

#print axioms bounds
#print axioms rapid
end Helmholtz.P1S4Local
end

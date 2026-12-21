import NextA1Comparison

/-! The polynomial budget for one spatial box is U=A h^{-2}.
Screening promotes this to U^5 and its small threshold to U^4 G.
Thus choosing G=D h^{61} leaves exactly h^3 after the five losses.
All choices precede the time, point and the two test functions. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4RawProp
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Motion)
open scoped Real ContDiff

variable {m n : ℝ → Plane → ℝ} {Z : Set Phase} {r T ε : ℝ} {w : Fn}

private theorem instant_powers {h A D : ℝ} (hh : 0 < h) :
    let U := A*(h^2)⁻¹
    let G := D*h^61
    U^5 = A^5*(h^10)⁻¹ ∧ U^4*G = A^4*D*h^53 ∧
    (U^5)^5*(U^4*G) = A^29*D*h^3 := by
  dsimp only
  constructor
  · rw [mul_pow,inv_pow,← pow_mul]
  constructor <;> field_simp <;> ring

set_option maxHeartbeats 1200000 in
theorem instant_triplet (hc : Calculus) (H : ChainReady w Z T r) (hT : 0 ≤ T)
    (M : Motion m) (N : Motion n)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w r ∧ C1Close (n h) w r)
    (u : Causal.Shape) (he : 0 < ε) (hε : 8*π*ε < r)
    {ι : Type} [Fintype ι] (K : ι → Triplet m n Z r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i x (t : Times),
      (∀ j, |t j| ≤ T) → 0 ≤ t 1 → ∀ q v : Signal,
      ‖(K i).term h x t 1 (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v)‖ ≤
        C*h^3*‖q‖*‖v‖ := by
  obtain ⟨A₁,_,h₁⟩ := P1S4RawProp.finite (R:=fun i => (K i).Screen H.pos T)
    (fun i => (K i).screens hc M N hT H.pos)
  obtain ⟨D₁,hD₁,h₄⟩ := h₁ 61
  obtain ⟨A₂,D₂,_,_,h₅⟩ := P1S4Budget.both M.smooth N.smooth u.θ u.β
    u.θcompact u.βzero he he 53
  obtain ⟨A₃,_,h₃⟩ := P1S4RawProp.finite
    (R:=fun i h U G => 0 ≤ U → 0 ≤ G → (K i).Difference H.pos h U G)
    (fun i => (K i).comparison H.pos)
  obtain ⟨D₃,_,h₆⟩ := h₃ 61
  obtain ⟨_,_,_,_,h₇⟩ := M.smooth.1
  obtain ⟨_,_,_,_,h₈⟩ := N.smooth.1
  let D := max D₁ (max D₂ D₃)
  let A := max 1 (max A₁ (max A₂ (max A₃ D)))
  have hD : 0 ≤ D := hD₁.le.trans (le_max_left _ _)
  have hp : 1 ≤ A ∧ A₁ ≤ A ∧ A₂ ≤ A ∧ A₃ ≤ A ∧ D ≤ A := by
    have h : max 1 (max A₁ (max A₂ (max A₃ D))) ≤ A := le_rfl
    simp only [_root_.max_le_iff] at h
    exact h
  obtain ⟨ha,hA₁,hA₂,hA₃,hDA⟩ := hp
  have hA := zero_le_one.trans ha
  refine ⟨13*(A^29*D),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₄,h₅,h₆,h₇,h₈,hclose]
    with h hh h₀ hs hmass hdiff hm hn hnear i x t ht ht₁ q v
  have hh' : 0 < h := hh
  have hone := (show h < 1 from h₀).le
  let U := A*(h^2)⁻¹
  let G := D*h^61
  have hg : 0 ≤ G := by unfold G; positivity
  have hbox : (K i).Screen H.pos T h U G :=
    hs U G (mul_le_mul_of_nonneg_right hA₁ (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) i
  have hu := hbox.scale
  have hu' := zero_le_one.trans hu
  have hgu : U^4*G ≤ U^5 := by
    rw [show U^5 = U^4*U by ring]
    exact mul_le_mul_of_nonneg_left (error_transfer hh' hone 2 61 hA hD hDA) (by positivity)
  have hU : U ≤ U^5 := le_self_pow₀ hu (by decide : (5:ℕ) ≠ 0)
  have hG : G ≤ U^4*G := le_mul_of_one_le_left hg (one_le_pow₀ hu)
  have hcmp := hdiff (U^5) (U^4*G)
    ((mul_le_mul_of_nonneg_right hA₃ (by positivity)).trans hU)
    ((mul_le_mul_of_nonneg_right (show D₃ ≤ D from (le_max_right _ _).trans
      (le_max_right _ _)) (by positivity)).trans hG) i (by positivity) (by positivity)
  obtain ⟨hq,hv⟩ := hmass 10 (by decide) (A^5) (A^4*D)
    (hA₂.trans (le_self_pow₀ ha (by decide : (5:ℕ) ≠ 0)))
    ((show D₂ ≤ D from (le_max_left _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left hD (one_le_pow₀ ha))) q v
  obtain ⟨hpow,hsmall,hfinal⟩ := instant_powers (A:=A) (D:=D) hh'
  rw [← hpow,← hsmall] at hq hv
  have hmasked := hbox.estimate H hnear.1 hnear.2 (hm.1.of_le (by simp))
    (hn.1.of_le (by simp)) hh' he hε hg x t ht ht₁ hq hv
  refine (hcmp.transfer (by positivity) (by positivity) hgu (norm_nonneg _)
    (norm_nonneg _) hq hv x t 1 (by rw [norm_one]; exact hu.trans hU) hmasked).trans_eq ?_
  change 13*(((A*(h^2)⁻¹)^5)^5*((A*(h^2)⁻¹)^4*(D*h^61))*‖q‖*‖v‖) = _
  rw [hfinal]
  ring

end Helmholtz.Nontrapping.ShellGain.Early
end

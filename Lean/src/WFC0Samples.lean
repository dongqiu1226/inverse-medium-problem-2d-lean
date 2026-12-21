import Helmholtz.MainCritical

/-! TeX 2600–2618. Only sufficiently large parameters have to be
realizable. The finite prefix uses one of the actual admissible pairs. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability
namespace Helmholtz.Critical.WFC0

theorem ceiling_choice {X : Type*} (P : ℝ → X → Prop)
    (h : ∀ᶠ K : ℝ in atTop, ∃ x, P (⌈K⌉₊ : ℝ) x) :
    ∃ pair : ℕ → X, ∀ᶠ K : ℝ in atTop, P (⌈K⌉₊ : ℝ) (pair ⌈K⌉₊) := by
  classical
  obtain ⟨_,x₀,_⟩ := h.exists
  let pair := fun i : ℕ => if hi : ∃ x, P (i:ℝ) x then Classical.choose hi else x₀
  refine ⟨pair, ?_⟩
  filter_upwards [h] with K hk
  dsimp only [pair]
  rw [dif_pos hk]
  exact Classical.choose_spec hk

def scaleAt (J H : ℝ) := H^(1/J)
def amplitude (Q : ℝ → ℝ) (r J H : ℝ) := H^(-(1/r))/(2*Q (scaleAt J H))

theorem scale_tends {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun K : ℝ => scaleAt J (⌈K⌉₊ : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < 1/J by positivity)).comp
    (tendsto_atTop_mono (fun K : ℝ => Nat.le_ceil K) tendsto_id)

theorem slab {Q : ℝ → ℝ} {q J r : ℝ} (hq : 0 < q)
    (hQ : ∀ᶠ N in atTop, q ≤ Q N) (hr : 2 ≤ r) (hJ : 4*r^2 < J) :
    ∀ᶠ K : ℝ in atTop,
      let H := (⌈K⌉₊ : ℝ)
      let N := scaleAt J H
      let a := amplitude Q r J H
      q ≤ Q N ∧ 0 < a ∧ a ≤ (N^3)⁻¹ ∧ 2*a*Q N = H^(-(1/r)) := by
  have hJ0 : 0 < J := by nlinarith
  have hgap : (↑(3:ℕ):ℝ)/J < 1/r := by
    rw [div_lt_div_iff₀ hJ0 (by linarith : 0 < r)]
    push_cast
    nlinarith
  filter_upwards [eventually_gt_atTop (0:ℝ), (scale_tends hJ0).eventually hQ,
    vanishing_power 3 1 hgap (show 0 < 2*q by positivity)] with K hK hN hv
  have hH := hK.trans_le (Nat.le_ceil K)
  have hpos := hq.trans_le hN
  dsimp only [amplitude]
  refine ⟨hN, by positivity, ?_, ?_⟩
  · have hn : 0 < scaleAt J (⌈K⌉₊ : ℝ) := Real.rpow_pos_of_pos hH _
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    dsimp only at hv
    rw [one_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left hN (by norm_num))
  · field_simp

theorem signed_samples {X : Type*} (P : ℝ → ℝ → X → Prop) (g : X → ℝ)
    {Q : ℝ → ℝ} {q J r : ℝ} (hq : 0 < q) (hQ : ∀ᶠ N in atTop, q ≤ Q N)
    (hr : 2 ≤ r) (hJ : 4*r^2 < J)
    (samples : ∀ᶠ N : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ (N^3)⁻¹ →
      ∃ x, P N a x ∧ g x = 2 * |a| * Q N) :
    ∃ pair : ℕ → X, ∀ᶠ K : ℝ in atTop,
      let H := (⌈K⌉₊ : ℝ)
      let N := scaleAt J H
      let a := amplitude Q r J H
      let x := pair ⌈K⌉₊
      q ≤ Q N ∧ P N a x ∧ g x = 2*a*Q N ∧ g x = H^(-(1/r)) := by
  apply ceiling_choice (fun H x =>
    let N := scaleAt J H
    let a := amplitude Q r J H
    q ≤ Q N ∧ P N a x ∧ g x = 2*a*Q N ∧ g x = H^(-(1/r)))
  filter_upwards [slab hq hQ hr hJ,
    (scale_tends (by nlinarith : 0 < J)).eventually samples] with K h hs
  obtain ⟨hb,ha,ha',he⟩ := h
  obtain ⟨x,hx,hg⟩ := hs _ ha ha'
  rw [abs_of_pos ha] at hg
  exact ⟨x,hb,hx,hg,hg.trans he⟩

#print axioms ceiling_choice
#print axioms scale_tends
#print axioms slab
#print axioms signed_samples
end Helmholtz.Critical.WFC0
end


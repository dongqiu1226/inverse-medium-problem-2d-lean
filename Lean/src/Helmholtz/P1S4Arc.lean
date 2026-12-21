import Helmholtz.Data

/-! Lemma 4.4, C. Quantitative local distortion of a regular arc.
The factor k can be chosen arbitrarily close to 1. -/
noncomputable section
open Set Filter Topology Helmholtz.Data
namespace Helmholtz.P1S4Arc

structure Stretch (f : ℝ → Plane) (v : ℝ → ℝ) (s : Set ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  order : a ≤ b
  speed : ∀ x ∈ s, a ≤ v x ∧ v x ≤ b
  chord : ∀ x ∈ s, ∀ y ∈ s,
    a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ b * dist x y

variable {f : ℝ → Plane} {v : ℝ → ℝ} {s t : Set ℝ} {a b k x : ℝ}

theorem Stretch.mono (h : Stretch f v s a b) (ht : t ⊆ s) : Stretch f v t a b :=
  ⟨h.pos,h.order,fun y hy => h.speed y (ht hy),
    fun y hy z hz => h.chord y (ht hy) z (ht hz)⟩

private theorem strict_chord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {p : F} {ε : ℝ} (hd : HasStrictDerivAt f p x)
    (he : 0 < ε) : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      ‖f y - f z - (y-z) • p‖ ≤ ε * ‖y-z‖ := by
  have h := hd.hasStrictFDerivAt.isLittleO.bound he
  have hd' : {w : ℝ × ℝ | ‖f w.1 - f w.2 - (w.1-w.2) • p‖ ≤ ε * ‖w.1-w.2‖}
      ∈ 𝓝 (x,x) := h
  obtain ⟨U,ho,hx,hU⟩ := exists_nhds_square hd'
  refine ⟨U,ho.mem_nhds hx,?_⟩
  intro y hy z hz
  exact hU (show (y,z) ∈ U ×ˢ U from ⟨hy,hz⟩)

private theorem sandwich {p : Plane} {y z : ℝ}
    (hv : v x = ‖p‖)
    (hq : ‖f y - f z - (y-z) • p‖ ≤ min (v x-a) (b-v x) * ‖y-z‖) :
    a * dist y z ≤ dist (f y) (f z) ∧ dist (f y) (f z) ≤ b * dist y z := by
  let ε := min (v x-a) (b-v x)
  have h₁ := (abs_le.mp ((abs_norm_sub_norm_le (f y-f z) ((y-z) • p)).trans hq))
  rw [norm_smul,← hv] at h₁
  rw [dist_eq_norm,dist_eq_norm]
  have hm := mul_le_mul_of_nonneg_right
    (show ε ≤ v x - a from min_le_left _ _) (norm_nonneg (y-z))
  have hM := mul_le_mul_of_nonneg_right
    (show ε ≤ b - v x from min_le_right _ _) (norm_nonneg (y-z))
  constructor <;> linarith only [h₁.1,h₁.2,hm,hM]

theorem compare {p : Plane} (hd : HasStrictDerivAt f p x)
    (hv : v x = ‖p‖) (hp : 0 < v x) (hc : ContinuousAt v x) (hk : 1 < k) :
    ∃ s ∈ 𝓝 x, ∃ a b, b ≤ k*a ∧ Stretch f v s a b := by
  have hk' : 0 < k := zero_lt_one.trans hk
  have h : v x / k < v x := (div_lt_self hp hk)
  obtain ⟨a,ha₁,ha₂⟩ := exists_between h
  have ha := (div_pos hp hk').trans ha₁
  have hab : v x < k*a := by rw [mul_comm]; exact (div_lt_iff₀ hk').mp ha₁
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hab
  let ε := min (v x-a) (b-v x)
  have he : 0 < ε := lt_min (sub_pos.mpr ha₂) (sub_pos.mpr hb₁)
  obtain ⟨U,hx,hU⟩ := strict_chord hd he
  have hg : {y | a < v y ∧ v y < b} ∈ 𝓝 x :=
    hc.preimage_mem_nhds (Ioo_mem_nhds ha₂ hb₁)
  refine ⟨U ∩ {y | a < v y ∧ v y < b},inter_mem hx hg,
    a,b,hb₂.le,ha,(ha₂.trans hb₁).le,fun _ hy => ⟨hy.2.1.le,hy.2.2.le⟩,?_⟩
  intro y hy z hz
  exact sandwich hv (hU y hy.1 z hz.1)

#print axioms Stretch.mono
#print axioms compare
end Helmholtz.P1S4Arc
end

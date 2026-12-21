import Helmholtz.P1S4Activation

/-! Lemma 4.7, C. Uniform constants for finitely many cutoffs
and three-leg configurations. The polynomial constant is selected
before the arbitrary order of the small threshold. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.P1Path
open scoped SchwartzMap
namespace Helmholtz.P1S4RawProp

def Ready (P : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ U G : ℝ, A*(h^2)⁻¹ ≤ U → D*h^N ≤ G → P h U G

variable {P Q : ℝ → ℝ → ℝ → Prop}

theorem Ready.mono (hp : Ready P) (h : ∀ x U G, P x U G → Q x U G) : Ready Q := by
  obtain ⟨A,ha,h₁⟩ := hp
  refine ⟨A,ha,?_⟩
  intro N
  obtain ⟨D,hd,h₂⟩ := h₁ N
  exact ⟨D,hd,h₂.mono fun x hx U G hu hg => h x U G (hx U G hu hg)⟩

theorem Ready.and (hp : Ready P) (hq : Ready Q) :
    Ready (fun h U G => P h U G ∧ Q h U G) := by
  obtain ⟨A,ha,h₁⟩ := hp
  obtain ⟨B,_,h₂⟩ := hq
  refine ⟨max A B,ha.trans_le (le_max_left _ _),?_⟩
  intro N
  obtain ⟨D,hd,h₃⟩ := h₁ N
  obtain ⟨E,_,h₄⟩ := h₂ N
  refine ⟨max D E,hd.trans_le (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,h₃,h₄] with h hh hl hr U G hu hg
  have hp : 0 < h := hh
  exact ⟨hl U G ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hu)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hg),
    hr U G ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hu)
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hg)⟩

theorem finite {ι : Type} [Fintype ι] {R : ι → ℝ → ℝ → ℝ → Prop}
    (hR : ∀ i, Ready (R i)) :
    Ready (fun h U G => ∀ i, R i h U G) := by
  choose A ha h₁ using hR
  have ha' : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => (ha i).le
  refine ⟨1+∑ i, A i,by positivity,?_⟩
  intro N
  choose D hd h₂ using fun i => h₁ i N
  have hd' : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (hd i).le
  refine ⟨1+∑ i, D i,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr h₂] with h hh h₃ U G hu hg i
  have hp : 0 < h := hh
  have h₄ : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _ => (hd j).le) (Finset.mem_univ i)
  have h₅ : A i ≤ ∑ j, A j :=
    Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i)
  exact h₃ i U G ((mul_le_mul_of_nonneg_right
    (h₅.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)).trans hu)
    ((mul_le_mul_of_nonneg_right (h₄.trans (le_add_of_nonneg_left zero_le_one))
      (by positivity)).trans hg)

theorem cutoff (β : 𝓢(Plane,ℂ)) {p : Phase} {ρ d : ℝ} (hd : 0 < d)
    (hs : ∀ ξ, β ξ ≠ 0 → ‖p.2-ξ‖ ≤ ρ) :
    Ready (fun h U G => P1S4Mask.Gate h ρ d U G p (P1S4Mask.mask β h)) := by
  obtain ⟨A,ha,h₁⟩ := P1S4Mask.activation β hd hs
  refine ⟨A,zero_lt_one.trans_le ha,?_⟩
  intro N
  obtain ⟨D,hd',h₂⟩ := h₁ N
  refine ⟨D,hd',?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh h₀
  exact h₂ h hh (show h < 1 from h₀).le

#print axioms Ready.mono
#print axioms Ready.and
#print axioms finite
#print axioms cutoff
end Helmholtz.P1S4RawProp
end

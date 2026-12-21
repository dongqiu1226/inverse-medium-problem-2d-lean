import CoUnitPatch

/- Quantifiers used in Lemma 4.5. α may include an arbitrary
coefficient index, all admissible frequencies and points of a disk.
All cutoffs in a fixed finite cover get one threshold. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut


variable {α β : Type*} {h : α → ℝ}
def near (h : α → ℝ) (P : α → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ q, h q ≤ δ → P q

def boundedFamily (h : α → ℝ) (f : α → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ near h (fun q => f q ≤ C)

theorem near.mono {P Q : α → Prop} (hp : near h P)
    (himp : ∀ q, P q → Q q) : near h Q := by
  obtain ⟨δ,hδ,he⟩ := hp
  exact ⟨δ,hδ,fun q hq => himp q (he q hq)⟩

theorem near.all {P : α → Prop} (hp : ∀ q, P q) : near h P :=
  ⟨1,one_pos,fun q _ => hp q⟩

theorem near.one (h : α → ℝ) : near h (fun q => h q ≤ 1) :=
  ⟨1,one_pos,fun _ hs => hs⟩

theorem near.both {P Q : α → Prop} (hp : near h P) (hq : near h Q) :
    near h (fun q => P q ∧ Q q) := by
  obtain ⟨δ,hδ,he⟩ := hp
  obtain ⟨ε,hε,hf⟩ := hq
  exact ⟨min δ ε,lt_min hδ hε,fun q hq =>
    ⟨he q (hq.trans (min_le_left _ _)),hf q (hq.trans (min_le_right _ _))⟩⟩

theorem near.pull {P : α → Prop} (hp : near h P) (g : β → α) :
    near (h ∘ g) (P ∘ g) := by
  obtain ⟨δ,hδ,he⟩ := hp
  exact ⟨δ,hδ,fun q => he (g q)⟩

theorem near.along {P : α → Prop} {s : α → ℝ} (hp : near s P)
    (hl : ∀ q, h q = s q) : near h P := by
  rw [funext hl]
  exact hp

theorem boundedFamily.add {f g : α → ℝ}
    (hf : boundedFamily h f) (hg : boundedFamily h g) :
    boundedFamily h (fun q => f q + g q) := by
  obtain ⟨C,hc,he⟩ := hf
  obtain ⟨D,hd,hf⟩ := hg
  exact ⟨C+D,add_nonneg hc hd,(he.both hf).mono (fun _ hq => add_le_add hq.1 hq.2)⟩

theorem boundedFamily.finite {I : Finset β} {f : β → α → ℝ}
    (hb : ∀ i ∈ I, boundedFamily h (f i)) :
    boundedFamily h (fun q => ∑ i ∈ I, f i q) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,near.all (fun q => by simp)⟩
  | @insert i s hi ih =>
    have h1 := hb i (Finset.mem_insert_self i _)
    have h2 := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h1.add h2

theorem uniform_rows {I : Finset Phase} {f : Phase → α → CircleL2}
    {w c : α → CircleL2} {m : α → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : ∀ q, d ≤ m q)
    (hp : ∀ i ∈ I, boundedFamily h (fun q => ‖f i q‖))
    (hc : boundedFamily h (fun q => ‖c q‖))
    (hs : ∀ q, Real.sqrt (m q) • w q = (∑ i ∈ I, f i q)+c q) :
    boundedFamily h (fun q => ‖w q‖) := by
  obtain ⟨C,hC,he⟩ := (boundedFamily.finite
    (f:=fun i q => ‖f i q‖) hp).add hc
  refine ⟨C/Real.sqrt d,by positivity,he.mono ?_⟩
  intro q hq
  have ht := (norm_add_le (∑ i ∈ I, f i q) (c q)).trans
    ((add_le_add (norm_sum_le _ _) le_rfl).trans hq)
  rw [← hs q,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm q)) (norm_nonneg _)).trans ht

#print axioms near.mono
#print axioms near.all
#print axioms near.one
#print axioms near.both
#print axioms near.pull
#print axioms near.along
#print axioms boundedFamily.add
#print axioms boundedFamily.finite
#print axioms uniform_rows
end Helmholtz.Paper.SmoothRows
end

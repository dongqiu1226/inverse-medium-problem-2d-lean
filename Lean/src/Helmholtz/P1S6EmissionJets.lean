import Helmholtz.P1S6BoundedJets

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform jets on translated affine slices, and directional differentiation in varying bounded directions. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Emission
open Filter
open scoped Topology

abbrev Uniform (a : ℕ → E → F) := BoundedJets (fun _ => 1) a

variable {a : ℕ → E → F}

theorem translate (ha : Uniform a) (w : ℕ → E) :
    Uniform (fun i x => a i (x + w i)) := by
  refine ⟨fun i => (ha.1 i).comp (contDiff_id.add contDiff_const),fun n => ?_⟩
  obtain ⟨C,h⟩ := ha.2 n
  refine ⟨C,fun i x => ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  exact h i _

theorem fixed {g : E → F} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Uniform (fun _ => g) := by
  refine ⟨fun _ => hg,fun n => ?_⟩
  have h := (contDiff_infty.mp hg n).continuous_iteratedFDeriv le_rfl
  obtain ⟨x,hx⟩ := h.norm.exists_forall_ge_of_hasCompactSupport (hc.iteratedFDeriv n).norm
  exact ⟨‖iteratedFDeriv ℝ n g x‖,fun i y => by rw [mul_one];exact hx y⟩

theorem product {g : ℕ → E → ℝ} (hg : Uniform g) (ha : Uniform a) :
    Uniform (fun i x => g i x • a i x) := by
  simpa only [one_mul] using BoundedJets.product hg ha (fun _ => zero_le_one)
    (fun _ => zero_le_one)

theorem directional (ha : Uniform a) {v : ℕ → E} {D : ℝ} (hv : ∀ i, ‖v i‖ ≤ D) :
    Uniform (fun i x => fderiv ℝ (a i) x (v i)) := by
  have hs (i) := (contDiff_infty_iff_fderiv.mp (ha.1 i)).2
  refine ⟨fun i => (hs i).clm_apply contDiff_const,fun n => ?_⟩
  obtain ⟨C,h⟩ := ha.2 (n+1)
  refine ⟨D*C,fun i x => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (c:=v i)
    (contDiff_infty.mp (hs i) n).contDiffAt (n:=n) le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv,mul_assoc]
  exact mul_le_mul (hv i) (h i x) (norm_nonneg _) ((norm_nonneg _).trans (hv i))

theorem sup_bound (ha : Uniform a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖a i x‖ ≤ C := by
  obtain ⟨C,h⟩ := ha.2 0
  simp only [norm_iteratedFDeriv_zero,mul_one] at h
  exact ⟨C,(norm_nonneg _).trans (h 0 0),h⟩

theorem diagonal_bound {ι : Type} (f : ι → ℝ)
    (hf : ∀ x : ℕ → ι, ∃ C : ℝ, ∀ i, f (x i) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, f y ≤ C := by
  by_contra! h
  choose x hx using fun i : ℕ => h i (Nat.cast_nonneg i)
  obtain ⟨C,hC⟩ := hf x
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge ((hx n).le.trans (hC n))

#print axioms translate
#print axioms fixed
#print axioms product
#print axioms directional
#print axioms sup_bound
#print axioms diagonal_bound
end Emission
end Helmholtz.Instability.P1Flow


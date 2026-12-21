import Helmholtz.P1S6SymbolSequence

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform operator remainder estimates, retaining h and N separately under finite summation. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]

open P1Uniform Filter
open scoped Topology

structure Regime where
  N : ℝ
  b : ℝ
  h : ℝ
  hn : 1 ≤ N
  hb : |b| ≤ (N^3)⁻¹
  hp : 0 < h

def Rate (r : ℕ) (f : Regime → F) :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∃ L : ℕ, ∀ x : Regime, x.h ≤ A →
    ‖f x‖ ≤ C*x.h^r*x.N^L

namespace Rate
variable {f g : Regime → F} {r : ℕ}

theorem iff_semi :
    Rate r f ↔ Semiclassical Regime.N Regime.h (fun x => ‖f x‖/x.h^r) := by
  constructor
  · rintro ⟨A,C,hA,hC,L,h⟩
    refine ⟨A,C,hA,hC,L,fun x hx => (div_le_iff₀ (pow_pos x.hp _)).mpr ?_⟩
    exact (h x hx).trans_eq (by ring)
  · rintro ⟨A,C,hA,hC,L,h⟩
    refine ⟨A,C,hA,hC,L,fun x hx => ?_⟩
    exact ((div_le_iff₀ (pow_pos x.hp _)).mp (h x hx)).trans_eq (by ring)

theorem zero (r : ℕ) : Rate (F:=F) r (fun _ => 0) := by
  refine ⟨1,1,zero_lt_one,zero_lt_one,0,fun x _ => ?_⟩
  rw [norm_zero,pow_zero,mul_one,one_mul]
  exact (pow_pos x.hp _).le

theorem add (hf : Rate r f) (hg : Rate r g) : Rate r (fun x => f x + g x) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := hf
  obtain ⟨B,D,hB,hD,M,j⟩ := hg
  refine ⟨min A B,C+D,lt_min hA hB,add_pos hC hD,max L M,fun x hx => ?_⟩
  rw [add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (h x (le_min_iff.mp hx).1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ x.hn (le_max_left _ _)) (mul_nonneg hC.le (pow_pos x.hp _).le))
  exact (j x (le_min_iff.mp hx).2).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ x.hn (le_max_right _ _)) (mul_nonneg hD.le (pow_pos x.hp _).le))

theorem neg (hf : Rate r f) : Rate r (fun x => -f x) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := hf
  exact ⟨A,C,hA,hC,L,fun x hx => by rw [norm_neg];exact h x hx⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Regime → F)
    (hf : ∀ i ∈ s, Rate r (f i)) : Rate r (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable [NormedSpace ℝ F]

theorem scale (hf : Rate r f) (m : ℕ) : Rate (m+r) (fun x => x.h^m • f x) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := hf
  refine ⟨A,C,hA,hC,L,fun x hx => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg (pow_pos x.hp m).le,pow_add]
  exact (mul_le_mul_of_nonneg_left (h x hx) (pow_pos x.hp m).le).trans_eq (by ring)

theorem divide (hf : Rate (r+1) f) : Rate r (fun x => x.h⁻¹ • f x) := by
  obtain ⟨A,C,hA,hC,L,h⟩ := hf
  refine ⟨A,C,hA,hC,L,fun x hx => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr x.hp).le,inv_mul_le_iff₀ x.hp]
  exact (h x hx).trans_eq (by ring)

#print axioms iff_semi
#print axioms zero
#print axioms add
#print axioms neg
#print axioms sum
#print axioms scale
#print axioms divide
end Rate
#print axioms Rate
end Helmholtz.Instability.P1Flow


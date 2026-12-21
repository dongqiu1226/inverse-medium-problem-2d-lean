import Helmholtz.P1S5Profile

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Uniform polar two-jets at variable base points. Reciprocals use
a fixed scalar interval separated from zero.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Set
open scoped ContDiff
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {X : ι → E} {f g : ι → E → ℝ}

def Uniform (X : ι → E) (f : ι → E → ℝ) : Prop :=
  ∃ C : ℝ, ∀ i, Bounded C (f i) (X i)

theorem uniform_fixed {K : Set E} (hk : IsCompact K) (hx : ∀ i, X i ∈ K)
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) : Uniform X (fun _ => u) := by
  obtain ⟨C,_,hc⟩ := compact_bound hk (fun _ _ => hu.contDiffAt)
  exact ⟨C,fun i => hc _ (hx i)⟩

theorem Uniform.add (hf : Uniform X f) (hg : Uniform X g) :
    Uniform X (fun i a => f i a + g i a) := by
  obtain ⟨B,hb⟩ := hf
  obtain ⟨C,hc⟩ := hg
  refine ⟨B+C,fun i => ⟨(hb i).1.add (hc i).1,?_⟩⟩
  intro n hn
  have ht : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  change ‖iteratedFDeriv ℝ n (f i + g i) (X i)‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hb i).1.of_le ht) ((hc i).1.of_le ht)]
  exact (norm_add_le _ _).trans (add_le_add ((hb i).2 n hn) ((hc i).2 n hn))

theorem Uniform.sub (hf : Uniform X f) (hg : Uniform X g) :
    Uniform X (fun i a => f i a - g i a) := by
  obtain ⟨B,hb⟩ := hf
  obtain ⟨C,hc⟩ := hg
  refine ⟨B+C,fun i => ⟨(hb i).1.sub (hc i).1,?_⟩⟩
  intro n hn
  have ht : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  change ‖iteratedFDeriv ℝ n (f i - g i) (X i)‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hb i).1.of_le ht) ((hc i).1.of_le ht)]
  exact (norm_sub_le _ _).trans (add_le_add ((hb i).2 n hn) ((hc i).2 n hn))

theorem Uniform.mul (hf : Uniform X f) (hg : Uniform X g) :
    Uniform X (fun i a => f i a * g i a) := by
  obtain ⟨B,hb⟩ := hf
  obtain ⟨C,hc⟩ := hg
  exact ⟨4*B*C,fun i => (hb i).mul (hc i)⟩

theorem Uniform.inv (hf : Uniform X f) {c : ℝ} (hc : 0 < c)
    (hl : ∀ i, c ≤ f i (X i)) : Uniform X (fun i a => (f i a)⁻¹) := by
  obtain ⟨B,hb⟩ := hf
  have h (x : ℝ) (hx : x ∈ Icc c B) : ContDiffAt ℝ 2 (fun y => y⁻¹) x :=
    contDiffAt_id.inv (hc.trans_le hx.1).ne'
  obtain ⟨C,_,hu⟩ := compact_bound isCompact_Icc h
  refine ⟨2*C*(B+1)^2,fun i => (hu (f i (X i)) ⟨hl i,?_⟩).comp (hb i)⟩
  have hm := (hb i).value
  rw [Real.norm_eq_abs] at hm
  exact (le_abs_self _).trans hm

theorem Uniform.div (hf : Uniform X f) (hg : Uniform X g) {c : ℝ} (hc : 0 < c)
    (hl : ∀ i, c ≤ g i (X i)) : Uniform X (fun i a => f i a / g i a) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hc hl)

#print axioms uniform_fixed
#print axioms Uniform.add
#print axioms Uniform.sub
#print axioms Uniform.mul
#print axioms Uniform.inv
#print axioms Uniform.div
end Helmholtz.P1S5Polar
end

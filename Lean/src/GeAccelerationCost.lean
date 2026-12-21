import GeRayAcceleration

/-!
Appendix B.2, lines 2990–2998. Classification C.
Coefficients of the Christoffel expression. The factor h is retained
in every summand of the numerator independently of the top variation.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {N : ℕ} {A B C D h s : ℝ} {f g : ℝ → ℝ}
  {v : ℝ → Plane} {u : ℝ → Fin 2 → ℝ}

def productCost (N : ℕ) (B C : ℝ) := ((N:ℝ)+1)*B*C
def speedCost (N : ℕ) (B : ℝ) := productCost N B B + productCost N B B
def pairCost (N : ℕ) (B C : ℝ) := productCost N B C + productCost N B C
def numerCost (N : ℕ) (B C : ℝ) :=
  productCost N ((1/2)*speedCost N B) C + productCost N (pairCost N B C) B

def componentCap (N : ℕ) (A s B : ℝ) (v : ℝ → Plane) :=
  ∀ l : Fin 2, Cap N A s N B (fun r ↦ v r l)

def fieldCap (N : ℕ) (A s C : ℝ) (u : ℝ → Fin 2 → ℝ) :=
  ∀ l : Fin 2, Cap N A s N C (fun r ↦ u r l)

theorem Cap.sub (hf : Cap N A s N B f) (hg : Cap N A s N C g) :
    Cap N A s N (B+C) (fun r ↦ f r - g r) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using
    hf.add (hg.smul (-1))

theorem Cap.fixed (ha : 1 ≤ A) (s c : ℝ) (N : ℕ) :
    Cap N A s N |c| (fun _ ↦ c) := by
  refine ⟨NearC.of_contDiff contDiff_const _,abs_nonneg _,?_⟩
  intro i _
  rw [rc_const]
  split
  · exact le_mul_of_one_le_right (abs_nonneg _) (weight_one ha _ _)
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) (weight_pos ha _ _).le

theorem numer_cap (hv : componentCap N A s B v) (hu : fieldCap N A s C u)
    (ha : 1 ≤ A) (hn : 0 < N) (l : Fin 2) :
    Cap N A s N (numerCost N B C) (fun r ↦ numer (v r) (u r) l) := by
  have h₁ : Cap N A s N (speedCost N B) (fun r ↦ speedSq (v r)) :=
    ((hv 0).mul (hv 0) ha hn le_rfl).add ((hv 1).mul (hv 1) ha hn le_rfl)
  have h₂ : Cap N A s N (pairCost N B C) (fun r ↦ pairGrad (v r) (u r)) :=
    ((hv 0).mul (hu 0) ha hn le_rfl).add ((hv 1).mul (hu 1) ha hn le_rfl)
  have h₃ := h₁.smul (1/2)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h₃
  exact (h₃.mul (hu l) ha hn le_rfl).sub (h₂.mul (hv l) ha hn le_rfl)

def accelerationCost (N : ℕ) (B C D : ℝ) :=
  productCost N (invCost N D N) (numerCost N B C)

theorem accelerationCost_scale (N : ℕ) (B C D h : ℝ) :
    accelerationCost N B (C*h) D = accelerationCost N B C D * h := by
  unfold accelerationCost numerCost pairCost speedCost productCost
  ring

theorem acceleration_cap (hv : componentCap N A s B v)
    (hu : fieldCap N A s (C*h) u) (hf : Cap N A s N D f)
    (hl : 1/2 ≤ f s) (ha : 1 ≤ A) (hn : 0 < N) (l : Fin 2) :
    Cap N A s N (accelerationCost N B C D * h)
      (fun r ↦ (f r)⁻¹ * numer (v r) (u r) l) := by
  rw [← accelerationCost_scale]
  exact (hf.inv hl ha le_rfl).mul (numer_cap hv hu ha hn l) ha hn le_rfl

#print axioms Cap.sub
#print axioms Cap.fixed
#print axioms numer_cap
#print axioms accelerationCost_scale
#print axioms acceleration_cap
end Helmholtz.Concentration.BTwo.Ge
end

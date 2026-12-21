import GeVariationEquations

/-!
Appendix B.2, lines 2993–2999. Classification C.
Build a single attained ceiling for the position and velocity
variation on [0,1]. No uniform bound for that ceiling is assumed.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def held (x v : Trajectory) (s : ℝ) (n : ℕ) (D : ℝ) :=
  ∀ l : Fin 2, ∀ t ∈ seg, |changeAt x s n t l| ≤ D ∧ |changeAt v s n t l| ≤ D

def envelope (x v : Trajectory) (s : ℝ) (n : ℕ) (t : ℝ) :=
  max (max |changeAt x s n t 0| |changeAt x s n t 1|)
      (max |changeAt v s n t 0| |changeAt v s n t 1|)

variable {x v : Trajectory} {s h A D K₀ : ℝ} {n N : ℕ}

theorem envelope_iff : held x v s n D ↔ ∀ t ∈ seg, envelope x v s n t ≤ D := by
  constructor
  · intro hd t ht
    exact max_le (max_le (hd 0 t ht).1 (hd 1 t ht).1)
      (max_le (hd 0 t ht).2 (hd 1 t ht).2)
  · intro hd l t ht
    have he := hd t ht
    simp only [envelope,max_le_iff] at he
    fin_cases l
    · exact ⟨he.1.1,he.2.1⟩
    · exact ⟨he.1.2,he.2.2⟩

theorem held.grow (hd : held x v s n D) (he : D ≤ A) : held x v s n A :=
  fun l t ht ↦ ⟨(hd l t ht).1.trans he,(hd l t ht).2.trans he⟩

theorem ceiling (hx : RayC N x) (hv : RayC N v)
    (hn : n+1 ≤ N) (hs : s ∈ Window) (hh : 0 < h) :
    ∃ A : ℝ, 1 ≤ A ∧ held x v s n (h*A) ∧
      ∀ D, held x v s n D → h*A ≤ max h D := by
  have hc : ContinuousOn (envelope x v s n) seg :=
    ((hx.variation hs hn 0).abs.sup (hx.variation hs hn 1).abs).sup
      ((hv.variation hs hn 0).abs.sup (hv.variation hs hn 1).abs)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show seg.Nonempty from ⟨0,le_rfl,zero_le_one⟩) hc
  let a := max h (envelope x v s n t)
  have he : h * (a/h) = a := mul_div_cancel₀ _ hh.ne'
  refine ⟨a/h,(one_le_div hh).mpr (le_max_left _ _),?_,?_⟩
  · rw [he,envelope_iff]
    intro u hu
    exact (hm hu).trans (le_max_right _ _)
  · intro D hd
    rw [he]
    exact max_le_max le_rfl (envelope_iff.mp hd t ht)

theorem ceiling_absorb (hx : RayC N x) (hv : RayC N v)
    (hn : n+1 ≤ N) (hs : s ∈ Window) (hh : 0 < h) (hb : K₀*h < 1)
    (hstep : ∀ A : ℝ, 1 ≤ A → held x v s n (h*A) → held x v s n (K₀*h^2*A)) :
    held x v s n h := by
  obtain ⟨A,ha,hd,hm⟩ := ceiling hx hv hn hs hh
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hD := hstep A ha hd
  have hlt : K₀*h^2*A < h*A := by
    calc
      _ = (K₀*h)*(h*A) := by ring
      _ < 1*(h*A) := mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := one_mul _
  exact hd.grow ((le_max_iff.mp (hm _ hD)).resolve_right hlt.not_ge)

#print axioms envelope_iff
#print axioms held.grow
#print axioms ceiling
#print axioms ceiling_absorb
end Helmholtz.Concentration.BTwo.Ge
end

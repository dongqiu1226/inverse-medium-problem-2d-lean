import Helmholtz.P1S5Shift

/-!
Class C. Lemma 5.9, source/main.tex 3050–3064.
Exact positive/negative splitting of an antiperiodic input and
propagation of antiperiodicity to its angular derivatives.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1250000

theorem range_pos (l : ℤ) : l ∈ Set.range (mode true) ↔ 0 < l := by
  constructor
  · rintro ⟨n,rfl⟩
    simp [mode]
  intro hl
  refine ⟨(l-1).toNat,?_⟩
  simp [mode]
  omega

theorem range_neg (l : ℤ) : l ∈ Set.range (mode false) ↔ l < 0 := by
  constructor
  · rintro ⟨n,rfl⟩
    simp [mode]; omega
  intro hl
  refine ⟨(-l-1).toNat,?_⟩
  simp [mode]
  omega

theorem Odd.split {f g : Wave} (hf : Odd f) (hg : Graph f g) :
    project true f - (-project false f) = f := by
  apply wave_ext
  intro l
  rw [coeff_sub,show fourierCoeff (-project false f) l = -fourierCoeff (project false f) l
    from map_neg (extract l) _]
  unfold project
  rw [proj_coeff (hg.sum true),proj_coeff (hg.sum false),range_pos,range_neg]
  rcases lt_trichotomy l 0 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · subst l
    simp [hf.mean]
  simp [h,not_lt.mpr h.le]

theorem Odd.next {f g : Wave} (hf : Odd f) (hg : Graph f g) : Odd g := by
  intro θ
  have he : (fun x => asReal f (x+π)) = (fun x => -asReal f x) := funext hf
  have ht := (hg (θ+π)).scomp θ ((hasDerivAt_id' θ).add_const π)
  have hu : HasDerivAt (fun x => asReal f (x+π)) (asReal g (θ+π)) θ := by
    simpa only [Function.comp_def,one_smul] using! ht
  rw [he] at hu
  exact hu.unique (hg θ).neg

theorem Stack.odd {f : ℕ → Wave} {K : ℕ} (hf : Stack f K) (ho : Odd (f 0))
    (q : ℕ) (hq : q ≤ K+1) : Odd (f q) := by
  induction q with
  | zero => exact ho
  | succ q ih => exact (ih (by omega)).next (hf q (by omega))

#print axioms range_pos
#print axioms range_neg
#print axioms Odd.split
#print axioms Odd.next
#print axioms Stack.odd
end Helmholtz.P1S5Angular
end

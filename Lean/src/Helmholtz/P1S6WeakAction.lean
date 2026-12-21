import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Lemma 6.3, lines 2513–2555. Class C. Free inverse on compact tests and weak local equation. The test set is only an indexing type. Densely many field values uniquely determine the weak derivative when it exists. -/
noncomputable section
open ContinuousLinearMap Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS.TestSpace

variable {τ X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {j d : τ → Y} {F W T P : Y →L[ℂ] Y} {H : X →L[ℂ] Y}

def Inverse (j d : τ → Y) (F : Y →L[ℂ] Y) :=
  ∀ i, F (d i) = j i ∧ (F†) (d i) = j i

def differential (j d : τ → Y) (W : Y →L[ℂ] Y) (i : τ) := d i - W (j i)

def Weak (j d : τ → Y) (W : Y →L[ℂ] Y) (v g : Y) :=
  ∀ i, inner ℂ (differential j d W i) v = inner ℂ (j i) g

def weakAction (j d : τ → Y) (W : Y →L[ℂ] Y) (v : Y) : Y := by
  classical
  exact if h : ∃ g, Weak j d W v g then Classical.choose h else 0

omit [CompleteSpace Y] in
theorem test_eq (hj : DenseRange j) {g g' : Y}
    (h : ∀ i, inner ℂ (j i) g = inner ℂ (j i) g') : g = g' := by
  apply ext_inner_left ℂ
  exact congrFun (hj.equalizer (g:=fun x => inner ℂ x g) (h:=fun x => inner ℂ x g')
    (by fun_prop) (by fun_prop) (funext h))

omit [CompleteSpace Y] in
theorem Weak.local_eq (hj : DenseRange j) {v g : Y} (h : Weak j d W v g) :
    weakAction j d W v = g := by
  classical
  have he : ∃ w, Weak j d W v w := ⟨g,h⟩
  rw [weakAction,dif_pos he]
  exact test_eq hj (fun i => ((Classical.choose_spec he) i).symm.trans (h i))

theorem symmetry (hf : Inverse j d F) (hw : W† = W) (i k : τ) :
    inner ℂ (differential j d W i) (j k) = inner ℂ (j i) (differential j d W k) := by
  have he : inner ℂ (d i) (j k) = inner ℂ (j i) (d k) := by
    rw [← (hf k).2,adjoint_inner_right,(hf i).1]
  rw [differential,differential,inner_sub_left,inner_sub_right,he,← adjoint_inner_right,hw]

theorem incident_zero (hf : Inverse j d F) {c : ℂ} (hc : c ≠ 0)
    (hh : F - F† = c • (H ∘L H†)) (i : τ) : (H†) (d i) = 0 := by
  have he : c • H ((H†) (d i)) = 0 := by
    change (c • (H ∘L H†)) (d i) = 0
    rw [← hh,_root_.sub_apply,(hf i).1,(hf i).2,sub_self]
  have hz := (smul_eq_zero.mp he).resolve_left hc
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  rw [adjoint_inner_left,hz,inner_zero_right]

theorem weak_volume (hf : Inverse j d F) (hw : W† = W)
    {c : ℂ} (hc : c ≠ 0) (hh : F - F† = c • (H ∘L H†))
    {v : Y} {x : X} (hv : v = H x + F (W v)) : Weak j d W v 0 := by
  intro i
  have he : inner ℂ (d i) v = inner ℂ (j i) (W v) := by
    conv_lhs => rw [hv]
    rw [inner_add_right,← adjoint_inner_left,incident_zero hf hc hh i,inner_zero_left,
      zero_add,← adjoint_inner_left,(hf i).2]
  rw [differential,inner_sub_left,he,← adjoint_inner_right,hw,sub_self,inner_zero_right]

#print axioms test_eq
#print axioms Weak.local_eq
#print axioms symmetry
#print axioms incident_zero
#print axioms weak_volume
end Helmholtz.Instability.P1HS.TestSpace


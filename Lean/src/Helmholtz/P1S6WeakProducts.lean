import Helmholtz.P1S6WeakAction

/-! Lemma 6.3, lines 2513–2555. Class C. Only products on compact tests are used. Density passes the left product to an arbitrary L² argument. The adjoint right product kills every weak solution. -/
noncomputable section
open ContinuousLinearMap Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS.TestSpace

variable {τ X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {j d : τ → Y} {F W T P : Y →L[ℂ] Y} {H : X →L[ℂ] Y}

def LeftOn (j d : τ → Y) (W T P : Y →L[ℂ] Y) :=
  ∀ i, ∃ k, T (j i) = j k ∧ P (j i) = differential j d W k

theorem LeftOn.weak (hh : LeftOn j d W T P) (hj : DenseRange j)
    (hf : Inverse j d F) (hw : W† = W) (v : Y) : Weak j d W (T v) (P v) := by
  intro i
  refine congrFun (hj.equalizer
    (g:=fun y => inner ℂ (differential j d W i) (T y))
    (h:=fun y => inner ℂ (j i) (P y)) (by fun_prop) (by fun_prop) ?_) v
  funext l
  obtain ⟨k,hT,hP⟩ := hh l
  simp only [Function.comp_apply,hT,hP]
  exact symmetry hf hw i k

theorem LeftOn.action (hh : LeftOn j d W T P) (hj : DenseRange j)
    (hf : Inverse j d F) (hw : W† = W) (v : Y) :
    weakAction j d W (T v) = P v :=
  (hh.weak hj hf hw v).local_eq hj

omit [CompleteSpace Y] in
theorem LeftOn.orthogonal (hh : LeftOn j d W T P) (hj : DenseRange j)
    {v : Y} (hv : Weak j d W v 0) (u : Y) :
    inner ℂ v (P u) = 0 := by
  refine congrFun (hj.equalizer (g:=fun y => inner ℂ v (P y))
    (h:=fun _ => (0:ℂ)) (by fun_prop) continuous_const ?_) u
  funext l
  obtain ⟨k,_,hP⟩ := hh l
  simp only [Function.comp_apply,hP]
  rw [← inner_conj_symm, hv k,inner_zero_right,map_zero]

theorem zero_right (hh : LeftOn j d W (T†) (P†)) (hj : DenseRange j)
    {v : Y} (hv : Weak j d W v 0) : P v = 0 := by
  apply test_eq hj
  intro i
  obtain ⟨l,_,he⟩ := hh i
  rw [← adjoint_inner_left,he,hv l,inner_zero_right,inner_zero_right]

theorem compact_pair (hh : LeftOn j d W T P) (hj : DenseRange j)
    (hf : Inverse j d F) (hw : W† = W)
    {v : Y} (hv : Weak j d W v 0) (u : Y) :
    inner ℂ v (weakAction j d W (T u)) = inner ℂ (weakAction j d W v) (T u) := by
  rw [hh.action hj hf hw,hv.local_eq hj,inner_zero_left]
  exact hh.orthogonal hj hv u

#print axioms LeftOn.weak
#print axioms LeftOn.action
#print axioms LeftOn.orthogonal
#print axioms zero_right
#print axioms compact_pair
end Helmholtz.Instability.P1HS.TestSpace


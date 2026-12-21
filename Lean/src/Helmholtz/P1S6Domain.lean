import Helmholtz.P1S6HSAction

/-! Section 6, lines 2281–2295, 2490–2583, C. Lift the unbounded local differential equation columnwise on its domain. Green's identity is needed only on a pair of scalar columns. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProduct Real
namespace Helmholtz.Instability.P1HS
open GeneratorScales Original P1Flow P1Flow.Model

variable {ι X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (b : HilbertBasis ι ℂ X)

def onColumns (Z : Y → Y) (v : Columns ι Y) : Columns ι Y := by
  classical
  exact if h : ∃ w : Columns ι Y, ∀ i, w i = Z (v i) then Classical.choose h else 0

omit [InnerProductSpace ℂ Y] [CompleteSpace Y] in
theorem onColumns_eq {v w : Columns ι Y} (Z : Y → Y)
    (hw : ∀ i, w i = Z (v i)) : onColumns Z v = w := by
  classical
  have h : ∃ w : Columns ι Y, ∀ i, w i = Z (v i) := ⟨w,hw⟩
  rw [onColumns,dif_pos h]
  ext i
  exact (Classical.choose_spec h i).trans (hw i).symm

theorem pair_zero (pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X)
    (hp : ∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v))
    {v w : Columns ι Y} (h : ∀ i j, inner ℂ (v i) (w j) = 0) (c : ℂ) :
    pair v (c • w) = 0 := by
  apply faithful b
  rw [hp,map_zero]
  apply eq_of_columns b
  intro j
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply,_root_.smul_apply,comp_apply,
    inner_smul_right,adjoint_inner_right,column,column,lp.coeFn_smul,Pi.smul_apply,
    inner_smul_right,h]
  simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Model E) (lee : LeeFlow (Phase E)) (e : OrthonormalBasis (Fin 2) ℝ E)
  (A : Op E (Act Y)) (P D : CompOp E (Act Y))

def scalarDomain (x : Regime) (r : ℕ) (v : Columns ι Y) : Prop :=
  ∃ Z : Y → Y, (∀ j, Z (v j) = 0) ∧
  (∀ i < r, ∀ j, P x.h (input M.p 0 x) (input (M.T lee e i) 0 x) (v j) =
    Z (M.localT lee e A i x (v j))) ∧
  (∀ i < r, ∀ j, D x.h (input (M.T lee e i) 0 x) (input M.p 0 x) (v j) =
    M.localT lee e A i x (Z (v j))) ∧
  (∀ i < r, ∀ j, D x.h (input (M.C e i) 0 x) (input M.p 0 x) (v j) =
    M.localC e A i x (Z (v j))) ∧
  (∀ i < r, ∀ l j, inner ℂ (v l) (Z (M.localT lee e A i x (v j))) =
    inner ℂ (Z (v l)) (M.localT lee e A i x (v j)))

theorem column_domain (pair : Columns ι Y →L[ℝ] Columns ι Y →L[ℝ] Columns ι X)
    (hp : ∀ u v, includeHS b (pair u v) = gamma • ((includeHS b u)† ∘L includeHS b v))
    {x : Regime} {r : ℕ} {v : Columns ι Y}
    (h : scalarDomain M lee e A P D x r v) :
    M.OnShell lee e (pushOp (action b) A) (pushPair (action b) P) (pushPair (action b) D)
      pair x r v := by
  obtain ⟨Z,hz,hpt,htp,hcp,hg⟩ := h
  have hv : onColumns Z v = 0 := onColumns_eq Z (fun j => (hz j).symm)
  have hl (i) (hi : i < r) :
      onColumns Z (action b (M.localT lee e A i x) v) =
      action b (P x.h (input M.p 0 x) (input (M.T lee e i) 0 x)) v := by
    apply onColumns_eq
    intro j
    rw [action_column,action_column,hpt i hi]
  refine ⟨onColumns Z,hv,fun i hi => (hl i hi).symm,?_,?_,?_⟩
  · intro i hi
    rw [hv,map_zero]
    change action b (D x.h (input (M.T lee e i) 0 x) (input M.p 0 x)) v = 0
    ext j
    rw [action_column,htp i hi,hz,map_zero]
    rfl
  · intro i hi
    rw [hv,map_zero]
    change action b (D x.h (input (M.C e i) 0 x) (input M.p 0 x)) v = 0
    ext j
    rw [action_column,hcp i hi,hz,map_zero]
    rfl
  intro i hi z
  rw [hv,map_zero]
  change pair v (z • onColumns Z (action b (M.localT lee e A i x) v)) = 0
  rw [hl i hi]
  apply pair_zero b pair hp
  intro l j
  rw [action_column,hpt i hi,hg i hi,hz,inner_zero_left]


#print axioms onColumns
#print axioms onColumns_eq
#print axioms pair_zero
#print axioms scalarDomain
#print axioms column_domain
end Helmholtz.Instability.P1HS


import Helmholtz.P1S6WeakProducts
import Helmholtz.P1S6WeakSymbols
import Helmholtz.P1S6Domain

/-! Lemma 6.3, lines 2513–2555. Class C. Recover all columnwise domain statements from two equalities restricted to compact tests and the volume inverse. The solution itself need not belong to the test class. -/
noncomputable section
open ContinuousLinearMap Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS.TestSpace

variable {τ X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {j d : τ → Y} {F W T P : Y →L[ℂ] Y} {H : X →L[ℂ] Y}

open P1Flow P1Flow.Model
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Op E (Act Y)} {P D : CompOp E (Act Y)} {M : Model E}
  {x : Regime}

def OnTests (j d : τ → Y) (W : Act Y) (t : ℝ) (p : Slice E)
    (A : Op E (Act Y)) (P D : CompOp E (Act Y)) :=
  ∀ a : Slice E, Spatial a →
    LeftOn j d W (realOp A t a) (P t p a) ∧
    LeftOn j d W ((realOp A t a)†) ((D t a p)†)

theorem recover_domain (lee : LeeFlow (Phase E)) (e : OrthonormalBasis (Fin 2) ℝ E)
    (bg : M.Background) (hj : DenseRange j) (hf : Inverse j d F) (hw : W† = W)
    (ht : OnTests j d W x.h (input M.p 0 x) A P D)
    {v : Columns ι Y} (hv : ∀ l, Weak j d W (v l) 0) (r : ℕ) :
    scalarDomain M lee e A P D x r v := by
  refine ⟨weakAction j d W,fun l => (hv l).local_eq hj,?_,?_,?_,?_⟩
  · intro i _ l
    exact ((ht _ (M.T_spatial lee e i x)).1.action hj hf hw (v l)).symm
  · intro i _ l
    rw [(hv l).local_eq hj,map_zero]
    exact zero_right (ht _ (M.T_spatial lee e i x)).2 hj (hv l)
  · intro i _ l
    rw [(hv l).local_eq hj,map_zero]
    exact zero_right (ht _ (M.C_spatial e bg i x)).2 hj (hv l)
  intro i _ l k
  exact compact_pair (ht _ (M.T_spatial lee e i x)).1 hj hf hw (hv l) (v k)

theorem volume_columns (b : HilbertBasis ι ℂ X)
    (hf : Inverse j d F) {L Q : Act Y} {u : ℝ} (hw : (L+u • Q)† = L+u • Q)
    {c : ℂ} (hc : c ≠ 0) (hh : F - F† = c • (H ∘L H†))
    {U : Columns ι Y} (hu : includeHS b U = H) {G : ℝ → Act Y}
    (hg : ∀ y, G u y = F (y + (L+u • Q) (G u y))) (l : ι) :
    Weak j d (L+u • Q) (columnTotal b G Q L U u l) 0 := by
  apply weak_volume hf hw hc hh (x:=b l)
  rw [total_column,← hu,column,map_add]
  exact congrArg (fun y => U l + y) (hg _)

#print axioms OnTests
#print axioms recover_domain
#print axioms volume_columns
end Helmholtz.Instability.P1HS.TestSpace


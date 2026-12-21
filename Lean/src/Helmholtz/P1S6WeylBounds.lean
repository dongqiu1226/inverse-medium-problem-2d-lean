import Helmholtz.P1S6BoundedJets
import Helmholtz.P1S6DefectRate

/-! Lemma 6.3, lines 2513–2555. Class C. Opposite orders cancel in every individual Weyl coefficient on the fixed b slices. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E)

theorem bounded_sum {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type} {w : X → ℝ} {f : ι → ℕ → X → ℝ} (s : Finset ι)
    (h : ∀ i, BoundedJets w (f i)) :
    BoundedJets w (fun k x => ∑ i ∈ s, f i k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => contDiff_const,fun n => ⟨0,fun _ x => ?_⟩⟩
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero,zero_mul]
    | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,zero_mul]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

omit [FiniteDimensional ℝ E] in
theorem ordered_bound {a d : ℕ → Slice E} {w v : E × E → ℝ}
    (ha : SymbolSequence w a) (hd : SymbolSequence v d)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    {n : ℕ} (u : Fin n → Fin 2) (s : Fin n → Bool) :
    BoundedJets (fun x => w (project x)*v (project x))
      (fun k x => orderedTerm e (a k ∘ project) (d k ∘ project) x u s) := by
  have hi : BoundedJets w a := ha
  have hj : BoundedJets v d := hd
  have hl := (hi.pullback project project_le).ordered (dirs e s u)
  have hr := (hj.pullback project project_le).ordered (dirs e (transpose s) u)
  have hp := hl.scale (c:=fun _ => polarity s) (fun _ => le_rfl)
  exact hp.product hr (fun _ => hw _) (fun _ => hv _)

omit [FiniteDimensional ℝ E] in
theorem weyl_bounded {a d : ℕ → Slice E} {w v : E × E → ℝ}
    (ha : SymbolSequence w a) (hd : SymbolSequence v d)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hc : ∀ x, w x*v x=1) (n : ℕ) :
    SymbolSequence (fun _ => 1) (fun k => sliceWeyl e n (a k) (d k)) := by
  have hs : BoundedJets (fun x => w (project x)*v (project x))
      (fun k => weyl e n (a k ∘ project) (d k ∘ project)) := by
    have h := bounded_sum (Finset.univ : Finset (Fin n → Fin 2))
      (f:=fun u k x => ∑ s : Fin n → Bool, orderedTerm e (a k ∘ project)
        (d k ∘ project) x u s)
      (fun u => bounded_sum Finset.univ (f:=fun s k x =>
        orderedTerm e (a k ∘ project) (d k ∘ project) x u s)
        (fun s => ordered_bound e ha hd hw hv u s))
    exact h.scale (c:=fun _ => (n.factorial:ℝ)⁻¹) (fun _ => le_rfl)
  simp_rw [hc] at hs
  exact hs.pullback embed embed_le


#print axioms bounded_sum
#print axioms ordered_bound
#print axioms weyl_bounded
end Model
end Helmholtz.Instability.P1Flow


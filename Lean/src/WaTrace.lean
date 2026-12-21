import WaObservation

/-! Lemma 3.1, lines 606–611. The forcing range is taken in the sup norm
on continuous time signals. This is sufficient for every separated test.
The dual need not have a density in time. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]

abbrev Window (X : Type*) [TopologicalSpace X] (T : ℝ) := C(Icc (-T) (0:ℝ), X)

def TracePair (G : Relation X) (T : ℝ) (F : Window X T) (x : X) : Prop :=
  ∃ u v a p q, Flight G u v a p q ∧
    (∀ t : Icc (-T) (0:ℝ), F t = a t.val + p t.val) ∧ v 0 = x

variable {G : Relation X} {κ T : ℝ} {F W : Window X T} {x y : X}

theorem TracePair.zero (hG : SymmetricCore G κ) : TracePair G T 0 0 := by
  exact ⟨0,0,0,0,0,Flight.zero hG,fun _ ↦ (zero_add _).symm,rfl⟩

theorem TracePair.add (hG : SymmetricCore G κ) (h : TracePair G T F x)
    (g : TracePair G T W y) : TracePair G T (F+W) (x+y) := by
  obtain ⟨u,v,a,p,q,h,hf,rfl⟩ := h
  obtain ⟨u',v',a',p',q',g,hg,rfl⟩ := g
  refine ⟨u+u',v+v',a+a',p+p',q+q',Flight.add hG h g,?_,rfl⟩
  intro t
  simp only [ContinuousMap.add_apply,hf,hg,Pi.add_apply]
  abel

theorem TracePair.scale (hG : SymmetricCore G κ) (c : ℂ) (h : TracePair G T F x) :
    TracePair G T (c • F) (c • x) := by
  obtain ⟨u,v,a,p,q,h,hf,rfl⟩ := h
  refine ⟨c • u,c • v,c • a,c • p,c • q,Flight.scale hG h c,?_,rfl⟩
  intro t
  simp only [ContinuousMap.smul_apply,hf,Pi.smul_apply,smul_add]

theorem TracePair.bound (ho : Observable G T) (h : TracePair G T F x) :
    ‖x‖ ≤ 4*T*‖F‖ := by
  obtain ⟨u,v,a,p,q,h,hf,rfl⟩ := h
  apply ho u v a p q h _ (norm_nonneg _)
  intro t ht
  rw [← hf ⟨t,ht⟩]
  exact F.norm_coe_le_norm _

theorem TracePair.unique (hG : SymmetricCore G κ) (ho : Observable G T)
    (h : TracePair G T F x) (g : TracePair G T F y) : x = y := by
  have hδ := TracePair.bound ho (TracePair.add hG h (TracePair.scale hG (-1) g))
  simpa [← sub_eq_add_neg, sub_eq_zero] using hδ

def signals (hG : SymmetricCore G κ) (T : ℝ) : Submodule ℂ (Window X T) where
  carrier := {F | ∃ x, TracePair G T F x}
  zero_mem' := ⟨0,TracePair.zero hG⟩
  add_mem' := by
    rintro F W ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,TracePair.add hG hx hy⟩
  smul_mem' := by
    rintro c F ⟨x,hx⟩
    exact ⟨c • x,TracePair.scale hG c hx⟩

#print axioms TracePair.zero
#print axioms TracePair.add
#print axioms TracePair.scale
#print axioms TracePair.bound
#print axioms TracePair.unique
end Helmholtz.WaveWindow.Control
end

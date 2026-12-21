import GeArcStrong

/-!
Lemma 5.6, lines 1825–1829. Classification C.
A C¹ comparison at the same coordinate is transferred to two points
of the respective inverse charts, using a uniform C² bound.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β M ρ x y : ℝ} {A B F G : Trace}

theorem TraceBound.diagonal (h : TraceBound R M F) (hx : x ∈ zone R) :
    Match True (Sample.uniform M) 0 (F x) (F x) :=
  ⟨Coupled.refl (h _ hx).1 le_rfl,Coupled.refl (h _ hx).2.1 le_rfl,
    fun _ ↦ Coupled.refl (h _ hx).2.2 le_rfl⟩

theorem pull_size (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α)
    (hf : Whole R F) (hp : (fun t ↦ (F t).v) = p.h)
    (h₁ : TraceBound R M F) (h₂ : TraceBound R M A) :
    |(pull A (speed F) p.inv x).dd| ≤ amplitudeCost α M := by
  have h := (p.at_inv ha hx).1
  have hu := matched_pull p p ha le_rfl hx hx hf hf hp hp
    (fun t ht ↦ h₁.diagonal (inside h ht)) (h₂.diagonal h)
  exact (hu.2.2 trivial).1

theorem drift {u v w d : ℝ} (h : Coupled M ρ u v)
    (hh : |v-w| ≤ M*|x-y|) (hw : |w| ≤ M) (he : ρ+|x-y| ≤ d) :
    Coupled M d u w := by
  refine ⟨h.1,hw,?_⟩
  rw [show u-w = (u-v)+(v-w) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h.2.2 hh).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left he h.nonneg))

def Nearby (R M ρ : ℝ) (F G : Trace) :=
  ∀ t ∈ zone R, Match False (Sample.uniform M) ρ (F t) (G t)

theorem Nearby.drift {d : ℝ} (h : Nearby R M ρ F G) (hg : Whole R G)
    (hc : TraceBound R M G) (hx : x ∈ zone R) (hy : y ∈ zone R)
    (he : ρ+|x-y| ≤ d) :
    Match False (Sample.uniform M) d (F x) (G y) := by
  have hv := uniform_slope hx hy (f := fun t ↦ (G t).v) (M := M)
    (fun t ht ↦ ⟨_,(hg t ht).1,(hc t ht).2.1⟩)
  have hd := uniform_slope hx hy (f := fun t ↦ (G t).d) (M := M)
    (fun t ht ↦ ⟨_,(hg t ht).2.1,(hc t ht).2.2⟩)
  exact ⟨RealArc.drift (h x hx).1 hv (hc y hy).1 he,
    RealArc.drift (h x hx).2.1 hd (hc y hy).2.1 he,False.elim⟩

#print axioms TraceBound.diagonal
#print axioms pull_size
#print axioms drift
#print axioms Nearby.drift
end Helmholtz.Simple.FiniteMorse.RealArc
end

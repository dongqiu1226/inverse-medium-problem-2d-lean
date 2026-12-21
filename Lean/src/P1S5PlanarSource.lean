import P1S5Gradient

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Uniqueness of the smooth representative and Cartesian decomposition
of its Fréchet derivative.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open MeasureTheory Set Metric Filter FourierTransform
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

variable {f g : Plane → ℝ} {v w : Contrast} {U V : State}

theorem testRep_exists (i : Test 1) : ∃ f, TestSource f i.val := by
  obtain ⟨f,hf,hk,_,he⟩ := i.property
  exact ⟨f,hf.of_le (by norm_cast),hk,he⟩

def testRep (i : Test 1) := Classical.choose (testRep_exists i)

theorem testRep_spec (i : Test 1) : TestSource (testRep i) i.val :=
  Classical.choose_spec (testRep_exists i)

theorem TestSource.unique (hf : TestSource f v) (hg : TestSource g v) : f = g :=
  (hf.regular.continuous.ae_eq_iff_eq volume hg.regular.continuous).mp
    (hf.represents.symm.trans hg.represents)

theorem TestSource.outside {i : Test 1} (hf : TestSource f i.val)
    {x : Plane} (hx : 1 ≤ ‖x‖) : f x = 0 ∧ fderiv ℝ f x = 0 := by
  obtain ⟨g,hg,hk,hs,he⟩ := i.property
  have he' := hf.unique (g:=g) ⟨hg.of_le (by norm_cast),hk,he⟩
  rw [← he'] at hs
  have hn : x ∉ tsupport f := fun h => (not_lt.mpr hx)
    (by simpa [mem_ball] using hs h)
  refine ⟨?_,?_⟩
  · by_contra h; exact hn (subset_tsupport _ h)
  by_contra h
  exact hn (tsupport_fderiv_subset ℝ (subset_tsupport _ h))

theorem source_direction (f : Plane → ℝ) (x y : Plane) :
    fderiv ℝ f x y = y 0 * component f 0 x + y 1 * component f 1 x := by
  have he : y = y 0 • direction 0 + y 1 • direction 1 := by
    ext j
    fin_cases j <;> simp [direction]
  conv_lhs => rw [he]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

#print axioms testRep_exists
#print axioms testRep_spec
#print axioms TestSource.unique
#print axioms TestSource.outside
#print axioms source_direction
end Helmholtz.Interfaces.RayForms
end

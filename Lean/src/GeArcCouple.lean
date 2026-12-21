import GeArcCenter

/-!
Lemma 5.6, lines 1785–1791 and 1820–1829. Classification C.
Keep the same small factor d for two close samples. Products and
quotients update the bound without division by d.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def Coupled (M d x y : ℝ) := |x| ≤ M ∧ |y| ≤ M ∧ |x-y| ≤ M*d

variable {M N d e x y z w a : ℝ}

theorem Coupled.nonneg (h : Coupled M d x y) : 0 ≤ M :=
  (abs_nonneg _).trans h.1

theorem Coupled.mono (h : Coupled M d x y) (ht : M ≤ N) (hd : 0 ≤ d) :
    Coupled N d x y :=
  ⟨h.1.trans ht,h.2.1.trans ht,h.2.2.trans (mul_le_mul_of_nonneg_right ht hd)⟩

theorem Coupled.scale (h : Coupled M d x y) (hd : d ≤ e) :
    Coupled M e x y :=
  ⟨h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_left hd h.nonneg)⟩

theorem Coupled.refl (hx : |x| ≤ M) (hd : 0 ≤ d) : Coupled M d x x :=
  ⟨hx,hx,by rw [sub_self,abs_zero]; exact mul_nonneg ((abs_nonneg _).trans hx) hd⟩

theorem Coupled.neg (h : Coupled M d x y) : Coupled M d (-x) (-y) := by
  have he : -x - -y = -(x-y) := by ring
  simp only [Coupled,abs_neg,he]
  exact h

theorem Coupled.add (h : Coupled M d x y) (g : Coupled N d z w) :
    Coupled (M+N) d (x+z) (y+w) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.1 g.1),
    (abs_add_le _ _).trans (add_le_add h.2.1 g.2.1),?_⟩
  rw [show x+z-(y+w) = (x-y)+(z-w) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.2.2 g.2.2)

theorem Coupled.sub (h : Coupled M d x y) (g : Coupled N d z w) :
    Coupled (M+N) d (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Coupled.mul (h : Coupled M d x y) (g : Coupled N d z w) :
    Coupled (2*M*N) d (x*z) (y*w) := by
  have ht : M*N ≤ 2*M*N := by nlinarith only [mul_nonneg h.nonneg g.nonneg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.1 g.1 (abs_nonneg _) h.nonneg).trans ht
  · rw [abs_mul]
    exact (mul_le_mul h.2.1 g.2.1 (abs_nonneg _) h.nonneg).trans ht
  rw [show x*z-y*w = x*(z-w)+(x-y)*w by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.1 g.2.2 (abs_nonneg _) h.nonneg)
    (mul_le_mul h.2.2 g.2.1 (abs_nonneg _) ((abs_nonneg _).trans h.2.2))).trans_eq
      (by ring)

theorem Coupled.two (h : Coupled M d x y) : Coupled (M+M) d (2*x) (2*y) := by
  simpa only [two_mul] using h.add h

#print axioms Coupled.nonneg
#print axioms Coupled.mono
#print axioms Coupled.scale
#print axioms Coupled.refl
#print axioms Coupled.neg
#print axioms Coupled.add
#print axioms Coupled.sub
#print axioms Coupled.mul
#print axioms Coupled.two
end Helmholtz.Simple.FiniteMorse.RealArc
end

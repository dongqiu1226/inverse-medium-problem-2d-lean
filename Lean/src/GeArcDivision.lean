import MorseRemainder

/-!
Lemma 5.6, lines 1793 and 1803–1841. Classification A/C.
Only two derivatives of the subtracted amplitude are used on the
outer intervals. The singular division is performed where x > 0.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

abbrev Scalar := ℝ → ℝ

def divide (f : Scalar) (x : ℝ) := f x / x
def next (f g : Scalar) (x : ℝ) := g x / x - f x / x^2
def twice (f g h : Scalar) (x : ℝ) :=
  h x / x^2 - 3*g x / x^3 + 3*f x / x^4

def First (f g : Scalar) (a b : ℝ) :=
  (∀ x ∈ Icc a b, HasDerivAt f (g x) x) ∧ ContinuousOn g (Icc a b)

def Twice (f g h : Scalar) (a b : ℝ) := First f g a b ∧ First g h a b

variable {f g h : Scalar} {a b c d x : ℝ}

theorem First.mono (hf : First f g a b) (hs : Icc c d ⊆ Icc a b) :
    First f g c d :=
  ⟨fun _ hx ↦ hf.1 _ (hs hx),hf.2.mono hs⟩

theorem Twice.mono (hf : Twice f g h a b) (hs : Icc c d ⊆ Icc a b) :
    Twice f g h c d :=
  ⟨hf.1.mono hs,hf.2.mono hs⟩

theorem First.cont (hf : First f g a b) : ContinuousOn f (Icc a b) :=
  fun _ hx ↦ (hf.1 _ hx).continuousAt.continuousWithinAt

theorem divide_diff (hx : 0 < x) (hf : HasDerivAt f (g x) x) :
    HasDerivAt (divide f) (next f g x) x := by
  have h₁ := hf.div (hasDerivAt_id' x) hx.ne'
  refine h₁.congr_deriv ?_
  unfold next
  field_simp

theorem divide_second (hx : 0 < x)
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g (h x) x) :
    HasDerivAt (divide (next f g)) (twice f g h x) x := by
  have ht := hasDerivAt_id' x
  have hd := ((hg.div ht hx.ne').sub
    (hf.div (ht.pow 2) (pow_ne_zero _ hx.ne'))).div ht hx.ne'
  refine hd.congr_deriv ?_
  unfold twice
  simp only [Pi.div_apply,Pi.pow_apply,Pi.sub_apply]
  field_simp <;> ring

theorem next_cont (ha : 0 < a) (hf : First f g a b) :
    ContinuousOn (next f g) (Icc a b) := by
  have hx : ∀ u ∈ Icc a b, u ≠ 0 := fun _ hu ↦ (ha.trans_le hu.1).ne'
  exact (hf.2.div continuousOn_id hx).sub
    (hf.cont.div (continuousOn_id.pow 2) (fun u hu ↦ pow_ne_zero _ (hx u hu)))

theorem twice_cont (ha : 0 < a) (hf : Twice f g h a b) :
    ContinuousOn (twice f g h) (Icc a b) := by
  have hx : ∀ u ∈ Icc a b, u ≠ 0 := fun _ hu ↦ (ha.trans_le hu.1).ne'
  have hd (n : ℕ) : ∀ u ∈ Icc a b, u^n ≠ 0 := fun u hu ↦ pow_ne_zero n (hx u hu)
  exact ((hf.2.2.div (continuousOn_id.pow 2) (hd _)).sub
    ((continuousOn_const.mul hf.1.2).div (continuousOn_id.pow 3) (hd _))).add
      ((continuousOn_const.mul hf.1.cont).div (continuousOn_id.pow 4) (hd _))

theorem first_divide (ha : 0 < a) (hf : First f g a b) :
    First (divide f) (next f g) a b :=
  ⟨fun _ hx ↦ divide_diff (ha.trans_le hx.1) (hf.1 _ hx),next_cont ha hf⟩

theorem twice_divide (ha : 0 < a) (hf : Twice f g h a b) :
    First (divide (next f g)) (twice f g h) a b :=
  ⟨fun _ hx ↦ divide_second (ha.trans_le hx.1) (hf.1.1 _ hx) (hf.2.1 _ hx),
    twice_cont ha hf⟩

#print axioms First.mono
#print axioms Twice.mono
#print axioms First.cont
#print axioms divide_diff
#print axioms divide_second
#print axioms next_cont
#print axioms twice_cont
#print axioms first_divide
#print axioms twice_divide
end Helmholtz.Simple.FiniteMorse.RealArc
end

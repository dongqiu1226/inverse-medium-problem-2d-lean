import P1S5Intercept
import Helmholtz.P1S5Laplace

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
One-sided spectrum with a finite decay budget. Two steps in the
angular frequency are free. Two powers of the secant cost two moments.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open MeasureTheory Real
set_option maxHeartbeats 1250000

def Good (s : ℝ) (d : ℕ) (f : ℝ → ℂ) := Orth s f ∧ Decays d f

variable {s h : ℝ} {d D : ℕ} {f g : ℝ → ℂ}

theorem Good.int_zero (hf : Good s d f) (hd : 2 ≤ d) : (∫ x, f x) = 0 :=
  hf.1.zero (hf.2.int hd)

theorem Good.weaken (hf : Good s D f) (hd : d ≤ D) : Good s d f := by
  obtain ⟨ho,hc,C,hC,hb⟩ := hf
  refine ⟨ho,hc,C,hC,fun x => (hb x).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hd)

theorem Good.add (hf : Good s d f) (hg : Good s d g) (hd : 2 ≤ d) :
    Good s d (fun x => f x+g x) := by
  refine ⟨hf.1.add hg.1 (hf.2.int hd) (hg.2.int hd),hf.2.1.add hg.2.1,?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2.2
  obtain ⟨B,hB,ha⟩ := hg.2.2
  exact ⟨C+B,by positivity,fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb x) (ha x))⟩

theorem Good.scale (hf : Good s d f) (c : ℂ) : Good s d (fun x => c*f x) := by
  refine ⟨hf.1.scale c,continuous_const.mul hf.2.1,?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2.2
  refine ⟨‖c‖*C,by positivity,fun x => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem Good.next (hf : Good s (d+1) f) (hs : s ≠ 0) (hd : 2 ≤ d) :
    Good s d (moment f) :=
  ⟨hf.1.moment_mul hs hf.2.1 (hf.2.int (by omega)) (hf.2.next.int hd),hf.2.next⟩

theorem Good.poly (hf : Good s (d+2) f) (hs : s ≠ 0) (hd : 2 ≤ d) (h : ℝ) :
    Good s d (fun x => (1+((h*x:ℝ):ℂ)^2)*f x) := by
  have hm := (hf.next hs (by omega)).next hs hd
  convert (hf.weaken (show d ≤ d+2 by omega)).add (hm.scale (h^2:ℂ)) hd using 1
  funext x
  unfold moment
  push_cast
  ring

theorem Good.shift (hf : Good s d f) (hh : 0 < h) (hd : 2 ≤ d) :
    Good s d (fun x => (2*factor s h x-1)*f x) := by
  have hm : Good s d (fun x => factor s h x*f x) :=
    ⟨hf.1.factor (hf.2.int hd) hh,hf.2.factor_mul _ _⟩
  convert (hm.scale 2).add (hf.scale (-1)) hd using 1
  funext x
  ring

#print axioms Good.int_zero
#print axioms Good.weaken
#print axioms Good.add
#print axioms Good.scale
#print axioms Good.next
#print axioms Good.poly
#print axioms Good.shift
end Helmholtz.P1S5Slice
end

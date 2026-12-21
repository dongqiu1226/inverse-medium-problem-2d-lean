import Helmholtz.P1S5HeldStep
import Helmholtz.P1S5Polarized

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
First and second differences commute with the singular but integrable
polar averaging measure. Only values away from the origin matter.
-/
noncomputable section
namespace Helmholtz.P1S5Window
open Helmholtz.Data Helmholtz.P1S5Kernel Helmholtz.P1S5Gain
open Helmholtz.P1S5Polar MeasureTheory Filter
set_option maxHeartbeats 1200000

def avg (s : ℝ) (f : Plane → ℝ) := ∫ z, cap s z * f z

def familyAvg {A : Type*} (s : ℝ) (B : A → Plane → Plane → ℝ) (a : A) (y : Plane) :=
  avg s (fun z => B a z y)

theorem nonzero : ∀ᵐ z ∂(volume : Measure Plane), z ≠ 0 := by simp [ae_iff]

theorem avg_size (s : ℝ) {L : ℝ} {f : Plane → ℝ}
    (hf : ∀ z, z ≠ 0 → |f z| ≤ L) : |avg s f| ≤ (∫ z, cap s z)*L := by
  rw [← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((cap_bound s).has.mul_const L)
  filter_upwards [nonzero] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((cap_bound s).pos _)]
  exact mul_le_mul_of_nonneg_left (hf z hz) ((cap_bound s).pos _)

variable {A : Type*} [MetricSpace A] {s L : ℝ} {B : A → Plane → Plane → ℝ}

structure Held (L : ℝ) (B : A → Plane → Plane → ℝ) : Prop where
  bound : ∀ a z, z ≠ 0 → ∀ y, Bounded L (B a z) y
  meas : ∀ a y, AEStronglyMeasurable (fun z => B a z y) volume
  cont : ∀ z, z ≠ 0 → Continuous (fun p : A × Plane => B p.1 z p.2)

theorem Held.dominated (h : Held L B) (s : ℝ) (a : A) (y : Plane) :
    ∀ᵐ z ∂volume, ‖cap s z * B a z y‖ ≤ cap s z * L := by
  filter_upwards [nonzero] with z hz
  rw [norm_mul,Real.norm_of_nonneg ((cap_bound s).pos _)]
  exact mul_le_mul_of_nonneg_left (h.bound a z hz y).value ((cap_bound s).pos _)

theorem Held.integrable (h : Held L B) (s : ℝ) (a : A) (y : Plane) :
    Integrable (fun z => cap s z * B a z y) :=
  ((cap_bound s).has.mul_const L).mono'
    ((cap_bound s).has.aestronglyMeasurable.mul (h.meas a y)) (h.dominated _ _ _)

theorem Held.continuous (h : Held L B) (s : ℝ) :
    Continuous (Function.uncurry (familyAvg s B)) := by
  refine continuous_of_dominated (F:=fun p : A × Plane => fun z => cap s z * B p.1 z p.2)
    (fun p => (h.integrable s p.1 p.2).aestronglyMeasurable)
    (fun p => h.dominated s p.1 p.2) ((cap_bound s).has.mul_const L) ?_
  filter_upwards [nonzero] with z hz
  exact continuous_const.mul (h.cont z hz)

theorem Held.jump (h : Held L B) (s : ℝ) (a : A) (j : Fin 2) (x : Plane) (t : ℝ) :
    P1S5Window.jump (familyAvg s B a) j x t =
      avg s (fun z => P1S5Window.jump (B a z) j x t) ∧
    Integrable (fun z => cap s z * P1S5Window.jump (B a z) j x t) := by
  simp only [P1S5Window.jump,avg,familyAvg,mul_sub]
  rw [integral_sub (h.integrable _ _ _) (h.integrable _ _ _)]
  exact ⟨rfl,(h.integrable _ _ _).sub (h.integrable _ _ _)⟩

theorem Held.small (h : Held L B) (s : ℝ) (a : A) :
    Small (familyAvg s B a) ((∫ z, cap s z)*L) := by
  refine ⟨fun x => avg_size s fun z hz => (smooth_small (h.bound a z hz)).1 x,?_⟩
  intro j x t ht
  rw [(h.jump s a j x t).1,mul_assoc]
  exact avg_size s fun z hz => (smooth_small (h.bound a z hz)).2 j x t ht

theorem Held.second (h : Held L B) (s : ℝ) (a : A) :
    Second (familyAvg s B a) ((∫ z, cap s z)*L) := by
  intro j x t ht
  have he : P1S5Window.jump (familyAvg s B a) j (x+t • direction j) t -
      P1S5Window.jump (familyAvg s B a) j x t =
      avg s (fun z => P1S5Window.jump (B a z) j (x+t • direction j) t -
        P1S5Window.jump (B a z) j x t) := by
    rw [(h.jump _ _ _ _ _).1,(h.jump _ _ _ _ _).1]
    simp only [avg,mul_sub]
    rw [integral_sub (h.jump s a j (x+t • direction j) t).2 (h.jump s a j x t).2]
  rw [he,mul_assoc]
  exact avg_size s fun z hz => smooth_second (h.bound a z hz) j x t ht

#print axioms nonzero
#print axioms avg_size
#print axioms Held.dominated
#print axioms Held.integrable
#print axioms Held.continuous
#print axioms Held.jump
#print axioms Held.small
#print axioms Held.second
end Helmholtz.P1S5Window
end

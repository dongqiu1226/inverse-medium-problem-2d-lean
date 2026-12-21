import P1S5SpatialDatum
import Helmholtz.P1S5SymbolAlgebra

/-!
Class C. Lemma 5.9, source/main.tex 3072–3104, 3151–3157.
Spatial symbol bounds for every generator component. On the
vertical exterior strip the stronger estimate starts at 1/8,
as needed by the common cutoff.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Real Set Metric Filter MeasureTheory
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1600000

def Region (A : Set Plane) (b : ℝ) (J : ℕ) :=
  b = 0 ∨ (b = (J:ℝ)+2 ∧ ∀ z ∈ A, 1/8 ≤ |z 1|)

variable {A : Set Plane} {b c h : ℝ} {G : Plane → ℂ} {D N k l J : ℕ}

theorem decay_strip {z : Plane} (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1)
    (hd : 2*k+J+4 ≤ D) (he : 1/8 ≤ |z 1|) (θ : ℝ) :
    decay k D h z θ ≤ (24:ℝ)^(J+2)*h^((J:ℝ)+2) := by
  have hp := hh.1
  unfold decay
  split
  · positivity
  rename_i hc
  obtain ⟨hw,hb⟩ := weight_basic (p:=intercept z θ) hp hc
  have hq : 1/24 ≤ h*lineWeight h θ (intercept z θ) := by
    linarith [vertical_separation (θ:=θ) zero_le_one hz he]
  have ht := extra_gain hw hp (by norm_num : (0:ℝ) < 1/24) hq (le_refl k) hd
  rw [← show ((J+2:ℕ):ℝ) = (J:ℝ)+2 by norm_num,Real.rpow_natCast]
  norm_num [W] at ht ⊢
  exact ht

theorem Region.nonneg (ha : Region A b J) : 0 ≤ b := by
  rcases ha with rfl|⟨rfl,_⟩ <;> positivity

theorem Region.decay {z : Plane} (ha : Region A b J) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ ≤ 1) (hy : z ∈ A) (hd : 2*k+J+4 ≤ D) (θ : ℝ) :
    P1S5Cone.decay k D h z θ ≤ (24:ℝ)^(J+2)*h^b := by
  rcases ha with rfl|⟨rfl,hw⟩
  · rw [Real.rpow_zero,mul_one]
    exact (decay_le hh (by omega) z θ).trans (one_le_pow₀ (by norm_num))
  exact decay_strip hh hz hd (hw z hy) θ

theorem datum_control (hg : ConeDecay G c D) (ha : Region A b J)
    (hd : 2*(k+l+2)+J+4 ≤ D) (κ m : ℝ) :
    Control A (gweight (m-5/2) k l + b) (fun u z t => datum G κ u m z t k l) := by
  obtain ⟨C,hC,hb⟩ := uniform_component hg (r:=k+l) (by omega) κ m
  refine ⟨fun u hu z hz => (datum_gradient hg (k:=k) (l:=l) (by omega) hu hz κ m).1,
    C*(24:ℝ)^(J+2),by positivity,?_⟩
  intro h hh z hy hz θ
  have hp := hh.1
  refine (hb h hh z hz.le θ k l le_rfl).trans ((mul_le_mul_of_nonneg_left
    (ha.decay hh hz.le hy (D:=D) (k:=k+l) (by omega) θ) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hp]
  ring

theorem symbol_rotated (A : Set Plane) (N : ℕ) (v : Plane) (i : ℕ) :
    Symbol A N 0 (fun _ _ => rotated v i) := by
  obtain ⟨w,hw⟩ := descend (rotated_periodic v i)
    (continuous_iff_continuousAt.mpr fun t => (rotated_deriv v i t).continuousAt)
  have hc : Control A 0 (fun _ _ => rotated v i) := by
    refine ⟨fun _ _ z _ => ⟨fun _ => w,differentiableAt_const _,
      Eventually.of_forall fun _ => hw⟩,2*‖v‖,by positivity,?_⟩
    intro h hh y hy hz θ
    rw [Real.rpow_zero,mul_one]
    exact rotated_bound _ _ _
  cases N with
  | zero => exact hc
  | succ N =>
    refine ⟨hc,fun j => (Symbol.zero A N _).congr ?_⟩
    intro h hh z hz
    funext t
    simp [part,Dx]

theorem datum_symbol (hg : ConeDecay G c D) (ha : Region A b J)
    (hd : 2*(k+l+N+2)+J+4 ≤ D) (κ m : ℝ) :
    Symbol A N (gweight (m-5/2) k l + b) (fun u z t => datum G κ u m z t k l) := by
  induction N generalizing k l with
  | zero => exact datum_control hg ha (by omega) κ m
  | succ N ih =>
    refine ⟨datum_control hg ha (by omega) κ m,?_⟩
    intro j
    have he : Symbol A N (gweight (m-5/2) k l + b - 1)
        (fun u z t => rawGrad (datum G κ u m z t) k l (basisVec j) t) := by
      unfold rawGrad
      apply Symbol.sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hs := ((symbol_rotated A N (basisVec j) i).scale (l.choose i:ℂ)).mul
        (ih (k:=k+1) (l:=l-i) (by omega))
      refine hs.relax ?_
      unfold gweight
      rw [Nat.cast_sub (by omega : i ≤ l)]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    apply he.congr
    intro h hh z hz
    funext θ
    exact ((datum_gradient hg (k:=k) (l:=l) (by omega) hh hz κ m).2 (basisVec j) θ).symm

#print axioms decay_strip
#print axioms Region.nonneg
#print axioms Region.decay
#print axioms datum_control
#print axioms symbol_rotated
#print axioms datum_symbol
end Helmholtz.P1S5Cone
end

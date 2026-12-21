import P1S5RealJets
import P1S5Field

/-!
Class C. Lemma 5.9, source/main.tex 3072–3081, 3197–3205.
Concrete data of the generator. One constant works simultaneously for
all the angular jets, the vertical strip and the oblique directions.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open Helmholtz.P1S5Flow
set_option maxHeartbeats 1350000

def datum (G : Plane → ℂ) (κ h m : ℝ) (z : Plane) (θ : ℝ) : GeneratorData :=
  component G κ h m z θ

variable {h θ m c : ℝ} {s r J D : ℕ} {G : Plane → ℂ} {z : Plane}

theorem decay_le (hh : h ∈ Ioc 0 1) (hs : 1+2*s ≤ D)
    (z : Plane) (θ : ℝ) : decay s D h z θ ≤ 1 := by
  unfold decay
  split
  · norm_num
  rename_i hc
  have hw := (W_bounds hh hc z).1
  have hp := zero_lt_one.trans_le hw
  exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hw hs)

theorem decay_gain (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1)
    (hd : 2*r+J+4 ≤ D) (hs : s ≤ r)
    (he : 1/8 ≤ |sin θ| ∨ 1/4 ≤ |z 1|) :
    decay s D h z θ ≤ (12:ℝ)^(J+2)*h^((J:ℝ)+2) := by
  have hp := hh.1
  unfold decay
  split
  · positivity
  rename_i hc
  obtain ⟨hw,hb⟩ := weight_basic (p:=intercept z θ) hp hc
  have hq : 1/12 ≤ h*lineWeight h θ (intercept z θ) := by
    rcases he with he|he
    · linarith [abs_nonneg (intercept z θ)]
    linarith [vertical_separation (θ:=θ) zero_le_one hz he]
  have ht := extra_gain hw hp (by norm_num : (0:ℝ) < 1/12) hq hs hd
  rw [← show ((J+2:ℕ):ℝ) = (J:ℝ)+2 by norm_num,Real.rpow_natCast]
  norm_num [W] at ht ⊢
  exact ht

theorem generator_bound (hG : ConeDecay G c D) (hd : 2*r+J+4 ≤ D) (κ m : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ,
      Gen (datum G κ h m z θ) r h (m-5/2) A 1 ∧
      ((1/8 ≤ |sin θ| ∨ 1/4 ≤ |z 1|) →
        Gen (datum G κ h m z θ) r h (m-5/2) A (h^((J:ℝ)+2))) := by
  obtain ⟨C,hC,hb⟩ := uniform_component hG (by omega : 1+2*r ≤ D) κ m
  refine ⟨C*12^(J+2),by positivity,?_⟩
  intro h hh z hz θ
  have hp := hh.1
  constructor
  · intro k l hkl
    have hc : C ≤ C*12^(J+2) := le_mul_of_one_le_right hC
      (one_le_pow₀ (by norm_num))
    exact (hb h hh z hz θ k l hkl).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hc (by positivity))
      (decay_le hh (by omega : 1+2*(k+l) ≤ D) z θ)
      (decay_nonneg hp _ _ _ _) (by positivity))
  intro he k l hkl
  refine (hb h hh z hz θ k l hkl).trans
    ((mul_le_mul_of_nonneg_left (decay_gain hh hz hd hkl he) (by positivity)).trans_eq ?_)
  ring

#print axioms decay_le
#print axioms decay_gain
#print axioms generator_bound
end Helmholtz.P1S5Cone
end

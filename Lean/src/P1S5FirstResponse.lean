import P1S5TaylorAt
import P1S5InterceptWave

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
The first preprojection term of each recursively built phase is
obtained from the real generator by the signs +1 and −1. The
remainder estimate is uniform on the closed unit disk.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone Helmholtz.P1S5Angular Real Set
open scoped ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

def FirstResponse (G : Plane → ℂ) (κ h m s : ℝ) (U : ListField) : Prop :=
  ∀ z : Plane, ‖z‖ ≤ 1 → ∀ t,
    asReal (U h z 0 0) t = anti s (atPoint (generator G κ h m) 0 z t)

variable {G : Plane → ℂ} {c h κ m s B : ℝ} {J D : ℕ}
    {U : ListField} {F : Family} {z : Plane}

theorem first_left (hu : Built G κ m B J left U) (hj : 0 < J) (hh : h ∈ Ioc 0 1) :
    FirstResponse G κ h m 1 U := by
  intro z hz t
  rw [(hu h hh z hz).1 0 hj 0 (by omega),diff,left,pair_first,anti_eq]
  simp only [datum,component,iteratedDeriv_zero,Complex.ofReal_one,one_mul]
  ring

theorem first_right (hu : Built G κ m B J right U) (hj : 0 < J) (hh : h ∈ Ioc 0 1) :
    FirstResponse G κ h m (-1) U := by
  intro z hz t
  rw [(hu h hh z hz).1 0 hj 0 (by omega),diff,right,pair_first_inverse,anti_eq]
  simp only [datum,component,iteratedDeriv_zero,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem first_stack (hu : Built G κ m B J F U) (hj : 0 < J) (hh : h ∈ Ioc 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Plane, ‖z‖ ≤ 1 →
      Graph (U h z 0 0) (U h z 0 1) ∧ Graph (U h z 0 1) (U h z 0 2) ∧
        ‖U h z 0 2‖ ≤ C := by
  let p := weight (m-5/2) 0 0 + 1/2
  have hp := hh.1
  refine ⟨|B| * h^(p-((2:ℕ):ℝ)),by positivity,?_⟩
  intro z hz
  obtain ⟨hs,hb⟩ := (hu h hh z hz).2 0 hj
  refine ⟨hs 0 (by omega),hs 1 (by unfold retained; omega),?_⟩
  apply (hb 2 (by unfold retained; omega)).trans
  have hg := gain_mem J hh z
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_abs_self B) hg.1).trans
      (mul_le_of_le_one_right (abs_nonneg B) hg.2)) (by positivity)

theorem first_taylor (hg : ConeDecay G c D) (hd : 8 ≤ D) (hh : h ∈ Ioc 0 1)
    (hf : FirstResponse G κ h m s U) (hz : ‖z‖ ≤ 1)
    {X Y : Wave} (hv : ∀ w : Plane, ∀ t, asReal (differential X Y w) t =
      anti s ((intercept w t:ℂ) * atPoint (generator G κ h m) 1 z t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Plane, ‖y‖ ≤ 1 →
      ‖U h y 0 0 - U h z 0 0 - differential X Y (y-z)‖ ≤ C*‖y-z‖^2 := by
  obtain ⟨C,hC,hr⟩ := generator_taylor hg hd hh κ m
  refine ⟨‖anti s‖*C,by positivity,?_⟩
  intro y hy
  apply real_bound (by positivity)
  intro t
  change ‖asReal (U h y 0 0) t - asReal (U h z 0 0) t - asReal (differential X Y (y-z)) t‖ ≤ _
  rw [hf y hy,hf z hz,hv,← map_sub,← map_sub,mul_assoc]
  exact ((anti s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hr _ hy _ hz t) (norm_nonneg _))

#print axioms first_left
#print axioms first_right
#print axioms first_stack
#print axioms first_taylor
end Helmholtz.P1S5Flow
end

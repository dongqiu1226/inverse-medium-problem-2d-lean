import P1S5Iterate
import Helmholtz.P1S5Oblique

/-!
Class C. Lemma 5.9, source/main.tex 3050–3058, 3072–3104.
Construct both recursive lists from the actual profile. The same
choice of waves satisfies the ordinary and the improved bound.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1350000

def gain (J : ℕ) (h : ℝ) (z : Plane) :=
  if 1/4 ≤ |z 1| then h^((J:ℝ)+2) else 1

abbrev ListField := ℝ → Plane → Prefix
def Built (G : Plane → ℂ) (κ m B : ℝ) (J : ℕ) (F : Family) (U : ListField) :=
  ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 →
    Generates F (datum G κ h m z) (U h z) J J ∧
    Graded (U h z) J J h (m-5/2) B (gain J h z)

def left : Family := fun a => pairAction a
def right : Family := fun a => (pairAction a).symm

variable {G : Plane → ℂ} {J D : ℕ} {h c κ m B : ℝ} {z : Plane}
    {F : Family} {U : ListField}

theorem gain_mem (J : ℕ) (hh : h ∈ Ioc 0 1) (z : Plane) : gain J h z ∈ Icc 0 1 := by
  have hp := hh.1
  unfold gain
  split
  · exact ⟨by positivity,Real.rpow_le_one hp.le hh.2 (by positivity)⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem actual_input (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D) (κ m : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 →
      Input (datum G κ h m z) (3*J) h (m-5/2) A (gain J h z) := by
  obtain ⟨A,ha,hb⟩ := generator_bound hG hd κ m
  refine ⟨A,ha,?_⟩
  intro h hh z hz
  refine ⟨datum_periodic _ _ _ _ _,datum_cont hG (by omega) κ m hh hz,
    datum_chain hG (by omega) κ m hh hz,?_⟩
  intro θ
  unfold gain
  split
  · rename_i he
    exact (hb h hh z hz θ).2 (.inr he)
  exact (hb h hh z hz θ).1

theorem build (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D) (κ m : ℝ)
    (hf : Preserves F) (hr : Regular F) (hm : ∀ A : ℝ, 0 ≤ A → ∀ d, ∃ c, Moves d A F c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ U : ListField, Built G κ m B J F U := by
  obtain ⟨A,ha,he⟩ := actual_input hG hd κ m
  obtain ⟨B,hb,ht⟩ := construct hf hr (hm A ha) (le_refl J)
  have hu : ∀ (h : ℝ) (z : Plane), ∃ u : Prefix, h ∈ Ioc 0 1 → ‖z‖ ≤ 1 →
      Generates F (datum G κ h m z) u J J ∧
      Graded u J J h (m-5/2) B (gain J h z) := by
    intro h z
    by_cases hy : h ∈ Ioc 0 1 ∧ ‖z‖ ≤ 1
    · obtain ⟨u,hu⟩ := ht hy.1 (gain_mem J hy.1 z) (he h hy.1 z hy.2)
      exact ⟨u,fun _ _ => hu⟩
    exact ⟨0,fun hh hz => (hy ⟨hh,hz⟩).elim⟩
  choose U hU using hu
  exact ⟨B,hb,U,fun h hh z hz => hU h z hh hz⟩

theorem build_left (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D) (κ m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ U : ListField, Built G κ m B J left U :=
  build hG hd κ m pair_preserves pair_regular (fun _ ha d => pair_control d ha)

theorem build_right (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D) (κ m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ U : ListField, Built G κ m B J right U :=
  build hG hd κ m pair_inverse_preserves pair_inverse_regular
    (fun _ ha d => inverse_control d ha)

#print axioms gain_mem
#print axioms actual_input
#print axioms build
#print axioms build_left
#print axioms build_right
end Helmholtz.P1S5Flow
end

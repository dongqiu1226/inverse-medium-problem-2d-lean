import ScClockMoment

/-!
Lemma 4.2, equations (825) and (868). Choose a
single commutator constant before the time parameter.
This supplies the family estimate used by the moving cutoffs.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {a : ClockSymbol}

theorem clock_cap (ha : RegularClock a) : ∃ D : ℝ, 0 < D ∧ ∀ t, momentCap (a t) D := by
  choose C hC hb using fun n : ℕ ↦ clock_moment n ha
  have h₀ : 0 ≤ ∑ n ∈ Finset.range 6, C n :=
    Finset.sum_nonneg fun n _ ↦ (hC n).le
  refine ⟨(∑ n ∈ Finset.range 6, C n)+1,by positivity,?_⟩
  intro t n hn x z
  exact (hb n t x z).trans ((Finset.single_le_sum (f := C) (fun j _ ↦ (hC j).le)
    (Finset.mem_range.mpr (show n < 6 by omega))).trans (le_add_of_nonneg_right zero_le_one))

theorem clock_family {ι : Type*} [Fintype ι] (g : ι → ClockSymbol)
    (hg : ∀ i, RegularClock (g i)) :
    ∃ D : ℝ, 0 < D ∧ ∀ i t, momentCap (g i t) D := by
  classical
  choose C hC hb using fun i ↦ clock_cap (hg i)
  have hn : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun _ _ ↦ (hC _).le
  refine ⟨(∑ i,C i)+1,by positivity,?_⟩
  intro i t
  exact moment_enlarge (hb i t) ((Finset.single_le_sum (f := C) (fun j _ ↦ (hC j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

theorem clock_budget (ha : RegularClock a) : ∃ D : ℝ, 0 < D ∧ ∀ t, KernelBudget (a t) D := by
  obtain ⟨A,hA,ha'⟩ := clock_cap ha
  have hl : RegularClock (fun t ↦ lapSym (a t)) :=
    clock_product ha (b := fun z ↦ ‖z.2‖^2) (contDiff_snd.norm_sq ℝ)
  obtain ⟨B,hB,hb⟩ := clock_cap hl
  have hm (i : Coord) : RegularClock (fun t ↦ momentumSym (a t) i) :=
    clock_product ha (b := fun z ↦ component z.2 i) (contDiff_snd.inner ℝ contDiff_const)
  have hx (i : Coord) : RegularClock (fun t ↦ dxSym (a t) i) := clock_step ha _
  have hy (i : Coord) : RegularClock (fun t ↦ dxSym (dxSym (a t) i) i) := clock_step (hx i) _
  obtain ⟨C,hC,hc⟩ := clock_family _ hm
  obtain ⟨D,hD,hd⟩ := clock_family _ hx
  obtain ⟨E,hE,he⟩ := clock_family _ hy
  exact ⟨A+B+C+D+E,by positivity,fun t ↦
    ⟨moment_enlarge (ha' t) (by linarith),moment_enlarge (hb t) (by linarith),
      fun i ↦ moment_enlarge (hc i t) (by linarith),
      fun i ↦ moment_enlarge (hd i t) (by linarith),
      fun i ↦ moment_enlarge (he i t) (by linarith)⟩⟩

theorem clock_commutator (api : FreeTestCalculus) {α : ℝ} (hα : 0 < α)
    (C : ℝ) (J₂ : Plane → List Plane → ℝ) {ι : Type*} [Fintype ι]
    (g : ι → ClockSymbol) (hg : ∀ i, RegularClock (g i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, 0 < h → h ≤ 1 → phaseScale h ≤ 1 →
      ∀ m : Plane → ℝ, ContDiff ℝ ∞ m → FirstBound m C → (∀ x, α ≤ m x) →
      (∀ v vs x, |along (step m v) vs x| ≤ J₂ v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ p : Weights m, ∀ i t, ∀ A L : Op,
      kernelAction A (leftPhase h (g i t)) →
      kernelAction L (leftPhase h (hamiltonAction m (g i t))) →
      ∃ J : Op, ∀ σ : ℝ, |σ| = 1 → CommutesOnGraph (operator p h) σ h A ((σ:ℂ) • J) ∧
        ‖(σ:ℂ) • J - (σ:ℂ) • L‖ ≤ K*micro h := by
  classical
  choose D hD hd using fun i ↦ clock_budget (hg i)
  choose B hB hb using fun i ↦ commutator_825 api hα (hD i) C J₂
  have hn : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun _ _ ↦ (hB _).le
  refine ⟨(∑ i, B i)+1,by positivity,?_⟩
  intro h hh hu hs m hm hf hp hv p i t A L hA hL
  obtain ⟨J,_,hj⟩ := hb i h hh hu hs m hm hf hp hv p (g i t) (clock_freeze (hg i) t)
    (hd i t) A L hA hL
  refine ⟨J,?_⟩
  intro σ hσ
  exact ⟨(hj σ hσ).1,(hj σ hσ).2.trans
    (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (f := B) (fun j _ ↦ (hB j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)) (by unfold micro; positivity))⟩

#print axioms clock_cap
#print axioms clock_family
#print axioms clock_budget
#print axioms clock_commutator

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

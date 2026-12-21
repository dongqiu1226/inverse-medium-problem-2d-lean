import GeStationaryBumps

/-!
Lemma 5.7, line 1864. Classification C.
Normalize the actual sum of squares. The common arclength C³
budget is obtained from periodic regularity and a finite sum.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {ι : Type} [Fintype ι] {L δ : ℝ}

def totalSquare (g : Cuts ι) (t : ℝ) := ∑ i, (g i t)^2

def normalize (g : Cuts ι) (i : ι) (t : ℝ) := g i t/Real.sqrt (totalSquare g t)

theorem arc_normalize (hL : 0 < L) {g : Cuts ι}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hp : ∀ i, Function.Periodic (g i) L)
    (hn : ∀ i t, 0 ≤ g i t) (hc : ∀ t : ℝ, ∃ i, 0 < g i t)
    {Ω : ι → Set ℝ} (ha : ∀ i, tsupport (g i) ⊆ Ω i) :
    ∃ A : ℝ, 1 ≤ A ∧ ArcCover (normalize g) Ω L A := by
  have hs (t : ℝ) : 0 < totalSquare g t := by
    obtain ⟨i,hi⟩ := hc t
    exact (pow_pos hi 2).trans_le (Finset.single_le_sum
      (f := fun j ↦ (g j t)^2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hC : ContDiff ℝ ∞ (totalSquare g) := by
    unfold totalSquare
    exact ContDiff.sum fun i _ ↦ (hg i).pow 2
  have hN (i : ι) : ContDiff ℝ ∞ (normalize g i) :=
    (hg i).div (hC.sqrt (fun t ↦ (hs t).ne')) (fun t ↦ (Real.sqrt_pos.mpr (hs t)).ne')
  have hP (i : ι) : Function.Periodic (normalize g i) L := by
    intro t
    have h₀ : totalSquare g (t+L) = totalSquare g t :=
      Finset.sum_congr rfl (fun j _ ↦ congrArg (fun u ↦ u^2) (hp j t))
    rw [normalize,normalize,hp i t,h₀]
  choose A hA hB using fun i ↦ periodic_control hL 3 (hN i) (hP i)
  have hh : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ ↦ (hA i).le)
  refine ⟨1+∑ i, A i,le_add_of_nonneg_right hh,⟨fun i ↦ (hN i).continuous.measurable,
    fun i t ↦ div_nonneg (hn i t) (Real.sqrt_nonneg _),?_⟩,?_⟩
  · intro t
    simp only [normalize,div_pow,← Finset.sum_div,Real.sq_sqrt (hs t).le]
    exact div_self (hs t).ne'
  intro i
  have hi : A i ≤ ∑ j, A j :=
    Finset.single_le_sum (f := A) (fun j _ ↦ (hA j).le) (Finset.mem_univ i)
  refine ⟨(hB i).mono (hi.trans (le_add_of_nonneg_left zero_le_one)),hP i,?_⟩
  refine Set.Subset.trans (closure_mono ?_) (ha i)
  intro t ht he
  exact ht (by simp [normalize,he])

theorem arc_cover (hL : 0 < L) (hd : 0 < δ) :
    ∃ (T : Finset ℝ) (χ : Cuts T) (A : ℝ),
      1 ≤ A ∧ ArcCover χ (fun i : T ↦ patch L δ i.val) L A := by
  obtain ⟨T,hT⟩ := finite_centers hd hL
  let g : Cuts T := fun i ↦ localized hd L i.val
  have hc (t : ℝ) : ∃ i, 0 < g i t := by
    obtain ⟨a,ha,hp⟩ := hT t
    exact ⟨⟨a,ha⟩,hp⟩
  obtain ⟨A,hA,hh⟩ := arc_normalize (g := g) hL
    (fun i ↦ localized_regular hd L i.val) (fun i ↦ localized_periodic hd hL i.val)
    (fun _ _ ↦ (edgeBump hd).nonneg) hc (fun i ↦ localized_support hd L i.val)
  exact ⟨T,normalize g,A,hA,hh⟩

#print axioms arc_normalize
#print axioms arc_cover
end Helmholtz.Paper.Stationary
end

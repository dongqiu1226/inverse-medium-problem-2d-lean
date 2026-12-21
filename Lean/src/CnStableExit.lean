import CnBend

/-!
Appendix A. A positive C¹ metric for which all unit-energy rays leave a fixed disk has a first-derivative neighborhood with the same exit property. No common second-derivative bound for the varied metrics is used.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

variable {m : Fn} {C R : ℝ}

theorem stable_exit (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hl : leaves m R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : Fn) (D : ℝ), Coefficient n D → C1Close n m δ →
      leaves n R := by
  have hC := hm.cp
  by_contra! hh
  have bad (i : ℕ) : ∃ (n : Fn) (D : ℝ) (z : ℝ → State),
      Coefficient n D ∧ C1Close n m (toleranceAt C i) ∧ actual n z ∧
        level n (z 0)=1 ∧ ∀ t : ℝ, 0 ≤ t → ‖(z t).1‖ ≤ R := by
    obtain ⟨n,D,hD,hn,hb⟩ := hh _ (tol_pos hC i)
    unfold leaves at hb
    push_neg at hb
    obtain ⟨X,p,hx,he,_,h⟩ := hb
    exact ⟨n,D,path X p,hD,hn,hx,he,h⟩
  choose M D Z h using bad
  have hB (i : ℕ) : Bounds (M i) (2*C) :=
    jet_bounds hm ((min_le_left _ _).trans (half_le_self (by positivity))) (h i).2.1
  have hD (i : ℕ) := classical_contdiff (h i).1
  have hZ (i : ℕ) := (h i).2.2.1
  have he (i : ℕ) := (h i).2.2.2.1
  have hu (i : ℕ) := (h i).2.2.2.2
  have hi (i : ℕ) : ‖Z i 0‖ ≤ |R|+2*C+1 := by
    have hp := level_shell (hB i) (Z i 0)
    rw [shell,he i,one_mul] at hp
    have hb := hp.trans_le ((hB i).upper _)
    rw [Prod.norm_def]
    apply max_le
    · exact (hu i 0 le_rfl).trans (by linarith [le_abs_self R])
    · nlinarith [abs_nonneg R,sq_nonneg (‖(Z i 0).2‖-1)]
  have hf (i : ℕ) : |level (M i) (Z i 0)| ≤ 1 := by rw [he i,abs_one]
  have hc : convergesC1 M m := by
    intro η hη
    filter_upwards [tol_small C hη] with i hi
    intro x
    exact ⟨((h i).2.1 x).1.trans hi.le,((h i).2.1 x).2.trans hi.le⟩
  have hL : Tendsto (fun i ↦ level (M i) (Z i 0)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ (he i).symm)
  have hi' := exact_defect hB hD hZ (by positivity : 0 < |R|+2*C+1) zero_lt_one hi hf
  obtain ⟨σ,z,hσ,hc',hz,hq,hsol⟩ :=
    hi'.subsolution hm hd hc hL (fun i ↦ level_shell (hB i) _)
  have hmem (t : ℝ) (ht : 0 ≤ t) : ‖(z t).1‖ ≤ R :=
    le_of_tendsto (hz.evaluate t).fst_nhds.norm (Eventually.of_forall (fun i ↦ hu (σ i) t ht))
  have he' : energy m (fun t ↦ (z t).1) (fun t ↦ (z t).2) 0 = 1 :=
    (div_eq_iff (hm.pos _).ne').mpr hq
  obtain ⟨t,ht,hout⟩ := hl _ _ hsol he' (hmem _ le_rfl)
  exact (not_lt.mpr (hmem t ht)) hout

#print axioms stable_exit

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

import ScPhysicalComparison
import ShellDecay

/-!
Lemma 4.7, lines 1140–1143. A physical Fourier cutoff
at ε/h with a spatial cutoff θ. The Sobolev weight uses
the same 2π convention as Section 4's smoothing.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def quarterPrior (v : Signal) (S : ℝ) : Prop :=
  ∃ w : Signal, (∀ᵐ ξ : Plane,
    w ξ = ((bracket ξ ^ (1/4:ℝ):ℝ):ℂ) * physicalFrame v ξ) ∧ ‖w‖ ≤ S

def flatCut (β : Plane → ℝ) (ε : ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ (∀ ξ, 0 ≤ β ξ ∧ β ξ ≤ 1) ∧ (∀ ξ, β (-ξ) = β ξ) ∧
    (∀ ξ, ‖ξ‖ ≤ ε → β ξ = 1) ∧ ∀ ξ, 2*ε ≤ ‖ξ‖ → β ξ = 0

variable {β θ : Plane → ℝ} {h ε S : ℝ} {v w : Signal} {P : Op} {B : ℝ → Op}

theorem norm_scaled (hh : 0 < h) (ξ : Plane) :
    ‖scaled h ξ‖ = h*‖scaled 1 ξ‖ := by
  rw [show scaled h ξ = h • scaled 1 ξ by simpa using scaled_comp h 1 ξ,
    norm_smul,Real.norm_eq_abs,abs_of_pos hh]

theorem quarter_tail_point (hh : 0 < h) (he : 0 < ε) (hb : flatCut β ε) (ξ : Plane) :
    ‖1-(β (scaled h ξ):ℂ)‖ ≤
      ε^(-1/4:ℝ)*h^(1/4:ℝ)*bracket ξ^(1/4:ℝ) := by
  have hbr := (norm_nonneg _).trans (bracket_dominates ξ)
  by_cases ht : ‖scaled h ξ‖ ≤ ε
  · rw [hb.2.2.2.1 _ ht,Complex.ofReal_one,sub_self,norm_zero]
    positivity
  have h1 : ε ≤ h*bracket ξ := by
    rw [norm_scaled hh] at ht
    exact (le_of_not_ge ht).trans (mul_le_mul_of_nonneg_left (bracket_dominates ξ) hh.le)
  have h2 := Real.rpow_le_rpow he.le h1 (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [Real.mul_rpow hh.le hbr] at h2
  have h3 : ‖1-(β (scaled h ξ):ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hb.2.1 _).2)]
    exact sub_le_self _ (hb.2.1 _).1
  refine h3.trans ?_
  rw [mul_assoc,show (-1/4:ℝ) = -(1/4) by norm_num,Real.rpow_neg he.le]
  rw [← div_eq_inv_mul]
  exact (one_le_div (by positivity : 0 < ε^(1/4:ℝ))).mpr h2

theorem quarter_tail (hh : 0 < h) (he : 0 < ε) (hb : flatCut β ε)
    (hB : Acts physicalFrame B (fun ξ ↦ (β ξ:ℂ))) (hv : quarterPrior v S) :
    ‖v-B h v‖ ≤ ε^(-1/4:ℝ)*h^(1/4:ℝ)*S := by
  obtain ⟨w,hw,hs⟩ := hv
  let A := ε^(-1/4:ℝ)*h^(1/4:ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have h : ‖physicalFrame (v-B h v)‖ ≤ ‖(A:ℂ) • w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (physicalFrame v) (physicalFrame (B h v)),
      hB h hh v,Lp.coeFn_smul (A:ℂ) w,hw] with ξ hx hy hz hu
    rw [hx,Pi.sub_apply,hy,
      show physicalFrame v ξ - (β (scaled h ξ):ℂ)*physicalFrame v ξ =
        (1-(β (scaled h ξ):ℂ))*physicalFrame v ξ by ring,hz,Pi.smul_apply,hu,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg
        ((norm_nonneg _).trans (bracket_dominates ξ)) _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quarter_tail_point hh he hb ξ) (norm_nonneg _)
  rw [LinearIsometryEquiv.norm_map,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ha] at h
  exact h.trans (mul_le_mul_of_nonneg_left hs ha)

theorem split_quarter (hh : 0 < h) (he : 0 < ε) (hb : flatCut β ε)
    (hB : Acts physicalFrame B (fun ξ ↦ (β ξ:ℂ))) (hn : ‖B h‖ ≤ 1)
    (hp : spatial θ P) (hc : ‖P‖ ≤ 1)
    (hone : ∀ᵐ x : Plane, v x ≠ 0 → θ x = 1) (hv : quarterPrior v S) :
    ‖v - P (B h v)‖ ≤ ε^(-1/4:ℝ)*h^(1/4:ℝ)*S ∧ ‖P (B h v)‖ ≤ ‖v‖ := by
  have hfix : P v = v := by
    apply Lp.ext
    filter_upwards [hp v,hone] with x hx hy
    by_cases he' : v x = 0
    · simp [hx,he']
    simp [hx,hy he']
  have heq : v - P (B h v) = P (v-B h v) := by rw [map_sub,hfix]
  have hP (f : Signal) : ‖P f‖ ≤ ‖f‖ :=
    (P.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  rw [heq]
  exact ⟨(hP _).trans (quarter_tail hh he hb hB hv),
    (hP _).trans (((B h).le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) hn))⟩

#print axioms norm_scaled
#print axioms quarter_tail_point
#print axioms quarter_tail
#print axioms split_quarter

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

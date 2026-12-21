import CnGrafUniform

/-!
Paper Lemma 3.2. The input slice is exactly the positive-real evaluation of
Lemma 3.1, with a datum norm Y. The local cut estimate is the output of
Lemma 2.2 at the lower cutoff αK₀. All constants are fixed before the choices
of medium, K, k, N, or harmonic datum. The input and output H² domains have
radii 6 and 17/16 respectively.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


open Helmholtz.Radial.SignedGraf (Recurrence)

theorem dominate_density {L P A Y W : ℝ} (hP : 0 ≤ P) (hY : 0 ≤ Y)
    (hL : 0 ≤ L) (hA : A ≤ L) (hW : W ≤ L) :
    A*Real.exp (W*P)*Y ≤ L*Real.exp (L*P)*Y :=
  mul_le_mul_of_nonneg_right (mul_le_mul hA (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hW hP)) (Real.exp_pos _).le hL) hY

theorem lemma_3_2 {H : Profile} (h : Nicholson H) (d : Relations H) (hr : Recurrence H)
    (hg : GrafFormula H) (hG : FreeGreen H) (hP : Herglotz) (hp : PoissonInterior)
    {K₀ α B C D : ℝ} (hα : 0 < α) (hα' : α < 1) (hK₀ : 0 < K₀)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {A : Set Medium} {R : Medium → ℝ → Resolvent}
    (hA : ∀ n ∈ A, OriginalMedium n)
    (hb : ∀ n ∈ A, ∀ x, |n x-1| ≤ B)
    (hR : ∀ n ∈ A, ∀ k : ℝ, α*K₀ ≤ k → cutResolvent (R n k) n k 1 (9/8))
    (hcut : ResolventBound A R (α*K₀) C) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, 1 ≤ N →
      16*K ≤ (N:ℝ) → ∀ k ∈ Icc (α*K) K, ∀ n ∈ A, ∀ U : TotalField,
      totalSolution n k U → ∀ Y : ℝ, 0 ≤ Y → ∀ u : Field,
      EntireSlice n k u (D*(1+k)^3*Y) →
      ∃ g : CircleL2, ‖g‖ ≤ L*Real.exp (L*penalty K N)*Y ∧
        Htwo (17/16) (u-synthesisValue U g) (L*Real.exp (-c*(N:ℝ))*Y) := by
  have ha := mul_pos hα hK₀
  obtain ⟨J,hJ,hj⟩ := SignedGraf.envelope h hr ha
  obtain ⟨T,hT,ht⟩ := interior_homogeneous hp (r := 17/16) (R := 9/8)
    (by norm_num) (by norm_num) hB
  let L := max (windowRate α) (max (densityCost J D) (errorCost T C B (α*K₀) D))
  have hw : windowRate α ≤ L := le_max_left _ _
  have h₀ : densityCost J D ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : errorCost T C B (α*K₀) D ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hL := (windowRate_pos hα).trans_le hw
  refine ⟨L,retained,hL,retained_pos,?_⟩
  intro K hK N hN hN' k hk n hn U hU Y hY u hu
  have hK' := hK₀.trans_le hK
  have hk₀ := (mul_le_mul_of_nonneg_left hK hα.le).trans hk.1
  obtain ⟨g,hg₁,hg₂⟩ := same_density h d hg hG hP hα hK' hk.1 hk.2 hN hN'
    hB hC hD hY ha hk₀ hJ (fun y j ↦ hj k (radius y) hk₀ (radius_min y) j)
    hT ht (hA n hn) (hb n hn) (hR n hn k hk₀) (hcut n hn k hk₀) hU hu
  exact ⟨g,hg₁.trans (dominate_density (penalty_nn hK' N) hY hL.le h₀ hw),
    hg₂.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le) hY)⟩

#print axioms dominate_density
#print axioms lemma_3_2

end Helmholtz.Direct.Comparison
end

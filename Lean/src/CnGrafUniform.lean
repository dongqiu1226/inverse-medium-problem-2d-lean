import CnGrafOperators

/-!
Lemma 3.2, lines 650–659. Combine the local transfer, interior elliptic
estimate and the geometric series. The same g is used in both conclusions.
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


open Helmholtz.Radial.SignedGraf (cost Recurrence)

def densityCost (A D : ℝ) := Real.sqrt (2*π)*A*(sourceCost*D)
def errorCost (T C B a D : ℝ) :=
  T*transferCost C B*tailCost a*sourceCost*D*algebraic 6

variable {n : Medium} {k B C a D A T Y K α : ℝ} {N : ℕ}
variable {H : Profile} {R : Resolvent} {u : Field} {U : TotalField}

theorem polynomial_error (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hT : 0 < T) (ha : 0 < a) (hY : 0 ≤ Y)
    (hn : 1 ≤ N) (hN : 16*k ≤ (N:ℝ)) :
    T*(1+k)^2 * (transferCost C B*(1+k) *
      (tailCost a*decay^N * (sourceCost*D*(1+k)^3*Y))) ≤
      errorCost T C B a D*Real.exp (-retained*(N:ℝ))*Y := by
  have h₁ := transfer_nn hC hB
  have h₂ := tailCost_pos ha
  have h₃ := sourceCost_nn
  have he := mul_le_mul_of_nonneg_left (sixth_power hk hn hN)
    (show 0 ≤ T*transferCost C B*tailCost a*sourceCost*D*Y by positivity)
  unfold errorCost
  linarith only [he]

def InteriorConstant (B T : ℝ) : Prop :=
  ∀ (m : Medium) (z : ℂ) (f : Field), Continuous m → (∀ x, |m x-1| ≤ B) →
    Continuous f → LocalEquation (9/8) m z f →
    Htwo (17/16) f (T*(1+‖z‖)^2*diskNorm (9/8) f)

theorem same_density (h : Nicholson H) (d : Relations H)
    (hg : GrafFormula H) (hG : FreeGreen H) (hP : Herglotz)
    (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (hk' : k ≤ K)
    (hn : 1 ≤ N) (hN : 16*K ≤ (N:ℝ))
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hY : 0 ≤ Y)
    (ha : 0 < a) (ha' : a ≤ k)
    (hA : 0 < A) (h₀ : ∀ y j, ‖H j (k*radius y)‖ ≤ cost A k j)
    (hT : 0 < T) (ht : InteriorConstant B T)
    (hm : OriginalMedium n) (hb : ∀ x, |n x-1| ≤ B)
    (hR : cutResolvent R n k 1 (9/8)) (hr : ‖R‖ ≤ C/k)
    (hU : totalSolution n k U) (hu : EntireSlice n k u (D*(1+k)^3*Y)) :
    ∃ g : CircleL2, ‖g‖ ≤ densityCost A D*Real.exp (windowRate α*penalty K N)*Y ∧
      Htwo (17/16) (u-synthesisValue U g)
        (errorCost T C B a D*Real.exp (-retained*(N:ℝ))*Y) := by
  obtain ⟨S,hs,hi,hw,_⟩ := realize_source hu
  have hk₀ := ha.trans_le ha'
  have hh : 16*k ≤ (N:ℝ) := by linarith
  have h₁ := sourceCost_nn
  have h₂ := tailCost_pos ha
  have h₃ := decay_pos
  have hs' : (∫ y, ‖S y‖) ≤ sourceCost*D*(1+k)^3*Y :=
    hi.2.2.trans_eq (by ring)
  let E := tailCost a*decay^N * (sourceCost*D*(1+k)^3*Y)
  have he : 0 ≤ E := by unfold E; positivity
  refine ⟨trial H k S N,window_cost hα hK hk hk' hN d hA hi.2.1 h₀
    (mul_nonneg h₁ hD) hY hs',?_⟩
  have hf (x : Plane) (hx : ‖x‖ ≤ 9/8) :
      ‖freeField H k S x-synthesisValue (incoming k) (trial H k S N) x‖ ≤ E := by
    exact (trial_error h d hg ha ha' hs hi.2.1 h₀ hh hx).2.trans
      (mul_le_mul_of_nonneg_left hs' (by positivity))
  obtain ⟨hc,hq,hv⟩ := graf_transfer hG hP hk₀ hB hC he hm hb hR hr hU hu.1.1
    hs hi.1 hw (trial H k S N) hf
  apply (ht n (k:ℂ) _ hm.1.continuous hb hc hq).mono
  rw [Complex.norm_real,Real.norm_of_nonneg hk₀.le]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    (polynomial_error hk₀ hB hC hD hT ha hY hn hh)

#print axioms polynomial_error
#print axioms same_density

end Helmholtz.Direct.Comparison
end

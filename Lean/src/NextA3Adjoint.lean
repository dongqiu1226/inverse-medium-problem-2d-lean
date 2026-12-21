import NextA3Family
import ShellTail

/-! Lemma 4.2. Adjoint composition for the compactly parametrized
test symbols, proved with a uniform O(h) error. The weaker scaled
estimate is used only at the interface to the time derivative. -/
set_option maxHeartbeats 450000
noncomputable section
namespace Helmholtz.StaticConstruction
open MeasureTheory Set Filter ContinuousLinearMap
open Helmholtz.Interfaces (Pair)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.EscapeGraph (plane_tail)
open Helmholtz.P1S4Test (action Limited action_sub)
open scoped Topology ContDiff InnerProduct

namespace Kernels
variable {A : StaticTest} {y : Index} {b : Pair → ℝ} {h C R S : ℝ} {E : Envelope h C}

theorem flipped (ha : Limited R (A.raw y)) (hb : Limited S b) (hh : 0 < h) (hc : 1 ≤ C)
    (hA : Controlled E (profile (A.raw y) h)) (hB : Controlled E (profile b h)) :
    let X := A.operatorAt y h
    let Y := action h b
    let L := action h (A.value y * b)
    ‖X† * Y - L‖ ≤ (C+C^2+3*C^3)*h ∧ ‖Y† * X - L‖ ≤ (C+C^2+3*C^3)*h := by
  have hu := main_term ha hb hh hc hA hB
  have hv := main_term hb ha hh hc hB hA
  rw [mul_comm b (A.raw y)] at hv
  have hw := hB.skew hh (zero_lt_one.trans_le hc) (reads hb hh) (symmetry b h)
  have hcost : (C^2+3*C^3)*h ≤ (C+C^2+3*C^3)*h := by
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  by_cases hf : A.flipped = true
  · have he : A.value y * b = b - A.raw y * b := by
      funext z
      simp only [Pi.mul_apply,Pi.sub_apply,StaticTest.value,hf,if_true,sub_mul,one_mul]
    have hb' : Limited S (A.raw y*b) := by
      rw [mul_comm]
      exact hb.mul ha.smooth
    have hd : (1 - action h (A.raw y))† = 1 - (action h (A.raw y))† := by
      rw [← star_eq_adjoint,star_sub,star_one,star_eq_adjoint]
    dsimp only [StaticTest.operatorAt]
    have hs := (congrArg (action h) he).trans (action_sub hh hb hb')
    simp only [if_pos hf, hs, hd, sub_mul, one_mul, mul_sub, mul_one]
    constructor
    · rw [sub_sub_sub_cancel_left,norm_sub_rev]
      exact hu.trans hcost
    rw [sub_sub_sub_comm]
    exact ((norm_sub_le _ _).trans (add_le_add hw hv)).trans_eq (by ring)
  have he : A.value y = A.raw y := by
    funext z
    simp only [StaticTest.value,if_neg hf]
  dsimp only [StaticTest.operatorAt]
  rw [if_neg hf,he]
  exact ⟨hu.trans hcost,hv.trans hcost⟩

theorem uniform_products (A : StaticTest) (g : Index → Pair → ℝ)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hlim : ∃ R : ℝ, ∀ y ∈ A.K, Limited R (g y)) :
    ∃ M : ℝ, 0 < M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ y ∈ A.K,
      let X := A.operatorAt y h
      let Y := action h (g y)
      let L := action h (A.value y * g y)
      ‖X† * Y - L‖ ≤ M*h ∧ ‖Y† * X - L‖ ≤ M*h := by
  obtain ⟨R,ha⟩ := A.finite
  obtain ⟨S,hb⟩ := hlim
  obtain ⟨a,h₁,hA⟩ := uniform_profile A.compact A.smooth ha
  obtain ⟨b,h₂,hB⟩ := uniform_profile A.compact hg hb
  obtain ⟨W,hW,ht⟩ := plane_tail
  let C := max 1 ((a+b)*W)
  have hc : 1 ≤ C := le_max_left _ _
  have hc' := zero_lt_one.trans_le hc
  refine ⟨C+C^2+3*C^3,by positivity,?_⟩
  intro h hh y hy
  let E := Arc.commonEnvelope hh.1 hh.2 (add_nonneg h₁.le h₂.le)
    (show Arc.Tails W from ht) (show (a+b)*W ≤ C from le_max_right _ _)
  have hd := (hA h hh.1 y hy).mono (le_add_of_nonneg_right h₂.le)
  have he := (hB h hh.1 y hy).mono (le_add_of_nonneg_left h₁.le)
  exact flipped (E:=E) (ha y hy) (hb y hy) hh.1 hc ⟨hd.1,hd.2.1,hd.2.2⟩
    ⟨he.1,he.2.1,he.2.2⟩

end Kernels

theorem adjoints : AdjointProducts := by
  intro A g hg hlim
  obtain ⟨M,hM,hm⟩ := Kernels.uniform_products A g hg hlim
  filter_upwards [eventually_ge_atTop M] with C hC
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with h hh hu y hy
  have hp : 0 < h := hh
  have hs : h ≤ 1 := (show h < 1 from hu).le
  have he : h ≤ P1S4Moving.gap h := by
    have hv := Real.rpow_le_rpow_of_exponent_ge hp hs
      (show (1-39/40:ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at hv
  have hle := mul_le_mul hC he hp.le (hM.le.trans hC)
  exact (hm h ⟨hp,hs⟩ y hy).imp (fun h => h.trans hle) (fun h => h.trans hle)

#print axioms adjoints
end Helmholtz.StaticConstruction
end

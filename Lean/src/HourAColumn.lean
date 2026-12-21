import HourACutoff

/-!
Uniform two-derivative tail for the rows of the physical synthesis
operator. The two bounds on the columns are obtained from the
point-evaluation norm before any angular basis is selected.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled posPhase)
open Helmholtz.HourD (direct_cyclic)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.Concentration.LocalResolvent (equation testAction)
open Helmholtz.Paper.SmoothRows (RowFamily Total totalSolution anglesOf)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Direct.Cut (synthesisValue)
open scoped ComplexConjugate SchwartzMap Real

variable {r : RowFamily} {U : Total} {u φ : Function2} {n γ : Plane → ℝ}
    {A b B C D h k P R : ℝ}

def testWave (r : RowFamily) (v : CircleL2) (x : Plane) := inner ℂ (r x) v

theorem test_solution (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x) (v : CircleL2) :
    Continuous (testWave r v) ∧ equation (1/k) n (testWave r v) 0 := by
  have he : testWave r v = fun x => (turn:ℂ) * synthesisValue U v x :=
    funext fun x => angle_value (hr x) v
  rw [he]
  obtain ⟨hc,hs,_⟩ := ht v
  refine ⟨continuous_const.mul hc,?_⟩
  intro ψ hψ hp
  obtain ⟨hi,hz⟩ := hs ψ hψ hp
  simp only [mul_assoc (turn:ℂ)]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,hz]; simp⟩

theorem test_small (ht : totalSolution n k U) (hr : ∀ x, anglesOf U r x)
    (hv : rowControl (diskRow 2 r) R) (v : CircleL2) :
    SmallOn (testWave r v) (R*‖v‖) := by
  have hp := (norm_nonneg _).trans (hv.2 0)
  refine ⟨by positivity,(test_solution ht hr v).1,?_⟩
  intro x hx
  have hb := hv.2 x
  rw [disk_eval hx] at hb
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem conjugate_tail (f : Function2) (B h : ℝ) (ξ : Plane) :
    tail B h (fun x => conj (f x)) ξ = tail B h f (-ξ) := by
  have hc : 𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
    rw [← direct_cyclic,← direct_cyclic,direct,direct,← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    have he : posPhase x (-ξ) = conj (posPhase x ξ) := by
      rw [posPhase,posPhase,inner_neg_right,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
        Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [he,map_mul,starRingEnd_self_apply]
  rw [tail,tail,hc,Complex.norm_conj]
  have hn : ‖scaled h (-ξ)‖ = ‖scaled h ξ‖ := by simp [scaled]
  by_cases ht : B < ‖scaled h ξ‖
  · rw [if_pos ht,if_pos (hn.symm ▸ ht),hn]
  · rw [if_neg ht,if_neg (hn.symm ▸ ht)]

theorem column_form (hγ : plateau γ (9/8) (5/4)) (r : RowFamily) (v : CircleL2) :
    column (masked γ (diskRow 2 r)) v = fun x => conj ((sample γ*testWave r v) x) := by
  funext x
  by_cases hx : ‖x‖ ≤ 2
  · erw [column,masked,disk_eval hx,← Complex.coe_smul,inner_smul_right,Pi.mul_apply,
      sample,testWave,map_mul,Complex.conj_ofReal,inner_conj_symm]
  · simp [column,masked,sample,hγ.2.2.2.2 x (by linarith)]

theorem column_result (hγ : plateau γ (9/8) (5/4))
    (he : ∀ v : CircleL2,
      Integrable (fun ξ => tail B h (sample γ * testWave r v) ξ ^ 2) ∧
      (∫ ξ, tail B h (sample γ * testWave r v) ξ ^ 2) ≤ (A*‖v‖)^2) :
    LaplaceTail (masked γ (diskRow 2 r)) h B A := by
  intro v
  rw [column_form hγ]
  simp_rw [conjugate_tail]
  obtain ⟨hi,hb⟩ := he v
  refine ⟨hi.comp_neg,?_⟩
  rw [integral_neg_eq_self (fun ξ => tail B h (sample γ*testWave r v) ξ ^ 2),
    ← mul_pow]
  exact hb

set_option maxHeartbeats 1400000 in
theorem elliptic_tail (hγ : plateau γ (9/8) (5/4)) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hR : 0 ≤ R) :
    ∃ B A : ℝ, 1 < B ∧ 0 ≤ A ∧
      ∀ n : Plane → ℝ, MediumBound n C → (Coefficient n D ∨ Sobolev52 n D) →
      ∀ h k : ℝ, 0 < h → h ≤ 1 → 0 < k → (h*k)^2 ≤ P →
      ∀ (U : Total) (r : RowFamily), totalSolution n k U → (∀ x, anglesOf U r x) →
      rowControl (diskRow 2 r) R → LaplaceTail (masked γ (diskRow 2 r)) h B (A*h^2) := by
  let b := 1+2*P*C
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have he : 2*P*C ≤ b^2 := by nlinarith [show 0 ≤ 2*P*C by positivity,show b = 1+2*P*C by rfl]
  obtain ⟨J,hJ,hpar,hm⟩ := even_cut (zero_lt_one.trans_le hb)
  obtain ⟨K,hK⟩ := frequency_cut_exists (by linarith : 0 < 4*b)
  obtain ⟨L,hL,hcut⟩ := (sample_test hγ).nested 2
  have hprice := final_nn K J hP hC hD
  refine ⟨2*(4*b),finalPrice K J P C D*L*R,by linarith,by positivity,?_⟩
  intro n hn hprior h k hh hu hk hp U r ht hr hctrl
  apply column_result hγ
  intro v
  have hv := test_small ht hr hctrl v
  have X : Experiment n (testWave r v) h k P C :=
    ⟨hn,hv.2.1,(test_solution ht hr v).2,hk,hh,hu,hp⟩
  have hs := X.second_pass hK hJ hb le_rfl he hpar hm hD hprior (sample_test hγ).1
    (hcut _ _ hv)
  obtain ⟨hi,hb⟩ := tail_of_derivative ((sample_test hγ).1.cut hv.2.1) hK hs
  exact ⟨hi,hb.trans_eq (by ring)⟩

end Helmholtz.Nontrapping.ShellGain.Elliptic
end

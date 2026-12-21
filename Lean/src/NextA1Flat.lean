import NextA1FlatInterior

/-! Recover both scaled estimates of Lemma 4.5 from the single
ordinary Poisson estimate in §3. The pointwise estimate holds for
every continuous representative of a weak H² field. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter MeasureTheory
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.Paper.SmoothRows
open Helmholtz.P1S4Resolvent (area)

namespace Flat

theorem cost {h P : ℝ} (hh : 0 < h) (hs : h ≤ 1) (w : Signal)
    (v : FirstJet) (Q : SecondJet)
    (hp : ‖w‖+h*(∑ i, ‖v i‖)+h^2*(∑ i, ∑ j, ‖Q i j‖) ≤ P) :
    ‖w‖+h^2*((‖w‖+2*‖v 0‖+‖Q 0 0‖)+(‖w‖+2*‖v 1‖+‖Q 1 1‖)) ≤ 3*P := by
  have ha : h^2 * ‖w‖ ≤ ‖w‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hs)
  have hb (i) : h^2 * ‖v i‖ ≤ h * ‖v i‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have hd (i j) : 0 ≤ h^2*‖Q i j‖ := by positivity
  have he (i) : 0 ≤ h*‖v i‖ := by positivity
  simp only [Fin.sum_univ_two] at hp
  linarith only [hp,ha,hb 0,hb 1,hd 0 0,hd 0 1,hd 1 0,hd 1 1,he 0,he 1]

set_option maxHeartbeats 800000 in
theorem embedding : ∃ A : ℝ, 0 ≤ A ∧ scaledEmbedding 3 A := by
  obtain ⟨C,hC,⟨b⟩⟩ := bump (r:=2) (R:=3) (by norm_num) (by norm_num)
  have hc := zero_le_one.trans hC
  have ha : 0 ≤ Helmholtz.P1S4Resolvent.area 1 := by unfold Helmholtz.P1S4Resolvent.area; positivity
  refine ⟨Helmholtz.P1S4Resolvent.area 1 * C * 3,by positivity,?_⟩
  rintro h hh hs f P hf ⟨w,v,Q,hw,_,hv,hQ,hp⟩ x hx
  obtain ⟨F,hF,h₀⟩ := multiply b.test b.base w
  have rep : (⇑F) =ᵐ[volume] fun x => b.f x * f x := by
    filter_upwards [hF,hw] with y hy hz
    rw [hy]
    rcases le_total ‖y‖ 3 with hr|hr
    · rw [hz hr]
    rw [b.test.test.2 y hr,zero_mul,zero_mul]
  obtain ⟨D,G,hD,h₁⟩ := b.component hF (derivative_iff.mp (hv 0).1)
    (derivative_iff.mp (hQ 0 0).1)
  obtain ⟨E,J,hE,h₂⟩ := b.component hF (derivative_iff.mp (hv 1).1)
    (derivative_iff.mp (hQ 1 1).1)
  have he := point_eval hD hE hh (b.test.1.continuous.mul hf) rep x
  rw [Pi.mul_apply,b.flat x (by linarith),one_mul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₀ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg h))) ha).trans ?_)
  have hcost := mul_le_mul_of_nonneg_left (cost hh hs w v Q hp) (mul_nonneg ha hc)
  linarith only [hcost]

end Flat

theorem flat_estimates (hp : PoissonInteriorL2) : FlatEstimates :=
  ⟨Flat.interior hp,Flat.embedding⟩

end Helmholtz.Nontrapping.ShellGain.Arc
end

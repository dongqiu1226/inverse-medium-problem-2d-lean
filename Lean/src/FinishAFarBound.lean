import FinishAFarGreen

/-! The exterior evaluation norm is uniform even when the receiver
moves to infinity. The factor k from the commutator is exactly paid
for by the sqrt k normalizations in the point source and synthesis. -/
noncomputable section
namespace Helmholtz.Main.Far
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.Radial (Profile)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.HourD
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Paper.SmoothRows (planeWaves row_dual angular_pairing)
set_option maxHeartbeats 1400000

variable {H : Profile} {x : Plane} {k S a k₀ C : ℝ} {G : Set Medium}
  {D : Operators} {n : Medium}

theorem exterior_bound (c : ClassicalFacts H) (ht : TwoOrders H)
    (ha : 0 < a) (hS : 2 ≤ S) (he : ∀ n ∈ G, Eligible a n)
    (hp : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ C) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 < K ∧ ∀ k : ℝ, K ≤ k →
      ∀ n ∈ G, ∀ x : Plane, 2 ≤ ‖x‖ → ‖D.r n k x‖ ≤ B := by
  obtain ⟨M,K,hM,hK,h⟩ := response_bound c.relations ht
  have hC := hb.nonneg
  have hV := size_nonneg S
  have hL := zero_lt_one.trans_le hK
  let B := Real.sqrt (2*π)/(2*π)+M*size S*C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2*π*B,max K k₀,by positivity,hL.trans_le (le_max_left _ _),?_⟩
  intro k hk n hn x hx
  obtain ⟨hl,hr⟩ := max_le_iff.mp hk
  have hk₀ := hL.trans_le hl
  have hv := hb.synthesis n hn _ hr
  have h₀ := he _ hn
  have h₁ : 3/2 < S := by linarith
  obtain ⟨P,hP⟩ := WFA2.contrast_exists h₀.1.continuous h₀.2.2 (by norm_num)
  obtain ⟨W,hW⟩ := free_synthesis hk₀ S
  obtain ⟨E,hE⟩ := plane_evaluation k
  have hu (g : CircleL2) : ‖synthesisValue (D.U n k) g x‖ ≤ B*‖g‖ := by
    obtain ⟨hi,hi'⟩ := local_pair (S:=S) (response_continuous c.relations hk₀ hx)
      (mul_nonneg hM hk₀.le) (h _ hl x hx) (D.V n k g)
    rw [exterior_pair c hp hn h₀ hk₀ hS hx g hP hi,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hi'
    have hq : ‖D.V n k g‖ ≤ C/Real.sqrt k*‖g‖ :=
      ((D.V n k).le_opNorm g).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    rw [volume_evaluation c ha h₁ hp hn h₀ hk₀ hW hP,← (hE x g).1]
    unfold B
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hE x g).2 ?_)
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hk₀)
    refine hi'.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_)
    have ht' : k / Real.sqrt k = Real.sqrt k :=
      (div_eq_iff (Real.sqrt_pos.mpr hk₀).ne').mpr (Real.mul_self_sqrt hk₀.le).symm
    calc
      _ = (k / Real.sqrt k) * (M*size S*C*‖g‖) := by ring
      _ = _ := by rw [ht']
  rcases row_dual (r := D.r n k x) (M:=B)
      (fun g => by rw [← angular_pairing (hp.angular n hn k hk₀ x) g]; exact hu g) with h|h
  · exact h
  rw [h,norm_zero]
  positivity

#print axioms exterior_bound
end Helmholtz.Main.Far
end

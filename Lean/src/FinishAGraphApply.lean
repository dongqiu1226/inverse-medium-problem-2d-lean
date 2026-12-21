import FinishAGraph

/-! Turn the graph estimates into one scalar representative per
source. Local continuity removes null-set ambiguities in the choice
of the centre of the ball. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op Smoothing)
open Helmholtz.P1S4Resolvent
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

def cost (p : ℕ) (c C D : ℝ) := D*(1+C/c)^p
variable {m : Plane → ℝ} {h c C D B : ℝ} {j p r : ℕ}

theorem cost_pos (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (p : ℕ) : 0 < cost p c C D := by
  unfold cost
  positivity

theorem at_center (e : BallEstimate j p r c C B D)
    (hc : 0 < c) (hC : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    (hm : ContDiff ℝ ∞ m) (ha : ∀ x, c ≤ m x ∧ m x ≤ C)
    {x : Plane} (hx : LocalSize m h x r B) (f : State) :
    ∃ v : Plane → ℂ, ⇑((Helmholtz.P1S4Resolvent.resolvent m h ^ p) f) =ᵐ[volume] v ∧ ContDiff ℝ j v ∧
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i v x‖ ≤ cost p c C D*(h^(i+1))⁻¹*‖f‖ := by
  obtain ⟨L⟩ := exists_model h hc hC hm.continuous ha
  obtain ⟨v,hv,hs,he⟩ := e h hh hu m hm ha x hx _ (chain_graph L.graph_iff p f)
    _ (by positivity : 0 ≤ (1+C/c)^p*‖f‖) (chain_size L.norm_J p f)
  rw [first_term] at hv
  rw [L.realizes]
  refine ⟨v,hv,hs,?_⟩
  intro i hi
  exact (he _ hi).trans_eq (by unfold cost; ring)

theorem scalar_family (e : ∀ B > (0:ℝ), ∃ D > (0:ℝ), BallEstimate j p r c C B D)
    (hc : 0 < c) (hC : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    (hm : ContDiff ℝ ∞ m) (ha : ∀ x, c ≤ m x ∧ m x ≤ C) :
    Nonempty (Scalar (Helmholtz.P1S4Resolvent.resolvent m h ^ p) j) := by
  obtain ⟨B,hB,hb⟩ := local_size hm h 0 r
  obtain ⟨D,_,hD⟩ := e B hB
  choose v hv hs aux using at_center hD hc hC hh hu hm ha
    (hb 0 (mem_closedBall_self zero_le_one))
  refine ⟨⟨v,hv,hs,?_⟩⟩
  intro x
  obtain ⟨B',hB',hb'⟩ := local_size hm h x r
  obtain ⟨D',hD',hd⟩ := e B' hB'
  have ht := cost_pos hc hC hD' p
  refine ⟨1,cost p c C D'*(h^(j+1))⁻¹,zero_lt_one,by positivity,?_⟩
  intro y hy i hi f
  obtain ⟨w,hw,h₁,h₂⟩ := at_center hd hc hC hh hu hm ha (hb' _ hy) f
  have he : v f = w := Measure.eq_of_ae_eq ((hv f).symm.trans hw)
    (hs f).continuous h₁.continuous
  rw [he]
  refine (h₂ i hi).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ ht.le) (norm_nonneg _))
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_of_le_one hh.le hu (by omega))

theorem scalar_bounds (e : BallEstimate j p r c C B D)
    (hc : 0 < c) (hC : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    (hm : ContDiff ℝ ∞ m) (ha : ∀ x, c ≤ m x ∧ m x ≤ C)
    (hg : ∀ x, LocalSize m h x r B) (s : Scalar (Helmholtz.P1S4Resolvent.resolvent m h ^ p) j)
    (i : ℕ) (hi : i ≤ j) (x : Plane) (f : State) :
    ‖iteratedFDeriv ℝ i (s.value f) x‖ ≤ cost p c C D*(h^(i+1))⁻¹*‖f‖ := by
  obtain ⟨w,hw,h₁,h₂⟩ := at_center e hc hC hh hu hm ha (hg x) f
  have he : s.value f = w := Measure.eq_of_ae_eq ((s.represents f).symm.trans hw)
    (s.regular f).continuous h₁.continuous
  rw [he]
  exact h₂ i hi

#print axioms scalar_family
#print axioms scalar_bounds
end Helmholtz.Main.Evaluation
end

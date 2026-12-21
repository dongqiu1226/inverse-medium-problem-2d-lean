import Helmholtz.P1S4Dual
import Helmholtz.P1S4MeanLimit

/-! Lemma 4.2, C. Every continuous kernel of B A D† inherits
its uniform size and spatial Lipschitz constant from the two cutoff
rows and the L² norm of A. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.P1S4Rows

variable {B D A : Op} {U V L M C r : ℝ}

theorem pairing (A B D : Op) (x y : Plane) (r : ℝ) :
    pair (B ∘L A ∘L D†) x y r = inner ℂ ((B†) (test x r)) (A ((D†) (test y r))) := by
  rw [adjoint_inner_left]
  rfl

theorem envelope {v w : State} (hv : ‖v‖ ≤ U) (hw : ‖w‖ ≤ V) (hA : ‖A‖ ≤ C) :
    ‖inner ℂ v (A w)‖ ≤ U*(C*V) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul hv
    ((A.le_opNorm w).trans (mul_le_mul hA hw (norm_nonneg _) ((norm_nonneg _).trans hA)))
    (norm_nonneg _) ((norm_nonneg _).trans hv))

set_option maxHeartbeats 900000 in
theorem averaged_diff (hb : Rows B U L) (hd : Rows D V M)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hA : ‖A‖ ≤ C) (p q : Pair) (hr : 0 < r) :
    ‖pair (B ∘L A ∘L D†) p.1 p.2 r - pair (B ∘L A ∘L D†) q.1 q.2 r‖ ≤
      (L*V+U*M)*C*dist p q*(area r)^2 := by
  have hp := area_pos hr
  have hx : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hy : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h₁ := (hb.test_diff hl p.1 q.1 hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx hl) hp.le)
  have h₂ := (hd.test_diff hm p.2 q.2 hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy hm) hp.le)
  rw [pairing,pairing]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (inner ℂ ((B†) (test q.1 r)) (A ((D†) (test p.2 r)))) _).trans ?_
  rw [← inner_sub_left,← inner_sub_right,← map_sub A]
  refine (add_le_add (envelope h₁ (hd.test_bound hv p.2 hr) hA)
    (envelope (hb.test_bound hu q.1 hr) h₂ hA)).trans_eq ?_
  ring

theorem kernel {W : Pair → ℂ} (hc : Continuous W) (hW : Represents (B ∘L A ∘L D†) W)
    (hb : Rows B U L) (hd : Rows D V M)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hl : 0 ≤ L) (hm : 0 ≤ M) (hA : ‖A‖ ≤ C) :
    (∀ p, ‖W p‖ ≤ U*V*C) ∧
    ∀ p q, ‖W p-W q‖ ≤ (L*V+U*M)*C*dist p q := by
  constructor
  · intro p
    apply P1S4Mean.limit hc hW
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [pairing]
    exact (envelope (hb.test_bound hu _ ht') (hd.test_bound hv _ ht') hA).trans_eq (by ring)
  intro p q
  apply le_of_tendsto ((sample_limit hc hW p).sub (sample_limit hc hW q)).norm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact sample_diff ht (averaged_diff hb hd hu hv hl hm hA p q ht)

#print axioms pairing
#print axioms envelope
#print axioms averaged_diff
#print axioms kernel
end Helmholtz.P1S4Rows
end

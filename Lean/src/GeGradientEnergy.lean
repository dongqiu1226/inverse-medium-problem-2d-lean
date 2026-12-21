import GeMaskedEnergy

/-!
Section 5, lines 1548–1555. Classification C.
Averaging the directional stencil bounds both partial derivatives
using the same L² energy. The H² factor below is the squared Hölder
seminorm of the highest derivative.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

variable {w : Phase} {L M H r β : ℝ} {n : ℕ}

theorem deriv_along (hc : Regular w M) (x y u v : ℝ) :
    deriv (Along w x y u v) 0 = linearSignal (tangent w x y) (second w x y) u v := by
  let F := Function.uncurry w
  have hi := along_straight x y u v 0
  have h₁ : HasDerivAt (fun t ↦ (x+t*u,y+t*v)) (u,v) 0 := hi
  have h₂ : HasDerivAt (fun t : ℝ ↦ (x,t)) ((0,1):Pair) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hd := ((hc.1 (x+0*u,y+0*v)).hasFDerivAt.comp_hasDerivAt 0 h₁).deriv
  have ht : second w x y = D₁ w (x,y) (0,1) :=
    ((hc.1 (x,y)).hasFDerivAt.comp_hasDerivAt y h₂).deriv
  have he : (u,v) = u • firstAxis + v • ((0,1):Pair) := by
    ext <;> simp [firstAxis,smul_eq_mul]
  change deriv (F ∘ (fun t ↦ (x+t*u,y+t*v))) 0 = _
  rw [hd,zero_mul,zero_mul,add_zero,add_zero,he,map_add,map_smul,map_smul,
    linearSignal,tangent_eq hc,ht]
  rfl

def order (n : ℕ) (β : ℝ) := (((n+1:ℕ):ℝ)+β)

theorem linear_point (hc : Regular w M) (hw : HolderTop w (n+1) β H)
    (hH : 0 ≤ H) (hb : 0 < β) (x y u v : ℝ) (hu : u ∈ Icc 0 r)
    (hv : v ∈ Icc 0 r) :
    (linearSignal (tangent w x y) (second w x y) u v)^2 ≤
      2*(masked n w x y 1 u v)^2 +
      2*(maskCost (order n β) n * (H*r^(order n β)))^2 := by
  have hr : 0 ≤ r := hu.1.trans hu.2
  have he := mask_at_one hb (show 0 ≤ H*r^(order n β) by positivity)
    (along_smooth hw x y u v) (along_holder hw hH hb x y u v hu hv)
  rw [deriv_along hc] at he
  exact point_square he

theorem local_linear (hc : Regular w M) (hw : HolderTop w (n+1) β H)
    (hH : 0 ≤ H) (hb : 0 < β) (hr : 0 ≤ r) (x y : ℝ) :
    energy r (linearSignal (tangent w x y) (second w x y)) ≤
      2*energy r (masked n w x y 1) +
      r^2*(2*(maskCost (order n β) n * (H*r^(order n β)))^2) := by
  let C := 2*(maskCost (order n β) n * (H*r^(order n β)))^2
  let Q : Phase := fun u v ↦ 2*(masked n w x y 1 u v)^2
  have hQ : Joint Q := continuous_const.mul
    ((masked_cont (regular_first hc).1 n x y 1).pow 2)
  have h := box_mono (joint_sq (linear_cont (tangent w x y) (second w x y)))
    (sum_joint hQ (show Joint (fun _ _ ↦ C) from continuous_const))
    hr (fun u hu v hv ↦ linear_point hc hw hH hb x y u v hu hv)
  rw [box_add hQ continuous_const hr,box_const] at h
  unfold Q at h
  rw [box_scale] at h
  exact h

theorem grad_energy (hc : Regular w M) (hw : HolderTop w (n+1) β H)
    (hH : 0 ≤ H) (hb : 0 < β) (hL : 0 ≤ L) (hp : periodic2 w L)
    (hr : 0 ≤ r) (hs : 2^(n+1)*r ≤ L) (x y : ℝ) :
    r^4*((tangent w x y)^2 + (second w x y)^2) ≤
      24*sampleCost n * (twoNorm L w)^2 +
      24*(maskCost (order n β) n * H)^2 * (r*r^(order n β))^2 := by
  have h₁ := local_linear hc hw hH hb hr x y
  have h₂ := mask_energy hL (regular_first hc).1 hp hr (show (1:ℝ) ≤ 1 from le_rfl)
    (n := n) (by simpa using hs) x y
  have h₃ := linear_lower r (tangent w x y) (second w x y)
  rw [two_sq hL (regular_first hc).1]
  linarith only [h₁,h₂,h₃]

#print axioms deriv_along
#print axioms linear_point
#print axioms local_linear
#print axioms grad_energy
end Helmholtz.Simple.PhaseLift.Single
end

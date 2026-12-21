import DeliveryEndpoint

/- Appendix B, lines 2953–2989. Uniform perturbation of the *actual*
   endpoint solution, with unchanged endpoints. The constants do not
   contain a reciprocal chord length. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Metric
open scoped RealInnerProductSpace

variable {m n : Plane → ℝ} {z y : Plane} {ε : ℝ}

theorem rhs_field_change (hm : SmallField m) (hn : SmallField n)
    (hz : z ∈ K) (hy : y ∈ K) (he : 0 ≤ ε)
    (hf : ∀ x ∈ U, ‖Virial.force m x - Virial.force n x‖ ≤ ε) (w : Ball) :
    ‖rhs hm hz hy w - rhs hn hz hy w‖ ≤ 2 * ε := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let x := pos z y w t
  let v := vel z y w t
  have hv : ‖v‖ ≤ 1 := vel_le hz hy w t
  have hl := christ_change (Virial.force m x) (Virial.force n x) v v hv hv
  rw [sub_self,norm_zero,mul_zero,add_zero] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (hf x (pos_inside hz hy w t)) (by norm_num))

theorem uniform_fixed_change (hm : SmallField m) (hn : SmallField n)
    (hz : z ∈ K) (hy : y ∈ K) (he : 0 ≤ ε)
    (hf : ∀ x ∈ U, ‖Virial.force m x - Virial.force n x‖ ≤ ε)
    {a b : Ball} (ha : reset (rhs hm hz hy a) = (a : Space))
    (hb : reset (rhs hn hz hy b) = (b : Space)) :
    ‖(a : Space) - b‖ ≤ 9 * ε := by
  have hid : (a : Space) - b = reset (rhs hm hz hy a - rhs hn hz hy b) := by
    rw [← reset_sub,ha,hb]
  have hl := reset_le (rhs hm hz hy a - rhs hn hz hy b)
  rw [← hid] at hl
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (rhs hm hz hy a) (rhs hm hz hy b) (rhs hn hz hy b)
  linarith only [hl,ht,rhs_change hm hz hy a b,rhs_field_change hm hn hz hy he hf b,he]

theorem uniform_endpoint_change (hm : SmallField m) (hn : SmallField n)
    (hz : z ∈ K) (hy : y ∈ K) (he : 0 ≤ ε)
    (hf : ∀ x ∈ U, ‖Virial.force m x - Virial.force n x‖ ≤ ε)
    {a b : Ball} (ha : reset (rhs hm hz hy a) = (a : Space))
    (hb : reset (rhs hn hz hy b) = (b : Space)) (t : ℝ) (ht : t ∈ seg) :
    ‖pos z y a t - pos z y b t‖ ≤ 9 * ε ∧
    ‖vel z y a t - vel z y b t‖ ≤ 9 * ε := by
  have hl := uniform_fixed_change hm hn hz hy he hf ha hb
  constructor
  · unfold pos
    rw [add_sub_add_left_eq_sub]
    let s : J := ⟨t,insideJ ht⟩
    have hs := anti_le ((a:Space) - b) s
    have ht' : |(s:ℝ)| ≤ 1 := by
      change |t| ≤ 1
      rw [abs_of_nonneg ht.1]
      exact ht.2
    have hd : ‖integ ((a:Space)-b) s‖ ≤ 9 * ε :=
      hs.trans ((mul_le_of_le_one_right (norm_nonneg _) ht').trans hl)
    rw [map_sub,ContinuousMap.sub_apply] at hd
    exact hd
  · unfold vel
    rw [add_sub_add_left_eq_sub]
    exact (((a:Space)-b).norm_coe_le_norm (cut t)).trans hl

/- The only predicate left here is the joint differentiability of
   explicit fixed point evaluations. No geodesic or minimum in it. -/
abbrev RegularEvaluation : Prop := FixedRegularity

theorem shooting_of_regular_evaluation (hrg : RegularEvaluation) : Shooting :=
  shooting_of_regular hrg

theorem affine_of_regular_evaluation (hrg : RegularEvaluation) : AffineDisk :=
  affine_of_shooting (shooting_of_regular_evaluation hrg)

end Helmholtz.Concentration.BTwo.Ge.BVP
end

noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Helmholtz.P1S5Flow
open Helmholtz.Simple (PaperConcentration)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Concentration.BTwo.Ge.BVP

theorem concentration_of_regular_evaluation (hrg : RegularEvaluation) {B e β : ℝ} {l : ℕ}
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < e) :
    PaperConcentration (boundaryMeasure B) (smallClass l β e) twoSize
      (arcDistance B) ((l:ℝ)+β) :=
  lemma_5_9_affine (affine_of_regular_evaluation hrg) hb hm hβ hv he

end Helmholtz.Concentration.P1S5Geometry
end

import CnRoughCenter

/-!
Lemma 2.1. Remove the contraction point on a compact target. It may lie outside the target, so include it before taking extrema. The surrounding circle is chosen strictly outside the closed target.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Evolution

variable {m w : Fn} {C B ρ A : ℝ}

theorem filled (hT : SurfaceTheorem) (hD : SignedCollar)
    (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hf : flatOutside m 1)
    (hl : leaves m ρ) (hB : 0 < B) (hBρ : B < ρ) (hρ : 1+1/2 ≤ ρ)
    (hw : Bump w) (hA : 0 < A)
    (ha : ∀ r : ℝ, 1 ≤ r → Mollified m A r (smooth w (logWeight m) (step r))) :
    ∃ (f : Fn) (d : ℝ), 0 < d ∧
      ∀ x ∈ Metric.closedBall (0:Plane) B, Positive m f d x := by
  obtain ⟨p,q,hp,hq,hmin,hlay⟩ := Moser.punctured hT hD hm hd hf hl (hB.trans hBρ)
    hρ hw hA ha
  let S := Metric.closedBall (0:Plane) B
  have hs : IsCompact S := isCompact_closedBall _ _
  have hi : S ⊆ interior (Metric.closedBall (0:Plane) ρ) := by
    intro x hx
    have h₁ : x ∈ Metric.ball (0:Plane) ρ :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hBρ)
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball h₁
  have hi' := insert_subset hp hi
  obtain ⟨x,hx,y,hy,hxy⟩ := disk_nontrivial hB
  have hn : ∃ z ∈ insert p S, z ≠ p := by
    by_cases hx' : x = p
    · exact ⟨y,mem_insert_of_mem _ hy,fun he ↦ hxy (hx'.trans he.symm)⟩
    exact ⟨x,mem_insert_of_mem _ hx,hx'⟩
  obtain ⟨f,d,_,_,_,hd',_,_,he,_⟩ := rough_fill hm (hs.insert p)
    (mem_insert _ _) hn hq (fun z hz ↦ hmin z (hi' hz)) (fun z hz ↦ hlay z (hi' hz))
  exact ⟨f,d,hd',fun x hx ↦ he _ (mem_insert_of_mem _ hx)⟩

#print axioms filled

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

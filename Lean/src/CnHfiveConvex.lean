import CnRadialWeight

/-!
Lemma 2.1, lines 395–400. The Sobolev branch uses a larger disk for the moving circle and an intermediate disk for the final convolution. The resulting smooth potential and the constants precede the C¹ neighbor.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Evolution

variable {m : Fn} {C R M : ℝ}

theorem convex_Hfive (hT : SurfaceTheorem) (hD : SignedCollar)
    (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hD' : SmoothDerivative)
    (hE : Embedding) (hC : Composition) (hm : Bounds m C) (hcm : Continuous m)
    (hf : flatOutside m 1) (h₅ : Hfive (contrast m) M)
    (hR : 1 < R) (hl : leaves m (R+2)) :
    ∃ (g : Fn) (ε c : ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ 0 < ε ∧ 0 < c ∧
      ∀ n : Fn, NearBall m n R ε → ConvexBall n g R c := by
  obtain ⟨w,hw⟩ := radial_weight
  obtain ⟨hcm',A,hA,hμ⟩ := by_mollifying hi hP hS hd hc hD' hE hC hw hcm hm.pos hf h₅
  have hb : 0 < R+1 := by linarith
  obtain ⟨f,d,hd',hh⟩ := filled hT hD hm hcm' hf hl hb (by linarith) (by linarith) hw hA hμ
  have hr := zero_le_one.trans hR.le
  obtain ⟨g,δ,hg,hg',hδ,hg₀⟩ := smooth_target hm hcm' hr (by linarith : R < R+1) hd' hh
  obtain ⟨ε,c,hε,hc',he⟩ := robust_ball hm hr hδ hg₀
  exact ⟨g,ε,c,hg,hg',hε,hc',fun n hn ↦ (he n hn).2⟩

#print axioms convex_Hfive

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end

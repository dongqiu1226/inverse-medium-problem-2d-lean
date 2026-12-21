import CnStripTrace

/-!
Appendix A, lines 2747–2755. Identify the intrinsic ambient curvature in the evolution chart with the planar Laplacian of the same mollified log density used to estimate the Hamilton force.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


def inAxes (f : Fn) : Scalar := fun x y ↦ f (pair x y)

variable {m f : Fn} {C D : ℝ}

theorem axes_T (hf : test f) : T (inAxes f) = inAxes (route (basis 0) f) := by
  funext x y
  have hx : HasDerivAt (fun a ↦ pair a y) (basis 0) x := by
    simpa only [pair,one_smul] using
      ((hasDerivAt_id' x).smul_const (basis 0)).add_const (y • basis 1)
  exact (((hf.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x hx).deriv

theorem axes_U (hf : test f) : U (inAxes f) = inAxes (route (basis 1) f) := by
  funext x y
  have hy : HasDerivAt (fun b ↦ pair x b) (basis 1) y := by
    simpa only [pair,one_smul] using
      ((hasDerivAt_id' y).smul_const (basis 1)).const_add (x • basis 0)
  exact (((hf.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt y hy).deriv

theorem ambient_eq (hf : test f) (hlog : logWeight m = f)
    (hc : Coefficient m D) (Y : Family) (t u : ℝ) :
    ambient m Y t u = -lap f (Y t u)/m (Y t u) := by
  have h₀ : logFactor m = inAxes f := by rw [← hlog]; rfl
  simp only [ambient,h₀,axes_T hf,axes_U hf,axes_T (test_route hf (basis 0)),
    axes_U (test_route hf (basis 1)),conformal_sq hc]
  simp only [inAxes,pair_coordinates,lap]

theorem ambient_le (hf : test f) (hlog : logWeight m = f)
    (hc : Coefficient m D) (hm : Bounds m C) (Y : Family) (t u : ℝ) :
    |ambient m Y t u| ≤ C*size f (Y t u) := by
  rw [ambient_eq hf hlog hc,abs_div,abs_neg,abs_of_pos (hm.pos _)]
  have hh := mul_le_mul (hm.inv (Y t u)) (lap_bound f (Y t u))
    (abs_nonneg _) hm.cp.le
  exact (show |lap f (Y t u)| / m (Y t u) = 1 / m (Y t u) * |lap f (Y t u)| by
    ring).trans_le hh

theorem trace_gaussian {n : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ}
    {ρ t r A : ℝ} {N : ℕ} (hμ : Mollified n A (r^3) f) (hlog : logWeight m = f)
    (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D) (hm : Bounds m C)
    (hf : flatOutside m ρ) (hρ : 0 < ρ) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : 0 ≤ t) (hi : Icc 0 t ⊆ I)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ) (hp : P t ≤ π*ρ)
    (hk : ∀ u, 0 < curvature m P Y t u) (hN : variationCap C ρ ≤ 2^N/2) :
    mass (width P t) (ambient m Y t) ≤ (2^N*(2*C^3)*A)*r^6 := by
  have ha : Continuous (ambient m Y t) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (ambient_at hs hc h (hi ⟨ht,le_rfl⟩) u).comp
      (continuousAt_const.prodMk continuousAt_id)
  exact (slice_square hμ.graph hs hc hm hf hρ h g ht hi hY hP hp hk ha
    (ambient_le hμ.regular hlog hc hm Y t) hN).trans_eq (by ring)

#print axioms axes_T
#print axioms axes_U
#print axioms ambient_eq
#print axioms ambient_le
#print axioms trace_gaussian

end Helmholtz.Concentration.Shortening.Rounding.Moser
end

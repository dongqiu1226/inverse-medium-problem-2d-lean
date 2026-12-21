import GePhaseAxes

/-!
Appendix B.2, lines 2955–2987. Classification A/C.
The ordering in the differentiated eikonal equation is spatial index
first, differentiated column second. The time derivative contracts
the opposite ordering. Both swaps below require two finite derivatives.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {J i : ℕ} {Φ : PhaseJet} {x : Plane} {θ : ℝ}

theorem hess_axis (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l k : Fin 2) :
    hes Φ l k i x θ = axis (axis (phaseFn Φ i) (spatialVec k)) (spatialVec l) (x,θ) :=
  (axis_z ((first_smooth hf k).diff (by omega)) l).trans
    (axis_congr (first_near hf k) (spatialVec l))

theorem hess_symm (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l k : Fin 2) :
    hes Φ l k i x θ = hes Φ k l i x θ := by
  rw [hess_axis hf,hess_axis hf]
  exact hf.interchange (by omega) _ _

theorem turn_symm (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l : Fin 2) :
    fderiv ℝ (fun y => deriv (Φ i y) θ) x (basisVec l) = turn Φ l i x θ := by
  calc
    _ = axis (angleFn Φ i) (spatialVec l) (x,θ) :=
      axis_z ((angle_smooth hf).diff (by omega)) l
    _ = axis (axis (phaseFn Φ i) angularVec) (spatialVec l) (x,θ) :=
      axis_congr (angle_near hf) _
    _ = axis (axis (phaseFn Φ i) (spatialVec l)) angularVec (x,θ) :=
      hf.interchange (by omega) _ _
    _ = axis (firstFn Φ i l) angularVec (x,θ) :=
      (axis_congr (first_near hf l) _).symm
    _ = _ := (axis_a ((first_smooth hf l).diff (by omega))).symm

theorem chain_two {f : Plane → ℂ} {c : ℝ → Plane} {p : Plane} {a t : ℝ}
    {D : Fin 2 → ℂ} (hc : HasDerivAt c (a • p) t)
    (hf : DifferentiableAt ℝ f (c t))
    (hd : ∀ l, fderiv ℝ f (c t) (basisVec l) = D l) :
    HasDerivAt (fun s => f (c s))
      ((a:ℂ) * ((p 0:ℂ) * D 0 + (p 1:ℂ) * D 1)) t := by
  have h := hf.hasFDerivAt.comp_hasDerivAt t hc
  rw [map_smul,eval_two (fderiv ℝ f (c t)) p,hd,hd,Complex.real_smul] at h
  exact h

theorem phase_chain {c : ℝ → Plane} {p : Plane} {a t : ℝ}
    (hc : HasDerivAt c (a • p) t) (hf : NearC (J+3) (phaseFn Φ i) (c t,θ)) :
    HasDerivAt (fun s => Φ i (c s) θ)
      ((a:ℂ) * ((p 0:ℂ) * dx Φ 0 i (c t) θ + (p 1:ℂ) * dx Φ 1 i (c t) θ)) t :=
  chain_two (f := fun y => Φ i y θ) (D := fun l => dx Φ l i (c t) θ)
    hc (hf.space_slice.diff (by omega)) (fun _ => rfl)

theorem angle_chain {c : ℝ → Plane} {p : Plane} {a t : ℝ}
    (hc : HasDerivAt c (a • p) t) (hf : NearC (J+3) (phaseFn Φ i) (c t,θ)) :
    HasDerivAt (fun s => deriv (Φ i (c s)) θ)
      ((a:ℂ) * ((p 0:ℂ) * turn Φ 0 i (c t) θ + (p 1:ℂ) * turn Φ 1 i (c t) θ)) t :=
  chain_two (f := fun y => deriv (Φ i y) θ) (D := fun l => turn Φ l i (c t) θ)
    hc ((angle_smooth hf).space_slice.diff (by omega)) (turn_symm hf)

theorem gradient_chain {c : ℝ → Plane} {p : Plane} {a t : ℝ}
    (hc : HasDerivAt c (a • p) t) (hf : NearC (J+3) (phaseFn Φ i) (c t,θ))
    (l : Fin 2) :
    HasDerivAt (fun s => dx Φ l i (c s) θ)
      ((a:ℂ) * ((p 0:ℂ) * hes Φ l 0 i (c t) θ + (p 1:ℂ) * hes Φ l 1 i (c t) θ)) t :=
  chain_two (f := fun y => dx Φ l i y θ) (D := fun k => hes Φ l k i (c t) θ)
    hc ((first_smooth hf l).space_slice.diff (by omega)) (fun k => hess_symm hf k l)

#print axioms hess_axis
#print axioms hess_symm
#print axioms turn_symm
#print axioms chain_two
#print axioms phase_chain
#print axioms angle_chain
#print axioms gradient_chain
end Helmholtz.Concentration.BTwo.Ge
end

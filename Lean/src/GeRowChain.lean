import GeScaledRows

/-!
Appendix B.2, lines 2993–2997. Classification C.
The parameter chain rule propagates the order of the mixed row and
adds exactly one scaled spatial variation. Iteration below uses
ordinary real one-variable derivatives.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def shift (y : ℝ → Plane) (h : ℝ) (l : Fin 2) (s : ℝ) :=
  deriv (fun u ↦ y u l) s / h

def rowRate (M : MetricFamily) (h : ℝ) (y : ℝ → Plane) (i : ℕ) (w : Indices)
    (s : ℝ) :=
  clocked M h y (i+1) w s +
  clocked M h y i (0::w) s * shift y h 0 s +
  clocked M h y i (1::w) s * shift y h 1 s

theorem point_vector (v : Plane) :
    (v,(1:ℝ)) = angularVec + v 0 • spatialVec 0 + v 1 • spatialVec 1 := by
  ext i
  · simpa [angularVec,spatialVec] using
      (congrArg (fun z : Plane ↦ z i) (basis_expand v)).symm
  · simp [angularVec,spatialVec]

theorem scalar_component {y : ℝ → Plane} {v : Plane} {s : ℝ}
    (hy : HasDerivAt y v s) (l : Fin 2) :
    HasDerivAt (fun u ↦ y u l) (v l) s := by
  have h := (innerSL ℝ (basisVec l)).hasFDerivAt.comp_hasDerivAt s hy
  have he (w : Plane) : (innerSL ℝ (basisVec l)) w = w l := by
    change inner ℝ (basisVec l) w = _
    rw [real_inner_comm,inner_basis]
  simpa only [Function.comp_def,he] using h

variable {N i : ℕ} {w : Indices} {y : ℝ → Plane} {s h : ℝ} {M : MetricFamily}

theorem unscaled_rate (hc : NearC N (defect M) (y s,s))
    (hn : i+w.length+1 ≤ N) (hy : DifferentiableAt ℝ y s) :
    let D := fun k l ↦ slot (defect M) k l (y s,s)
    HasDerivAt (fun u ↦ slot (defect M) i w (y u,u))
      (D (i+1) w + D i (0::w) * deriv y s 0 + D i (1::w) * deriv y s 1) s := by
  have h₁ : NearC 1 (slot (defect M) i w) (y s,s) := hc.slot_at (by omega)
  have h₂ := (h₁.diff le_rfl).hasFDerivAt.comp_hasDerivAt (f := fun u => (y u,u)) s
    (hy.hasDerivAt.prodMk (hasDerivAt_id' s))
  dsimp only
  rw [point_vector, map_add, map_add, map_smul, map_smul] at h₂
  have ha := slot_time hc hn
  unfold axis at ha
  rw [ha,smul_eq_mul,smul_eq_mul,mul_comm (deriv y s 0),mul_comm (deriv y s 1)] at h₂
  exact h₂

theorem scale_cons (hh : 0 < h) (w : Indices) (l : Fin 2) :
    scale h (l::w)/h = scale h w := by
  simp only [scale,List.length_cons,pow_succ]
  field_simp

theorem row_rate (hc : NearC N (defect M) (y s,s)) (hn : i+w.length+1 ≤ N)
    (hy : DifferentiableAt ℝ y s) (hh : 0 < h) :
    HasDerivAt (clocked M h y i w) (rowRate M h y i w s) s := by
  have h₁ := (unscaled_rate hc hn hy).const_mul (scale h w)
  change HasDerivAt (fun u ↦ scale h w * slot (defect M) i w (y u,u)) _ s
  convert! h₁ using 1
  have he (l : Fin 2) : scale h (l::w) = h * scale h w := by
    simpa only [mul_comm] using (div_eq_iff hh.ne').mp (scale_cons hh w l)
  unfold rowRate clocked normalized shift
  rw [(scalar_component hy.hasDerivAt 0).deriv,(scalar_component hy.hasDerivAt 1).deriv,
    he,he]
  field_simp

theorem row_smooth {k : ℕ} (hc : NearC N (defect M) (y s,s))
    (hn : k+i+w.length ≤ N) (hy : NearC k y s) (h : ℝ) :
    NearC k (clocked M h y i w) s := by
  have h₁ : NearC k (fun u : ℝ ↦ (y u,u)) s :=
    hy.pair (NearC.of_contDiff contDiff_id s)
  filter_upwards [(hc.slot_at hn).comp (f := fun u => (y u,u)) h₁] with u hu
  exact contDiffAt_const.mul hu

#print axioms point_vector
#print axioms scalar_component
#print axioms unscaled_rate
#print axioms scale_cons
#print axioms row_rate
#print axioms row_smooth
end Helmholtz.Concentration.BTwo.Ge
end

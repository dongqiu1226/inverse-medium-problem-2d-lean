import GeCoordinates

/-!
Appendix B.2, lines 2952–2957. Classification A/C.
Partial derivatives of a plane-angle phase are fixed directional
derivatives on the product. A second angular derivative is not
postulated when only the first one is used.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Point := Plane × ℝ

def spatialVec (l : Fin 2) : Point := (basisVec l,0)
def angularVec : Point := (0,1)

def phaseFn (Φ : PhaseJet) (i : ℕ) : Point → ℂ := Function.uncurry (Φ i)
def firstFn (Φ : PhaseJet) (i : ℕ) (l : Fin 2) : Point → ℂ := Function.uncurry (dx Φ l i)
def angleFn (Φ : PhaseJet) (i : ℕ) (q : Point) := deriv (Φ i q.1) q.2
def hessFn (Φ : PhaseJet) (i : ℕ) (l k : Fin 2) : Point → ℂ := Function.uncurry (hes Φ l k i)
def turnFn (Φ : PhaseJet) (i : ℕ) (l : Fin 2) : Point → ℂ := Function.uncurry (turn Φ l i)

def PhaseSmooth (J : ℕ) (Φ : PhaseJet) :=
  ∀ i ≤ J, ContDiffOn ℝ (J+3 : ℕ) (phaseFn Φ i) (U ×ˢ univ)

def MetricSmooth (J : ℕ) (μ : MetricJet) :=
  ∀ i ≤ J, ContDiffOn ℝ (J+3 : ℕ) (μ i) U

variable {J i : ℕ} {Φ : PhaseJet} {μ : MetricJet} {x : Plane} {θ : ℝ}
  {f : Point → ℂ}

theorem PhaseSmooth.local_at (h : PhaseSmooth J Φ) (hi : i ≤ J)
    (hx : x ∈ U) (θ : ℝ) : NearC (J+3) (phaseFn Φ i) (x,θ) :=
  NearC.from_open (h i hi) (isOpen_ball.prod isOpen_univ) ⟨hx,mem_univ _⟩

theorem MetricSmooth.local_at (h : MetricSmooth J μ) (hi : i ≤ J)
    (hx : x ∈ U) : NearC (J+3) (μ i) x :=
  NearC.from_open (h i hi) isOpen_ball hx

theorem NearC.space_slice (h : NearC J f (x,θ)) :
    NearC J (fun y => f (y,θ)) x := by
  have hi : ContDiff ℝ J (fun y : Plane => (y,θ)) := contDiff_id.prodMk contDiff_const
  exact h.comp (f := fun y => (y,θ)) (NearC.of_contDiff hi x)

theorem NearC.angle_slice (h : NearC J f (x,θ)) :
    NearC J (fun a => f (x,a)) θ := by
  have hi : ContDiff ℝ J (fun a : ℝ => (x,a)) := contDiff_const.prodMk contDiff_id
  exact h.comp (NearC.of_contDiff hi θ)

theorem axis_z (hf : DifferentiableAt ℝ f (x,θ)) (l : Fin 2) :
    fderiv ℝ (fun y => f (y,θ)) x (basisVec l) = axis f (spatialVec l) (x,θ) := by
  have hc : HasFDerivAt (fun _ : Plane => θ) (0 : Plane →L[ℝ] ℝ) x := hasFDerivAt_const _ _
  have hi : HasFDerivAt (fun y : Plane => y) (ContinuousLinearMap.id ℝ Plane) x :=
    (ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  have hd := hf.hasFDerivAt.comp x (hi.prodMk hc)
  change fderiv ℝ (f ∘ fun y => (y,θ)) x (basisVec l) = _
  rw [hd.fderiv]
  simp [axis,spatialVec]

theorem axis_a (hf : DifferentiableAt ℝ f (x,θ)) :
    deriv (fun α => f (x,α)) θ = axis f angularVec (x,θ) := by
  have h : Straight (fun u : ℝ => (x,u)) angularVec :=
    fun t => (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
  exact (line_derivative h hf).deriv

theorem first_near (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l : Fin 2) :
    firstFn Φ i l =ᶠ[𝓝 (x,θ)] axis (phaseFn Φ i) (spatialVec l) := by
  filter_upwards [hf.around] with y hy
  exact axis_z (x := y.1) (θ := y.2) (hy.diff (by omega)) l

theorem angle_near (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) :
    angleFn Φ i =ᶠ[𝓝 (x,θ)] axis (phaseFn Φ i) angularVec := by
  filter_upwards [hf.around] with y hy
  exact axis_a (x := y.1) (θ := y.2) (hy.diff (by omega))

theorem first_smooth (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l : Fin 2) :
    NearC (J+2) (firstFn Φ i l) (x,θ) :=
  (hf.axis_at (spatialVec l) le_rfl).congr (first_near hf l)

theorem angle_smooth (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) :
    NearC (J+2) (angleFn Φ i) (x,θ) :=
  (hf.axis_at angularVec le_rfl).congr (angle_near hf)

theorem hessian_smooth (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l k : Fin 2) :
    NearC (J+1) (hessFn Φ i l k) (x,θ) := by
  have h := first_smooth hf k
  apply (h.axis_at (spatialVec l) le_rfl).congr
  filter_upwards [h.around] with y hy
  exact axis_z (x := y.1) (θ := y.2) (hy.diff (by omega)) l

theorem turn_smooth (hf : NearC (J+3) (phaseFn Φ i) (x,θ)) (l : Fin 2) :
    NearC (J+1) (turnFn Φ i l) (x,θ) := by
  have h := first_smooth hf l
  apply (h.axis_at angularVec le_rfl).congr
  filter_upwards [h.around] with y hy
  exact axis_a (x := y.1) (θ := y.2) (hy.diff (by omega))

theorem differential_data (hm : MetricSmooth J μ) (hp : PhaseSmooth J Φ) :
    DifferentialData J μ Φ := by
  intro i hi x hx
  refine ⟨(hm.local_at hi hx).diff (by omega),?_⟩
  intro θ l
  have h := first_smooth (hp.local_at hi hx θ) l
  exact ⟨h.space_slice.diff (by omega),h.angle_slice.diff (by omega)⟩

theorem phase_input (hp : PhaseSmooth J Φ) (hx : x ∈ U) (θ : ℝ) :
    ∀ i ≤ J, SmoothAt (J+1) (Φ i x) θ := by
  intro i hi
  exact ((hp.local_at hi hx θ).angle_slice.mono (show J+1 ≤ J+3 by omega)).smooth_line

#print axioms PhaseSmooth.local_at
#print axioms MetricSmooth.local_at
#print axioms NearC.space_slice
#print axioms NearC.angle_slice
#print axioms axis_z
#print axioms axis_a
#print axioms first_near
#print axioms angle_near
#print axioms first_smooth
#print axioms angle_smooth
#print axioms hessian_smooth
#print axioms turn_smooth
#print axioms differential_data
#print axioms phase_input
end Helmholtz.Concentration.BTwo.Ge
end

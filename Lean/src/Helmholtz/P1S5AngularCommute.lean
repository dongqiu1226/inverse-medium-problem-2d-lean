import Helmholtz.P1S5AngularGraph
import Helmholtz.P1S5AngularDerivative

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
The two required commutations, in the circle norm for the spatial
parameter and in the graph of the periodic derivative for the angle.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real Metric Filter Asymptotics
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1200000

theorem Graph.real_eq {f g : Wave} (hf : Graph f g) (σ : Bool) :
    asReal (project σ f) = angular (asReal f) σ := by
  funext x
  rw [asReal,project,proj_eval (hf.sum σ)]
  have he : coeff (asReal f) = fourierCoeff f := unroll f
  unfold angular term
  simp_rw [he]

theorem Graph.angle {f g k : Wave} (hf : Graph f g) (hg : Graph g k) (σ : Bool) :
    Graph (project σ f) (project σ g) := by
  intro x
  rw [hf.real_eq,hg.real_eq]
  exact angular_deriv (asReal_period f) (asReal_period g) hf hg (asReal_continuous k) σ x

theorem spatial {f g : ℝ → Wave} {u v : Wave} {x : ℝ}
    (hf : ∀ z, Graph (f z) (g z)) (hu : Graph u v)
    (h₁ : HasDerivAt f u x) (h₂ : HasDerivAt g v x) (σ : Bool) :
    HasDerivAt (fun z => project σ (f z)) (project σ u) x := by
  apply HasDerivAt.of_isLittleO
  apply IsLittleO.of_bound
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [h₁.isLittleO.bound hp,h₂.isLittleO.bound hp] with z hz hz'
  have h := ((hf z).sub (hf x)).sub (hu.smul (z-x))
  have hh := h.bound σ zero_lt_one hz (by rw [one_mul];exact hz')
  rw [((hf z).sub (hf x)).project_sub (hu.smul (z-x)),(hf z).project_sub (hf x),
    hu.project_smul,sqrt_one,div_one] at hh
  exact hh.trans_eq (by ring)

#print axioms Graph.real_eq
#print axioms Graph.angle
#print axioms spatial
end Helmholtz.P1S5Angular
end

import CoOutgoingGap

/-! Paper 929–936. Classical B input is just the one-dimensional smooth
Hankel profile at reciprocal infinity. It has no propagation or source
estimate. Its amplitude is evaluated only at positive distances. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate ContDiff
namespace Helmholtz.Paper.Window
open Helmholtz.Concentration Helmholtz.Paper.WKB
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {R r B a b σ : ℝ}

/-- H is H₀¹ for σ = 1 and H₀² for σ = -1. Only the profile on [0,∞)
is relevant. The extension on the negative half line may be arbitrary. -/
def HankelProfile (σ : ℝ) (H F : ℝ → ℂ) :=
  ContDiff ℝ ∞ F ∧ ∀ t : ℝ, 0 < t →
    H t = Complex.exp (Complex.I * (σ:ℂ) * (t:ℂ)) * F t⁻¹ / (Real.sqrt t:ℂ)

def packet (F : ℝ → ℂ) (u : Plane × Plane → ℂ) (p : RayParam) (y : Plane) :=
  F (height p / radialDistance p y) / (Real.sqrt (radialDistance p y):ℂ) *
    u (y,momentum p)

variable {H F : ℝ → ℂ} {u : Plane × Plane → ℂ}

theorem packet_smooth (hs : R < r) (ha : 0 < a)
    (hf : HankelProfile σ H F) (hu : coneSymbol r B σ u) :
    smoothOnGraph (rayGraph R r B a b σ) (packet F u) := by
  rintro ⟨p,y⟩ h
  have hd := viewer_smooth hs ha h
  have hx := distance_pos hs ha h
  have hh : ContDiffAt ℝ ∞ (fun z : RayParam × Plane ↦ height z.1) (p,y) :=
    contDiffAt_fst.fst
  have h₁ := hf.1.contDiffAt.comp (p,y) (hh.div hd hx.ne')
  have h₂ := Complex.ofRealCLM.contDiff.contDiffAt.comp (p,y) (hd.sqrt hx.ne')
  have h₃ : ContDiffAt ℝ ∞
      (fun z : RayParam × Plane ↦ u (z.2,momentum z.1)) (p,y) :=
    hu.1.contDiffAt.comp (p,y) (by unfold momentum; fun_prop)
  have hi := (h₁.mul (h₂.inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'))).mul h₃
  simpa only [Function.uncurry,packet,radialDistance,div_eq_mul_inv,Function.comp_def,
    Pi.mul_apply,Pi.inv_apply,Complex.ofRealCLM_apply] using! hi

theorem packet_support (F : ℝ → ℂ) (hu : coneSymbol r B σ u) (p : RayParam) :
    tsupport (packet F u p) ⊆ sourceCone r B σ (momentum p) := by
  have h : tsupport (packet F u p) ⊆
      (fun y ↦ (y,momentum p)) ⁻¹' tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport u).preimage
      (continuous_id.prodMk continuous_const))
    intro y hy
    apply subset_closure
    intro hz
    exact hy (by simp [packet,show u (y,momentum p) = 0 from hz])
  exact fun y hy ↦ (hu.2 _ (h hy)).2

theorem packet_oscillation (hd : DivergenceRule)
    (hσ : |σ| = 1) (hs : R < r) (ha : 0 < a)
    (hf : HankelProfile σ H F) (hu : coneSymbol r B σ u)
    (b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ rayParams R B a b, 0 < height p →
      ‖phaseIntegral (sourceCone r B σ (momentum p)) (1/height p)
        (radialPhase σ p) (packet F u p)‖ ≤ C*(height p)^n := by
  obtain ⟨C,hc,h⟩ := graph_oscillation hd (graph_compact R r B a b σ)
    (ray_smooth hs ha) (packet_smooth hs ha hf hu) (ray_nonzero hσ hs ha) n
  exact ⟨C,hc,fun p hp hh ↦ h p _ (cone_open _ _ _ _)
    (fun _ hy ↦ cone_graph hp hy) (packet_support F hu p) _ hh⟩

#print axioms packet_smooth
#print axioms packet_support
#print axioms packet_oscillation
end Helmholtz.Paper.Window
end

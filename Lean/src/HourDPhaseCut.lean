import HourDExterior
import Helmholtz.P1S4RuleClosure

/-! Outgoing cutoff common to the physical propagator and the packet
estimate. Its support is strictly separated from the boundary of
the outgoing region, even for an empty endpoint set. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (coneSymbol)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure fixedOp)
open Helmholtz.P1S4Quantize (Quantized)

def outgoingSet (r R : ℝ) : Set (Plane × Plane) :=
  {z | r < ‖z.1‖ ∧ ‖z.1‖ < R ∧ 0 < inner ℝ z.1 z.2 ∧ ‖z.2‖ < R}

theorem phase_cut {K : Set (Plane × Plane)} {r R : ℝ}
    (hk : IsCompact K) (hs : K ⊆ outgoingSet r R) :
    ∃ ψ : Symbol, Pure ψ ∧ coneSymbol r R 1 (coneLift ψ) ∧
      ∀ z ∈ K, ∀ᶠ q in 𝓝 z, ψ q.1 q.2 = 1 := by
  have hx : Continuous (fun z : Plane × Plane => ‖z.1‖) := continuous_fst.norm
  have hy : Continuous (fun z : Plane × Plane => ‖z.2‖) := continuous_snd.norm
  have hi : Continuous (fun z : Plane × Plane => inner ℝ z.1 z.2) := continuous_fst.inner continuous_snd
  have ho : IsOpen (outgoingSet r R) :=
    (isOpen_lt (continuous_const (y := r)) hx).inter
      ((isOpen_lt hx (continuous_const (y := R))).inter
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) hi).inter
          (isOpen_lt hy (continuous_const (y := R)))))
  obtain ⟨θ,ht,hθ,h1⟩ := Helmholtz.P1S4Exterior.plateau hk ho hs
  have hc : HasCompactSupport θ := by
    refine ((isCompact_closedBall (0:Plane) R).prod
      (isCompact_closedBall (0:Plane) R)).of_isClosed_subset (isClosed_tsupport θ) ?_
    intro z hz
    exact ⟨mem_closedBall_zero_iff.mpr (hθ hz).2.1.le,
      mem_closedBall_zero_iff.mpr (hθ hz).2.2.2.le⟩
  refine ⟨Function.curry θ,⟨ht,hc⟩,⟨Complex.ofRealCLM.contDiff.comp ht,?_⟩,h1⟩
  intro z hz
  have hz' : z ∈ tsupport θ := by
    refine closure_mono (s := Function.support (coneLift (Function.curry θ)))
      (t := Function.support θ) ?_ hz
    intro y hy
    exact fun he => hy (show (θ y:ℂ) = 0 by rw [he,Complex.ofReal_zero])
  obtain ⟨ha,hb,hc',hd⟩ := hθ hz'
  exact ⟨hd.le,ha,hb,by simpa using hc'⟩

theorem fixed_quantized {ψ : Symbol} {h : ℝ} (hp : Pure ψ) (hh : 0 < h) :
    Quantized ψ h (fun _ => 1) (fixedOp ψ h) := by
  intro f
  refine ⟨f,Eventually.of_forall fun _ => (one_mul _).symm,?_⟩
  filter_upwards [(hp.realizes hh).acts f] with x hx
  exact hx.trans (hp.pairs hh x f)

theorem decay_operator :
    ∃ W : Op, ‖W‖ ≤ 1 ∧ spatial (decayWeight 1) W := by
  apply spatial_map _ zero_le_one
  · intro y
    rw [decayWeight,Real.rpow_neg_one,abs_of_nonneg (by have := bracket_one y; positivity)]
    exact inv_le_one_of_one_le₀ (bracket_one y)
  · unfold decayWeight spatialBracket
    simp only [Real.rpow_neg_one]
    fun_prop

#print axioms phase_cut
#print axioms fixed_quantized
#print axioms decay_operator
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

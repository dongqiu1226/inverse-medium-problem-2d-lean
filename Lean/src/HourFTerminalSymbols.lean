import HourDTerminal
import Helmholtz.P1S4RuleClosure
import Helmholtz.P1S4StaticUse

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


variable {R h S : ℝ} {ψ : Symbol} {f : Signal}

theorem input_identity (hs : 0 < S)
    (hf : ∀ᵐ y : Plane, y ∉ ball S → f y = 0) : adjoint (truncate 0 S) f = f := by
  have he : truncate 0 S f = f := by
    apply Lp.ext
    filter_upwards [cutoff_mult hs 0 f,hf] with y hy hz
    by_cases h : y ∈ ball S
    · have h₁ : dist y 0 ≤ S := by simpa using (mem_ball.mp h).le
      simp [hy,cutoff_one hs h₁]
    simp [hy,hz h]
  apply ext_inner_right ℂ
  intro u
  rw [adjoint_inner_left,← spatial_symmetric (show spatial (cutoff 0 S) (truncate 0 S)
    from cutoff_mult hs 0),he]

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end

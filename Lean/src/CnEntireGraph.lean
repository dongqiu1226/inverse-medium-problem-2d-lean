import CnJetEntire

/-!
Lemma 3.1, closing step. Obtain one H² estimate for all media in A.
No analyticity is required of the choices of weak or continuous
representatives. The graph map constructed above is linear on its domain.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


theorem graph_lift {A : Set Medium} {B D T : ℝ} (hP : PoissonInteriorL2)
    (hd : DistributionUnique) (hex : DiskExtension) (hpl : L1Plancherel)
    (hi : PlaneInversion) (hB : 0 ≤ B) (hb : ∀ n ∈ A, ∀ x, |n x| ≤ B)
    (hA : ∀ n ∈ A, OriginalMedium n) (hD : 0 < D) (hT : 0 < T)
    (hl : ∀ n ∈ A, ∀ H : Field, MemLp H 2 (volume.restrict (ball 7)) →
      LocalEquation 7 1 0 H → ∃ U : ℂ → Space, L2Lift n H D T U) :
    ∃ C : ℝ, 0 < C ∧ SolvesEntire A C T ∧ FullLift A C T := by
  obtain ⟨C,hC,J,L,hg⟩ := graph_operators hP hd
    (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) < 7)
  have hf : FullLift A (ellipticCost B C D) T := by
    intro n hn H hm he
    obtain ⟨U,hu⟩ := hl n hn H hm he
    exact lift_curve hex hpl hi hg hC (hA _ hn).1.continuous (hb _ hn) hu
  exact ⟨ellipticCost B C D,ellipticCost_pos hB hC hD,hf.forget,hf⟩

#print axioms graph_lift

end Helmholtz.Direct.Comparison
end

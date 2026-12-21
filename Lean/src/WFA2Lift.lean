import WFA2Period
import WFA2Inversion
import CnUniformCore
import WaGraphData
import CnEntireGraph

/-!
Lemma 3.1, lines 571–623. The time horizon is chosen once for the
whole family. Undo the two weight changes on the actual dual entire
curve, and use precisely the original weak harmonic datum on B₇.
-/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Paper.SmoothRows (cutResolvent)
namespace Helmholtz.WFA2

def liftCost (a B T : ℝ) : ℝ := (Real.sqrt a)⁻¹ * (1+4*T) * Real.sqrt B

theorem weak_lift {n : Medium} {a B T κ : ℝ}
    (hn : OriginalMedium n) (ha : 0 < a) (hlo : ∀ x, a ≤ n x) (hhi : ∀ x, n x ≤ B)
    (ht : 0 < T) (hcore : SymmetricCore (SmoothGraph n) κ)
    (ho : Observable (SmoothGraph n) T)
    {H : Plane → ℂ} (hm : MemLp H 2 (volume.restrict (ball 7)))
    (he : LocalEquation 7 1 0 H) :
    ∃ U : ℂ → Space, L2Lift n H (liftCost a B T) T U := by
  obtain ⟨P,Q,hw⟩ := weighted_pair hn.1.continuous ha hlo hhi
  obtain ⟨U,hd,h₀,hu⟩ := dual_entire hcore ho ht _ (harmonic_orthogonal hw hn hm he)
  refine ⟨fun z ↦ Q (duality.symm (U z)), ?_, ?_, ?_⟩
  · exact Q.differentiable.comp (duality.symm.toContinuousLinearEquiv.differentiable.comp hd)
  · dsimp only
    rw [h₀, LinearIsometryEquiv.symm_apply_apply, weighted_inverse hw hn.2.1]
    filter_upwards [data_ae hm] with x hx hx'
    exact hx.trans (indicator_of_mem (mem_ball.mpr hx') _)
  · intro z
    refine ⟨graph_to_equation hw hn z _ (hu z).1, ?_⟩
    have hq := (hw.2 (duality.symm (U z))).2
    rw [duality.symm.norm_map] at hq
    have hx := (hu z).2
    rw [duality.norm_map] at hx
    have hp := (hw.1 (dataSpace hm)).2
    rw [data_norm hm] at hp
    apply hq.trans
    apply (mul_le_mul_of_nonneg_left (hx.trans
      (mul_le_mul_of_nonneg_left hp (by positivity))) (by positivity :
        0 ≤ (Real.sqrt a)⁻¹)).trans_eq
    unfold liftCost
    ring

theorem entire_from_tests {A : Set Medium} {R : Medium → ℝ → Resolvent} {a B : ℝ}
    (hp : PoissonInteriorL2) (hd : DistributionUnique) (hex : DiskExtension)
    (ha : 0 < a) (hB : 0 < B) (hA : ∀ n ∈ A, OriginalMedium n)
    (hlo : ∀ n ∈ A, ∀ x, a ≤ n x) (hhi : ∀ n ∈ A, ∀ x, n x ≤ B)
    (hR : ∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7)
    (hcut : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R r C) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ SolvesEntire A C T ∧ FullLift A C T := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,L,hκ,hL,h⟩ := uniform_core hB hA hhi hR hcut
  obtain ⟨T,hT,hobs⟩ := simultaneous_observation (g := SmoothGraph) (A := A)
    hκ hL.le parseval_interval (fun n hn ↦ (h n hn).1) (fun n hn ↦ (h n hn).2)
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hb (n) (hn : n ∈ A) (x) : |n x| ≤ B := by
    rw [abs_of_pos ((hA n hn).2.1 x)]
    exact hhi n hn x
  have hD : 0 < liftCost a B T := by unfold liftCost; positivity
  obtain ⟨C,hC,hf,hj⟩ := graph_lift hp hd hex l1_plancherel plane_inversion
    hB.le hb hA hD ht (fun n hn _ hm he ↦ weak_lift (hA n hn) ha (hlo n hn)
      (hhi n hn) ht (h n hn).1 (hobs n hn) hm he)
  exact ⟨C,T,hC,ht,hf,hj⟩

#print axioms weak_lift
#print axioms entire_from_tests
end Helmholtz.WFA2
end

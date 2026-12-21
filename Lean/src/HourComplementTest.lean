import HourTraceGap
import HourFTerminalWalls

/- A test on the physical disk is extended by zero after taking
the adjoint cutoff. The order of these two operations matters. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology Real InnerProduct ComplexConjugate
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball volumeFactor onBall ball_ae)
open Helmholtz.P1S4Actual (Pure fixedRow fixedOp moment)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Nontrapping.EscapeGraph (mask_norm)
variable {S h D : ℝ} {B : Symbol} {g : Signal}

theorem disk_duality (S : ℝ) (u v : Signal) :
    inner ℂ (restrictDisk S u) v = inner ℂ u (restrictDisk S v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrictDisk_ae S u,restrictDisk_ae S v] with x hx hy
  by_cases h : x ∈ ball S <;> simp [hx,hy,h]

theorem disk_restrict (S : ℝ) (u : Signal) : Inside S (restrictDisk S u) := by
  filter_upwards [restrictDisk_ae S u] with y hy hn
  exact hy.trans (indicator_of_notMem hn _)

theorem norm_restrict (S : ℝ) (u : Signal) : ‖restrictDisk S u‖ ≤ ‖u‖ := mask_norm _ _ _

theorem disk_cap {v : Signal} (hd : 0 ≤ D)
    (hv : ∀ᵐ x : Plane, x ∈ ball S → ‖v x‖ ≤ D) :
    ‖restrictDisk S v‖ ≤ D*volumeFactor S := by
  let u := onBall S (fun _ => 1) continuous_const
  change _ ≤ D*‖u‖
  rw [← Real.norm_of_nonneg hd,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrictDisk_ae S v,hv,Lp.coeFn_smul D u,
    ball_ae S (fun _ => 1) continuous_const] with x hx hn hy hz
  rw [hx,hy,Pi.smul_apply,norm_smul,show u x = _ from hz]
  by_cases hs : x ∈ ball S
  · rw [indicator_of_mem hs,indicator_of_mem hs,norm_one,mul_one,Real.norm_of_nonneg hd]
    exact hn hs
  simp [hs]

def defectTest (S h : ℝ) (B : Symbol) (g : Signal) :=
  g - restrictDisk S (adjoint (fixedOp B h) g)

theorem defect_inside (hs : 4 ≤ S) (hg : Inside 3 g) : Inside S (defectTest S h B g) := by
  let v := adjoint (fixedOp B h) g
  filter_upwards [hg,disk_restrict S v,Lp.coeFn_sub g (restrictDisk S v)] with x hx hv he hy
  have hz : x ∉ ball 3 := fun hu => hy (mem_ball.mpr (by linarith [mem_ball.mp hu]))
  exact he.trans (by simp [hx hz,hv hy])

theorem defect_pair (S h : ℝ) (B : Symbol) (g f : Signal) :
    inner ℂ (defectTest S h B g) f =
      inner ℂ g (f - fixedOp B h (restrictDisk S f)) := by
  rw [defectTest,inner_sub_left,disk_duality,adjoint_inner_left,inner_sub_right]

theorem defect_bound (hb : Pure B) (S : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ g : Signal, Inside 3 g →
      ‖defectTest S h B g‖ ≤ D/h*‖g‖ := by
  obtain ⟨C,hC,hc⟩ := hb.row_norm
  have hv : 0 ≤ volumeFactor 3 := norm_nonneg _
  refine ⟨1+C*volumeFactor 3,by positivity,?_⟩
  rintro h ⟨hh,hu⟩ g hg
  let v := defectTest S h B g
  by_cases hz : v = 0
  · change ‖v‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have he : ‖restrictDisk 3 (fixedOp B h (restrictDisk S v))‖ ≤ C/h*‖v‖*volumeFactor 3 := by
    apply disk_cap (by positivity)
    filter_upwards [(hb.realizes hh).acts (restrictDisk S v)] with y hy _
    rw [hy]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hc h hh y) (norm_restrict S v) (norm_nonneg _) (by positivity))
  have hz' := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_right _ hz'
  calc
    _ = ‖inner ℂ (defectTest S h B g) v‖ := by
      change ‖v‖*‖v‖ = ‖inner ℂ v v‖
      rw [inner_self_eq_norm_sq_to_K,← sq]
      simp
    _ ≤ ‖g‖*‖v‖+‖g‖*(C/h*‖v‖*volumeFactor 3) := by
      rw [defect_pair,inner_sub_right,← hg.test (fixedOp B h (restrictDisk S v))]
      exact (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))
    _ = (h+C*volumeFactor 3)/h*‖g‖*‖v‖ := by field_simp <;> ring
    _ ≤ _ := by gcongr

theorem disk_leak (hb : Pure B) (hs : 4 ≤ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h > 0, ∀ f : Signal,
      ‖restrictDisk 3 (fixedOp B h f - fixedOp B h (restrictDisk S f))‖ ≤ C*h^N*‖f‖ := by
  obtain ⟨C,hC,hc⟩ := hb.moment_ae 0
  obtain ⟨D,hD,hd⟩ := hb.moment_mass (2*N+2)
  have hv : 0 ≤ volumeFactor 3 := norm_nonneg _
  refine ⟨Real.sqrt (C*D)*volumeFactor 3,by positivity,?_⟩
  intro h hh f
  rw [show Real.sqrt (C*D)*volumeFactor 3*h^N*‖f‖ =
    Real.sqrt (C*D)*h^N*‖f‖*volumeFactor 3 by ring]
  apply disk_cap (by positivity)
  filter_upwards [Lp.coeFn_sub (fixedOp B h f) (fixedOp B h (restrictDisk S f)),
    (hb.realizes hh).acts f,(hb.realizes hh).acts (restrictDisk S f)] with x he hx hy hz
  rw [he,Pi.sub_apply,hx,hy,← disk_duality,← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hl : ‖x‖+1 ≤ S := by linarith [mem_ball.mp hz]
  have hi := (hd h hh x).1
  let u := fixedRow B h x - compactRow S B h x
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [signal_energy,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm N 2]
  refine (integral_mono_ae hu (hi.const_mul (C*h^(2*N))) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (fixedRow B h x) (compactRow S B h x),
      restrictDisk_ae S (fixedRow B h x),hc h hh x] with y hy hcut henv
    change ‖(fixedRow B h x - compactRow S B h x : Signal) y‖^2 ≤ _
    rw [hy,Pi.sub_apply,compactRow,hcut]
    by_cases he : y ∈ ball S
    · rw [indicator_of_mem he,sub_self,norm_zero,zero_pow (by decide)]
      unfold Helmholtz.P1S4Actual.moment
      positivity
    rw [indicator_of_notMem he,sub_zero]
    exact tail_point hC hh hl he henv N
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hd h hh x).2 (by positivity)).trans_eq
      (by ring)

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end

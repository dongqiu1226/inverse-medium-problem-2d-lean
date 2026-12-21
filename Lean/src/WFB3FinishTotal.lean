import HourELow
import HourBRows
import HourDSimple
import NextD1Approx

/-! main.tex, §5 first paragraph. A uniform L² estimate for the total
plane waves on the unit disk. The two families can have unrelated
cut resolvents and different representatives of their measured data. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.ScatteringPhysical
open Helmholtz.HourD (Geometry ClassicalFacts)
open Helmholtz.P1S5Flow.Perturb
open Helmholtz.Direct.Cut (Space Resolvent)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball onBall ball_ae mem_ball ball_norm volumeFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide (all_cuts CutAt unitDisk MaterialBound)
set_option maxHeartbeats 1700000

variable {S : Set Medium} {n : Medium} {F : Forward} {M C K k : ℝ}
  {H : Radial.Profile} {v : ℝ → Plane → ℂ} {R : Resolvent}

def OnUnitDisk (f : Plane → ℂ) (u : Space) :=
  ∀ᵐ x : Plane, ‖x‖ < 1 → u x = f x

def cost (K C M : ℝ) :=
  volumeFactor 1 + C*K*Real.sqrt (unitDisk.real univ*M^2)

theorem cost_nonneg (hK : 0 < K) (hc : 0 ≤ C) (M : ℝ) : 0 ≤ cost K C M :=
  add_nonneg (norm_nonneg _) (by positivity)

theorem represent_total (c : ClassicalFacts H) (hn : ContDiff ℝ 1 n.n)
    (hm : MaterialBound M n.n) (hc : 0 ≤ C) (hk : 0 < k) (hu : k ≤ K)
    (hR : CutAt H n k C R) (hv : ∀ θ, solution n k θ (v θ)) (d : ℝ) :
    ∃ u : Space, OnUnitDisk (field k v d) u ∧ ‖u‖ ≤ cost K C M := by
  let p := onBall 1 (incident k d) (incidentE_cont k d)
  let w := R ((k:ℂ)^2 • vectorE n k d)
  have hp : ‖p‖ ≤ volumeFactor 1 := by
    simpa only [one_mul] using ball_norm (r:=1) (incidentE_cont k d) zero_le_one
      (fun x _ => (incidentE_abs k d x).le)
  have hw := scatteredE_cut c hn hk hR.cut hv d
  have hq : ‖w‖ ≤ C*k*‖n.l2‖ := by
    refine (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hR.norm (norm_nonneg _)).trans_eq ?_)
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,vectorE_norm]
    field_simp
  refine ⟨p+w,?_,(norm_add_le _ _).trans (add_le_add hp (hq.trans ?_))⟩
  · filter_upwards [Lp.coeFn_add p w,ball_ae 1 (incident k d) (incidentE_cont k d),hw]
      with x hx hy hz
    intro h
    change p x = _ at hy
    change ‖x‖ ≤ 7 → w x = v d x at hz
    rw [hx,Pi.add_apply,hy,indicator_of_mem (mem_ball.mpr h),hz (by linarith)]
    rfl
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hu hc)
      (Real.le_sqrt_of_sq_le (contrastE_energy (n:=n) hm)) (norm_nonneg _)
      (mul_nonneg hc (hk.le.trans hu))

def TotalBound (S : Set Medium) (K L : ℝ) : Prop :=
  ∀ n ∈ S, ContDiff ℝ 1 n.n ∧ ∀ k ∈ Data.band K,
    ∀ v : ℝ → Plane → ℂ, (∀ θ, solution n k θ (v θ)) →
      ∀ d : ℝ, ∃ u : Space, OnUnitDisk (field k v d) u ∧ ‖u‖ ≤ L

theorem total_bound (c : ClassicalFacts H) (g : Geometry S) (hK : 2 ≤ K) :
    ∃ L, 0 ≤ L ∧ TotalBound S K L := by
  obtain ⟨M,C,_,hc,h⟩ := all_cuts c g
  refine ⟨cost K C M,cost_nonneg (by linarith) hc M,?_⟩
  intro n hn
  obtain ⟨hb,hd,hr⟩ := h n hn
  refine ⟨hd,?_⟩
  intro k hk v hv d
  have hk' : 1 ≤ k := by linarith [show K/2 ≤ k from hk.1]
  obtain ⟨R,hR⟩ := hr k hk'
  exact represent_total c hd hb hc (zero_lt_one.trans_le hk') hk.2 hR hv d
end Helmholtz.Simple.Diff.Regularization
end

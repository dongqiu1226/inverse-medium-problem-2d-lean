import HourTestRapid
import HourFTerminalRapid
import HourDiskSymbol

/-!
The observation window and the short-time input use different spectral
profiles. Choose one terminal symbol for both. First localize χ(H) at
time zero, then apply the wider propagator to that compact output.
The norm bounds used to absorb the time-zero error do not depend on t.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open LongChain (Op)

open Filter Set MeasureTheory
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.FirstWave.CommonDisk (mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp fixedRow)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Calculus (time energy propagator norm_bound continuous_time)
open Helmholtz.P1S4Resolvent (operator resolvent)
open Helmholtz.P1S4Test (cutoff_uniform)
open Helmholtz.ShortSymbol (Symbol)
open scoped Topology Real

variable {S R T h t : ℝ} {m : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {B L : Symbol}

theorem nested_propagator (H : Profile χ) (H' : Profile ϑ)
    (he : ∀ E ∈ tsupport χ, ϑ E = 1) (m : ℝ → Plane → ℝ) (h t : ℝ) (f : Signal) :
    operator m χ h t f = operator m ϑ h t (operator m χ h 0 f) := by
  let J := Helmholtz.P1S4Resolvent.resolvent (m h) h
  have hc := continuous_time H.smooth.continuous H.compact H.positive h 0
  have hc' := continuous_time H'.smooth.continuous H'.compact H'.positive h t
  suffices eq : propagator J χ h t = propagator J ϑ h t * propagator J χ h 0 by
    exact congrArg (fun A : Op => A f) eq
  unfold propagator
  rw [← cfc_mul (time ϑ h t) (time χ h 0) J hc'.continuousOn hc.continuousOn]
  apply cfc_congr
  intro z _
  by_cases hz : χ (energy z) = 0
  · simp [time,hz]
  simp [time,he _ (subset_tsupport _ hz)]

theorem defect_uniform (hb : Pure B) (H : Profile χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, ∀ f : Signal,
      ‖(1-fixedOp B h) (operator m χ h t f)‖ ≤ C*‖f‖ := by
  obtain ⟨A,hA,ha⟩ := norm_bound H.smooth.continuous H.compact
  obtain ⟨D,hD,hd⟩ := cutoff_uniform hb.cutoff
  refine ⟨(1+D)*A,by positivity,?_⟩
  filter_upwards [hd] with s hd t f
  have hb' : ‖1-fixedOp B s‖ ≤ 1+D := by
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add ((1 : Op).opNorm_le_bound zero_le_one (fun f => by simp)) hd
  rw [mul_assoc]
  exact ((1-fixedOp B s : Op).le_opNorm _).trans
    (mul_le_mul hb' (((operator m χ s t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (ha _ _ _) (norm_nonneg _))) (norm_nonneg _) (by positivity))

theorem nested_localization (ref : StaticConstruction.ClassicalRules)
    (M : Motion m) (H : Profile χ) (H' : Profile ϑ)
    (he : ∀ E ∈ tsupport χ, ϑ E = 1) (hs : 4 ≤ S) (ht : 0 ≤ T) :
    ∃ B : Symbol, Pure B ∧ Localization m ϑ T S B ∧ Localization m χ T S B := by
  obtain ⟨Y,hY,hy⟩ := localized_symbol ref M H hs (le_refl 0)
  obtain ⟨R,hR,hr⟩ := Terminal.fixed_support hY
  let S' := max S (R+1)
  have hh : S ≤ S' := le_max_left _ _
  obtain ⟨B,hB,hb⟩ := localized_symbol ref M H' (hs.trans hh) ht
  refine ⟨B,hB,?_,?_⟩
  · intro n
    obtain ⟨D,hD,hd⟩ := hb n
    refine ⟨D,hD,?_⟩
    filter_upwards [hd] with s hd t hT f hf
    apply hd t hT f
    filter_upwards [hf] with x hx hx'
    exact hx (fun h => hx' (mem_ball.mpr ((mem_ball.mp h).trans_le hh)))
  intro n
  obtain ⟨D,hD,hd⟩ := hb n
  obtain ⟨J,hJ,hj⟩ := hy n
  obtain ⟨A,hA,ha⟩ := norm_bound H.smooth.continuous H.compact
  obtain ⟨K,hK,hk⟩ := cutoff_uniform hY.cutoff
  obtain ⟨C,hC,hc⟩ := defect_uniform (m:=m) hB H'
  refine ⟨D*K*A+C*J,by positivity,?_⟩
  filter_upwards [hd,hj,hk,hc,self_mem_nhdsWithin] with s hd hj hk hc h₀ t hT f hf
  have hp : 0 < s := h₀
  let u := operator m χ s 0 f
  let v := fixedOp Y s u
  let F := fun w : Signal => (1-fixedOp B s) (operator m ϑ s t w)
  have hv : Inside S' v := by
    filter_upwards [hr s hp u] with x hx hx'
    apply hx
    have hx'' : S' ≤ ‖x‖ := not_lt.mp (mt mem_ball.mpr hx')
    exact (show R < R+1 by linarith).trans_le ((le_max_right _ _).trans hx'')
  have hv' : ‖v‖ ≤ K*(A*‖f‖) :=
    ((fixedOp Y s).le_opNorm u).trans (mul_le_mul hk (((operator m χ s 0).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (ha _ _ _) (norm_nonneg _))) (norm_nonneg _) hK.le)
  have hu : ‖u-v‖ ≤ J*s^n*‖f‖ := hj 0 (by simp) f hf
  have ha' : F u = F v + F (u-v) := by
    unfold F
    rw [map_sub,map_sub]
    abel
  rw [nested_propagator H H' he]
  change ‖F u‖ ≤ _
  rw [ha']
  refine (norm_add_le _ _).trans ((add_le_add ((hd t hT v hv).trans
    (mul_le_mul_of_nonneg_left hv' (by positivity))) ((hc t (u-v)).trans
      (mul_le_mul_of_nonneg_left hu hC.le))).trans_eq ?_)
  ring

def Broad (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (T S : ℝ) (L : Symbol) :=
  ∃ B : Symbol, Pure B ∧ Localization m χ T S B ∧
    ∀ h > 0, ∀ y : Plane, ‖y‖ ≤ 2 → fixedRow L h y = fixedRow B h y

end Helmholtz.Nontrapping.ShellGain.Early
end

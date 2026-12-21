import P1S5Gen
import Helmholtz.P1S5Residue

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Local real differentiability of the actual generator in angle and
intercept away from the two vertical directions.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Helmholtz.P1S5Partial
open Real Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1450000

variable {G : Plane → ℂ} {h θ p κ m : ℝ} {d k : ℕ}

theorem smooth_slope (hh : 0 < h) (hc : cos θ ≠ 0) (p : ℝ) (d : ℕ) :
    ContDiffAt ℝ d (fun z : ℝ × ℝ => slopePair h z.1 z.2) (θ,p) := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ d (fun z : ℝ × ℝ => tan z.1/h) (θ,p)
    exact ((Real.contDiffAt_tan.mpr hc).comp (θ,p) contDiffAt_fst).div_const h
  change ContDiffAt ℝ d (fun z : ℝ × ℝ => z.2/(h*cos z.1)) (θ,p)
  exact contDiffAt_snd.div (contDiffAt_const.mul (contDiffAt_fst.cos))
    (mul_ne_zero hh.ne' hc)

theorem smooth_generator (hg : ContDiff ℝ d G) (hh : 0 < h) (hc : cos θ ≠ 0)
    (p κ m : ℝ) :
    ContDiffAt ℝ d (realGenerator (generator G κ h m)) (θ,p) := by
  have ht : ContDiffAt ℝ d (fun z : ℝ × ℝ => κ*h^m/cos z.1) (θ,p) :=
    contDiffAt_const.div contDiffAt_fst.cos hc
  have hv : ContDiffAt ℝ d (fun z : ℝ × ℝ => ((κ*h^m/cos z.1:ℝ):ℂ)) (θ,p) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (θ,p) ht
  have hu := (contDiffAt_const (c:=Complex.I)).mul hv
  have he := hu.mul (hg.contDiffAt.comp (θ,p) (smooth_slope hh hc p d))
  apply he.congr_of_eventuallyEq
  have hc' : ContinuousAt (fun z : ℝ × ℝ => cos z.1) (θ,p) := by fun_prop
  filter_upwards [hc'.eventually_ne hc] with z hz
  exact if_neg hz

theorem smooth_intercept (z : Plane) (θ : ℝ) (d : ℕ) :
    ContDiffAt ℝ d (intercept z) θ := by
  unfold intercept
  fun_prop

theorem raw_column (hg : ContDiff ℝ d G) (hh : 0 < h) (hc : cos θ ≠ 0)
    (hk : k ≤ d) (z : Plane) (κ m : ℝ) (l : ℕ) :
    datum G κ h m z θ k l = iteratedDeriv l
      (fun u => vertical (realGenerator (generator G κ h m)) k (u,intercept z u)) θ := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with u hu
  exact column ((smooth_generator hg hh hu (intercept z u) κ m).of_le
    (by exact_mod_cast hk : (k:ℕ∞ω) ≤ d))

#print axioms smooth_slope
#print axioms smooth_generator
#print axioms smooth_intercept
#print axioms raw_column
end Helmholtz.P1S5Cone
end

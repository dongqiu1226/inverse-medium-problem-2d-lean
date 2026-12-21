import P1S5Trajectory
import P1S5Momentum

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Evaluate the generator equation at an arbitrary formal angle on a
single actual endpoint. The coefficients after recentering depend
only on the fixed angle and fixed intercept, not on the endpoint.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Cone Helmholtz.P1S5Taylor Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
open scoped ContDiff
set_option maxHeartbeats 1750000

def atAxis (G : Plane → ℂ) (κ h m θ p : ℝ) : GeneratorData :=
  axisData (realGenerator (generator G κ h m)) θ p

def forcing (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m s : ℝ)
    (z : Plane) (θ : ℝ) : Rows :=
  raise (values (vectorField (datum G κ h m z θ) (pathState J V G κ h m s z θ)))

variable {G : Plane → ℂ} {J D : ℕ} {h c κ m B s θ p : ℝ} {z : Plane}
    {V : ListField}

theorem actual_centered (hg : ContDiff ℝ D G) (hd : 3*J ≤ D) (hh : 0 < h)
    (hc : cos θ ≠ 0) (z : Plane) (κ m : ℝ) (a : ℕ → ℂ) :
    isCentered J a (datum G κ h m z θ) (atAxis G κ h m θ (intercept z θ))
      (P1S5Taylor.increment J a θ (intercept z)) := by
  have he := centered (smooth_generator
    (hg.of_le (by exact_mod_cast hd : (↑(3*J:ℕ):ℕ∞ω) ≤ D)) hh hc
    (intercept z θ) κ m) (smooth_intercept z θ J) a
  intro k hk
  have ht : datum G κ h m z θ k =
      traceData (realGenerator (generator G κ h m)) (intercept z) θ k :=
    funext (raw_column hg hh hc (by omega : k ≤ D) z κ m)
  rw [ht]
  exact he k hk

theorem actual_flux (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1)
    (hc : cos θ ≠ 0) (hp : intercept z θ = p) (s : ℝ) (a : ℕ → ℂ) :
    Same J (evaluate J a (forcing J V G κ h m s z θ))
      (P1Flow.generator J (normalized (atAxis G κ h m θ p)) p a
        (P1Flow.momentum J (path J V G κ h m s) z θ a)) := by
  subst p
  apply vector_generator (actual_centered hg.2.1 (by omega : 3*J ≤ D) hh.1 hc z κ m a)
    (starts_increment _ _ _ _)
  exact velocity_momentum (J:=J) (x:=pathState J V G κ h m s z θ)
    (t:=θ) (Φ:=path J V G κ h m s) (b:=intercept z) (z:=z)
    (path_base J V G κ h m s z)
    (fun i l hi => path_entry hg hd hv hh hz (by omega : i < J)
      (by omega : l+1 ≤ J+1) s θ) a

theorem path_each_time (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1)
    (i : ℕ) (hi : i ≤ J) (l : ℕ) (hl : l ≤ J+1) (s θ : ℝ) :
    HasDerivAt (fun u => iteratedDeriv l (path J V G κ h m u i z) θ)
      (forcing J V G κ h m s z θ i l) s := by
  cases i with
  | zero => exact hasDerivAt_const s (iteratedDeriv l (path J V G κ h m 0 0 z) θ)
  | succ i =>
    simp_rw [path_entry hg hd hv hh hz (by omega : i < J) hl]
    exact path_time J V G κ h m s z θ (i,l)

#print axioms actual_centered
#print axioms actual_flux
#print axioms path_each_time
end Helmholtz.P1S5Flow
end

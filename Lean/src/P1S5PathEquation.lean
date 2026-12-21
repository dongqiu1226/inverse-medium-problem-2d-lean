import P1S5PathEnd
import P1S5ActualFlux

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
The time derivative of the difference of the two phase values is
the difference of a single polynomial in the two momenta. This
identity holds at every formal angular displacement.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Cone Helmholtz.P1S5Taylor Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set Polynomial
open Helmholtz.P1Flow
set_option maxHeartbeats 1850000

variable {G : Plane → ℂ} {J D : ℕ} {h c κ m B s θ p : ℝ} {z z' : Plane}
    {V : ListField}

theorem taylor_time {F : ℝ → Rows} {Y : Rows} {q : ℕ}
    (hf : ∀ i ≤ J, HasDerivAt (fun u => F u i q) (Y i q) s) :
    JetDeriv (fun u => P1Flow.taylor J (F u) q) (P1Flow.taylor J Y q) s := by
  apply JetDeriv.sum
  intro i hi
  have ht := JetDeriv.lift ((hf i (Nat.le_of_lt_succ
    (Finset.mem_range.mp hi))).div_const (q.factorial:ℂ))
  simpa only [mul_zero,add_zero] using ht.mul (JetDeriv.const (X^i) s)

theorem path_taylor (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (θ s : ℝ) (q : ℕ) (hq : q ≤ J+1) :
    JetDeriv (fun u => P1Flow.taylor J (table (path J V G κ h m u) z z' θ) q)
      (P1Flow.taylor J (forcing J V G κ h m s z' θ-forcing J V G κ h m s z θ) q) s := by
  apply taylor_time (F:=fun u => table (path J V G κ h m u) z z' θ)
  intro i hi
  simp_rw [path_table hg hd hv hh hz hz' _ θ i hi q hq]
  exact (path_each_time hg hd hv hh hz' i hi q hq s θ).sub
    (path_each_time hg hd hv hh hz i hi q hq s θ)

theorem path_equation (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (hc : cos θ ≠ 0) (hp : intercept z θ = p) (hp' : intercept z' θ = p)
    (s : ℝ) (a : ℕ → ℂ) (j : ℕ) (hj : j ≤ J) :
    let P := momentum J (path J V G κ h m s) z θ a
    let g := normalized (atAxis G κ h m θ p)
    let L := P1Flow.taylor J (forcing J V G κ h m s z' θ-forcing J V G κ h m s z θ)
    (compose (J+1) L (correction J a)).coeff j =
      (P1Flow.generator J g p a (fun i => P i +
        substituted (path J V G κ h m s) J z z' θ a 1 i.val)).coeff j -
        (P1Flow.generator J g p a P).coeff j := by
  dsimp only
  rw [momentum_gap (path_table hg hd hv hh hz hz' s θ) a,
    compose_shorten (Nat.le_succ J) _ a j hj]
  have he := (actual_flux hg hd hv hh hz' hc hp' s a).sub
    (actual_flux hg hd hv hh hz hc hp s a)
  rw [← evaluate_sub] at he
  rw [← coeff_sub]
  exact he j hj

#print axioms taylor_time
#print axioms path_taylor
#print axioms path_equation
end Helmholtz.P1S5Flow
end

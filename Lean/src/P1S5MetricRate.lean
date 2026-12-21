import P1S5MetricSymbols
import ProfileJets
import Helmholtz.P1S5RealRate

/-!
Class C. Lemma 5.9, source/main.tex 3086–3118.
The leading term needs its exact profile, because the uniform
energy estimate for the higher coefficients loses half a power.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

open Helmholtz.Concentration.Lines

theorem profileOne_rate {P : Plane → ℝ} {r : ℕ} (hs : ContDiff ℝ r P)
    (hk : HasCompactSupport P) (hn : N ≤ r) (κ m s : ℝ) :
    Rate N m (fun h z => s * profileOne P κ m h z) := by
  have he : (fun h z => s * profileOne P κ m h z) =
      (fun h : ℝ => profile P h⁻¹ (s*(2*κ)*h^m)) := by
    funext h z
    simp only [profileOne,profile,verticalMap,Moments.point_eq,div_eq_inv_mul]
    ring
  rw [he]
  have hq : ContDiff ℝ N P := hs.of_le (by exact_mod_cast hn)
  refine ⟨fun h _ z _ => (profile_reg hq _ _).contDiffAt,?_⟩
  intro j hj
  obtain ⟨C,hC,hi⟩ := profile_jet_bounds hs hk
  refine ⟨|s*(2*κ)| * C,by positivity,?_⟩
  intro h hh z _
  have hp := hh.1
  refine (hi h⁻¹ (one_le_inv₀ hp |>.mpr hh.2) _ j (hj.trans hn) z).trans_eq ?_
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp m),Real.rpow_sub hp,Real.rpow_natCast,
    inv_pow]
  ring

theorem Built.metric_rate (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+(N+1)+2)+J+4 ≤ D)
    (hn : n ≤ J) (hp : 0 < n) :
    Rate N (metricRate m n) (fun h => metric U h n) := by
  have hs := hu.energy_symbol hf hg hd (A:=univ) (b:=0) (.inl rfl) hn hp
  rw [add_zero] at hs
  exact hs.real_rate 0

theorem Built.divided_rate (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+(N+1)+2)+J+4 ≤ D)
    (hm : 5 ≤ m) (h₁ : Rate N m (fun h => metric U h 1))
    (hn : n ≤ J) (hp : 0 < n) :
    Rate N (m-1) (fun h z => (h^n)⁻¹*metric U h n z) := by
  by_cases he : n = 1
  · subst n
    simpa only [Nat.cast_one] using h₁.divide 1
  apply ((hu.metric_rate hf hg hd hn hp).divide n).relax
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  unfold metricRate
  nlinarith

#print axioms profileOne_rate
#print axioms Built.metric_rate
#print axioms Built.divided_rate
end Helmholtz.P1S5Flow
end

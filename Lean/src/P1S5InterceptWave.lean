import P1S5Amplitude
import Helmholtz.P1S5ProjectSpatial

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
At order one the antisymmetric generator only uses its imaginary
part. This is a real continuous linear operation, so it commutes
with the angular mean, not with an arbitrary nonzero Fourier mode.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Helmholtz.P1S5Slice Real Set
open scoped ComplexConjugate ContDiff
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1350000

def anti (s : ℝ) : ℂ →L[ℝ] ℂ :=
  ((s:ℂ)*Complex.I) • (Complex.ofRealCLM.comp Complex.imCLM)

theorem anti_eq (s : ℝ) (w : ℂ) : anti s w = (s:ℂ)*((w-conj w)/2) := by
  change (s:ℂ)*Complex.I*(w.im:ℂ) = _
  rw [Complex.im_eq_sub_conj]
  field_simp [Complex.I_ne_zero]

theorem twice_wave {f : ℝ → ℂ} (hp : Function.Periodic f (2*π))
    (hf : ContDiff ℝ 2 f) :
    ∃ x x' x'' : Wave, asReal x = f ∧ Graph x x' ∧ Graph x' x'' := by
  have hk (j : ℕ) (hj : j ≤ 2) := hf.continuous_iteratedDeriv j (by exact_mod_cast hj)
  obtain ⟨x,h⟩ := descend hp hf.continuous
  obtain ⟨y,hy⟩ := descend (periodic_jet hp 1) (hk 1 (by norm_num))
  obtain ⟨z,hz⟩ := descend (periodic_jet hp 2) (hk 2 (by norm_num))
  refine ⟨x,y,z,h,?_,?_⟩
  · intro t
    rw [h,hy,iteratedDeriv_one]
    exact (hf.differentiable (by simp) t).hasDerivAt
  intro t
  rw [hy,hz,show iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) from iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv 1 (by norm_num) t).hasDerivAt

variable {G : Plane → ℂ} {c h : ℝ} {D : ℕ} {z : Plane}

theorem intercept_regular (hg : ConeDecay G c D) (hd : 9 ≤ D) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ ≤ 1) (κ m : ℝ) :
    let f := atPoint (generator G κ h m) 1 z
    ContDiff ℝ 2 f ∧ Function.Periodic f (2*π) ∧ ∀ t, f (t+π) = f t := by
  let F := fun i t => datum G κ h m z t 1 i
  have hc (t : ℝ) : HasDerivAt (F 0) (F 1 t) t :=
    datum_chain hg (r:=3) (by omega) κ m hh hz 1 0 (by omega) t
  have hd' (t : ℝ) : HasDerivAt (F 1) (F 2 t) t :=
    datum_chain hg (r:=3) (by omega) κ m hh hz 1 1 (by omega) t
  have he : F 0 = atPoint (generator G κ h m) 1 z := by
    funext t
    simp only [F,datum,component,iteratedDeriv_zero]
  dsimp only
  rw [← he]
  refine ⟨?_,?_,?_⟩
  · change ContDiff ℝ (1+1) (F 0)
    rw [contDiff_succ_iff_deriv,show deriv (F 0) = F 1 from funext fun t => (hc t).deriv,
      contDiff_one_iff_deriv,show deriv (F 1) = F 2 from funext fun t => (hd' t).deriv]
    exact ⟨fun t => (hc t).differentiableAt,by simp,fun t => (hd' t).differentiableAt,
      datum_cont hg (r:=3) (by omega) κ m hh hz 1 2 (by omega)⟩
  · intro t
    simp only [F,datum_periodic G κ h m z t]
  intro t
  simp [F,turn_data,turn]

theorem anti_mean {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (ht : ∀ t, f (t+π) = f t) (s : ℝ) :
    coeff (fun t => anti s (f t)) 0 = anti s (coeff f 0) := by
  rw [zero_mode hf hp ht,zero_mode (f:=fun t => anti s (f t)) ((anti s).continuous.comp hf)
    (fun t => congrArg (anti s) (hp t)) (fun t => congrArg (anti s) (ht t)),
    ← Complex.ofReal_inv,← Complex.real_smul,← Complex.real_smul,map_smul,
    (anti s).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]

#print axioms anti_eq
#print axioms twice_wave
#print axioms intercept_regular
#print axioms anti_mean
end Helmholtz.P1S5Cone
end

import Helmholtz.P1S5SymbolNorm

/-!
Class C. Lemma 5.9, source/main.tex 3086–3118.
Real scalar rates with the full spatial derivative norm. Each
constant is chosen independently of scale and position.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


abbrev RealField := ℝ → Plane → ℝ

def Rate (N : ℕ) (p : ℝ) (f : RealField) :=
  (∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → ContDiffAt ℝ N (f h) z) ∧
  ∀ j ≤ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 →
    ‖iteratedFDeriv ℝ j (f h) z‖ ≤ C*h^(p-(j:ℝ))

variable {p q : ℝ} {N : ℕ} {f g : RealField}

theorem Symbol.real_rate {u : ScaledField} (hu : Symbol univ N p u) (t : ℝ) :
    Rate N p (fun h z => (u h z t).re) := by
  refine ⟨fun h hh z hz => Complex.reCLM.contDiff.contDiffAt.comp z
    (hu.smooth hh hz t),?_⟩
  intro j hj
  have hv := hu.restrict hj
  obtain ⟨C,hC,hb⟩ := hv.bound_top
  refine ⟨‖Complex.reCLM‖*C,by positivity,?_⟩
  intro h hh z hz
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left (hv.smooth hh hz t)
    (n:=j) le_rfl).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb h hh z (mem_univ _) hz t) (norm_nonneg _)

theorem Rate.congr (hf : Rate N p f)
    (he : ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 → f h z = g h z) : Rate N p g := by
  have hh' (h : ℝ) (hh : h ∈ Ioc 0 1) (z : Plane) (hz : ‖z‖ < 1) :
      g h =ᶠ[𝓝 z] f h := (near_unit hz).mono (fun u hu => (he h hh u hu).symm)
  refine ⟨fun h hh z hz => (hf.1 h hh z hz).congr_of_eventuallyEq (hh' h hh z hz),?_⟩
  intro j hj
  obtain ⟨C,hC,hb⟩ := hf.2 j hj
  refine ⟨C,hC,?_⟩
  intro h hh z hz
  rw [((hh' h hh z hz).iteratedFDeriv (𝕜:=ℝ) j).self_of_nhds]
  exact hb h hh z hz

theorem Rate.relax (hf : Rate N p f) (hq : q ≤ p) : Rate N q f := by
  refine ⟨hf.1,?_⟩
  intro j hj
  obtain ⟨C,hC,hb⟩ := hf.2 j hj
  refine ⟨C,hC,?_⟩
  intro h hh z hz
  exact (hb h hh z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith)) hC)

theorem Rate.divide (hf : Rate N p f) (n : ℕ) :
    Rate N (p-(n:ℝ)) (fun h z => (h^n)⁻¹*f h z) := by
  refine ⟨fun h hh z hz => contDiffAt_const.mul (hf.1 h hh z hz),?_⟩
  intro j hj
  obtain ⟨C,hC,hb⟩ := hf.2 j hj
  refine ⟨C,hC,?_⟩
  intro h hh z hz
  have hp := hh.1
  have hc : ContDiffAt ℝ j (f h) z := (hf.1 h hh z hz).of_le (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j ((h^n)⁻¹ • f h) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hc,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hb h hh z hz) (by positivity)).trans_eq ?_
  rw [show p-(n:ℝ)-(j:ℝ)=p-(j:ℝ)-(n:ℝ) by ring,Real.rpow_sub hp (p-(j:ℝ)),
    Real.rpow_natCast]
  ring

#print axioms Symbol.real_rate
#print axioms Rate.congr
#print axioms Rate.relax
#print axioms Rate.divide
end Helmholtz.P1S5Flow
end

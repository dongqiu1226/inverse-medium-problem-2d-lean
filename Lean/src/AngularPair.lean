import AngularRealJets
import SmallOptics

/- Simultaneous admissibility, rotation, energy and low-band Fourier
control for a single pair. This does not identify the Fourier transform
of the coefficient with nonlinear far-field data. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Angular
open Lines

open Virial BTwo

def perturbation (N : ℕ) (a : ℝ) (x : Plane) : ℂ :=
  ((medium N a x-medium N (-a) x:ℝ):ℂ)

theorem perturbation_hat (N : ℕ) (a : ℝ) (ξ : Plane) :
    hat (perturbation N a) ξ = ((2*a : ℝ):ℂ) * hat (field N) ξ := by
  have hi (z : Plane) : perturbation N a z = ((2*a : ℝ):ℂ) * field N z := by
    unfold perturbation medium field
    push_cast
    ring
  have he (z : Plane) :
      Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * perturbation N a z =
        ((2*a : ℝ):ℂ) * (Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * field N z) := by
    rw [hi]
    ring
  unfold hat
  simp_rw [he]
  rw [integral_const_mul]
  ring

theorem pair_low {N : ℕ} {ξ : Plane} (hξ : ‖ξ‖ ≤ 2*(N:ℝ)/Real.exp 1) (a : ℝ) :
    ‖hat (perturbation N a) ξ‖ ≤ 2*|a| * mass*(1/2:ℝ)^N := by
  rw [perturbation_hat,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (low_band hξ) (by positivity : 0 ≤ 2*|a|)).trans_eq
    (by ring)

theorem wave_in_disk (N : ℕ) (a : ℝ) : tsupport (wave N a) ⊆ K := by
  intro z hz
  have hs := wave_supported N a hz
  change z ∈ closedBall (0:Plane) (1/4) at hs
  change z ∈ closedBall (0:Plane) (1/3)
  exact closedBall_subset_closedBall (by norm_num) hs

theorem angular_geometry :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N → ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      let n := medium N (b/(N:ℝ)^m)
      Coefficient n 2 ∧ (∀ z, 1/2 ≤ n z ∧ n z ≤ 2) ∧
        allLaunches n ∧ escapes n ∧ hitUnique n ∧ opticalMinimum n := by
  obtain ⟨A,ha,h⟩ := wave_scaled_jets 2
  refine ⟨(1/2000)/A,by positivity,?_⟩
  intro N hN m hm b hb
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hu (i : ℕ) (hi : i ≤ 2) (x : Plane) :
      ‖iteratedFDeriv ℝ i (wave N (b/(N:ℝ)^m)) x‖ ≤ 1/2000 := by
    have hiv : (i:ℝ) ≤ 2 := by exact_mod_cast hi
    have hpow : (N:ℝ)^((i:ℝ)-m) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hn (show (i:ℝ)-m ≤ 0 by linarith)
    exact (h N hN m b i hi x).trans
      ((mul_le_of_le_one_right (by positivity) hpow).trans ((le_div_iff₀ ha).mp hb))
  have hd : ContDiff ℝ 2 (wave N (b/(N:ℝ)^m)) :=
    (wave_smooth _ _).of_le (by change ((2 : ℕ) : WithTop ℕ∞) ≤ ∞; rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
  exact small_optics hd (wave_in_disk _ _) hu

theorem paired_modes (r : ℕ) :
    ∃ A B E : ℝ, 0 < A ∧ 0 < B ∧ 0 < E ∧
    ∀ N : ℕ, 1 ≤ N → ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
      let a := b/(N:ℝ)^m
      let n := medium N a
      let n' := medium N (-a)
      (∀ z : Plane, 1/4 ≤ ‖z‖ → n z = 1 ∧ n' z = 1) ∧
      (∀ z, (1/2 ≤ n z ∧ n z ≤ 2) ∧ (1/2 ≤ n' z ∧ n' z ≤ 2)) ∧
      allLaunches n ∧ allLaunches n' ∧ escapes n ∧ escapes n' ∧
      hitUnique n ∧ hitUnique n' ∧ opticalMinimum n ∧ opticalMinimum n' ∧
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z, n (rot u z) = n' z) ∧
      (∫ z : Plane, (n z-n' z)^2) = 4*a^2*E ∧
      (∀ i : ℕ, i ≤ r → ∀ z,
        ‖iteratedFDeriv ℝ i (wave N a) z‖ ≤ |b| * A*(N:ℝ)^((i:ℝ)-m)) ∧
      ∀ ξ : Plane, ‖ξ‖ ≤ 2*(N:ℝ)/Real.exp 1 →
        ‖hat (perturbation N a) ξ‖ ≤ 2*|a| * mass*(1/2:ℝ)^N := by
  obtain ⟨A,ha,hA⟩ := wave_scaled_jets r
  obtain ⟨B,hb,hB⟩ := angular_geometry
  obtain ⟨E,he,hE⟩ := medium_pair_energy
  obtain ⟨_,_,_,_,hf⟩ := mode_family
  refine ⟨A,B,E,ha,hb,he,?_⟩
  intro N hN m hm b hb'
  let a := b/(N:ℝ)^m
  have hN' : 0 < N := hN
  obtain ⟨_,_,_,_,_,⟨u,hu,hrot⟩,_⟩ := hf N hN'
  have hminus := hB N hN m hm (-b) (by rwa [abs_neg])
  simp only [neg_div] at hminus
  obtain ⟨_,hl,hg,ho,hi,hm₁⟩ := hB N hN m hm b hb'
  obtain ⟨_,hl',hg',ho',hi',hm₂⟩ := hminus
  refine ⟨?_,fun z => ⟨hl z,hl' z⟩,hg,hg',ho,ho',hi,hi',hm₁,hm₂,⟨u,hu,?_⟩,
    hE N hN' a,hA N hN m b,fun ξ hξ => pair_low hξ a⟩
  · intro z hz
    simp [medium,mode_zero N (Or.inr hz)]
  · intro z
    simp [medium,hrot]

#print axioms perturbation_hat
#print axioms pair_low
#print axioms wave_in_disk
#print axioms angular_geometry
#print axioms paired_modes
end Helmholtz.Concentration.Angular
end

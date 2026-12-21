import P1S5InterceptWave
import Helmholtz.P1S5MeanEnergy

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
Construct the two angular gradient waves of the first correction.
Their projected contraction with the optical direction is exactly
the reconstructed profile, pointwise at every angle.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Helmholtz.Concentration.Lines
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Helmholtz.P1S5Slice Real Set
open scoped ComplexConjugate ContDiff
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

variable {G : Plane → ℂ} {c h : ℝ} {D : ℕ} {z : Plane}

theorem normal_wave (hg : ConeDecay G c D) (hc : 0 < c) (hd : 9 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (κ m s : ℝ) :
    ∃ b : Wave, ContDiff ℝ 2 (asReal b) ∧
      (∀ t, asReal b t = anti s (atPoint (generator G κ h m) 1 z t)) ∧
      (∀ t, asReal b (t+π) = asReal b t) ∧
      Complex.I * fourierCoeff b 0 =
        ((s*(2*κ*h^m*reconstructed (imagPart G) !₂[z 0,z 1/h]):ℝ):ℂ) := by
  obtain ⟨hf,hp,ht⟩ := intercept_regular hg hd hh hz κ m
  let a := atPoint (generator G κ h m) 1 z
  have hd' : ContDiff ℝ 2 (fun t => anti s (a t)) := (anti s).contDiff.comp hf
  obtain ⟨b,hb⟩ := descend (f:=fun t => anti s (a t))
    (fun t => congrArg (anti s) (hp t)) hd'.continuous
  refine ⟨b,by rwa [hb],congrFun hb,?_,?_⟩
  · intro t
    rw [hb]
    exact congrArg (anti s) (ht t)
  rw [show fourierCoeff b = coeff (asReal b) from (unroll b).symm,
    hb,anti_mean hf.continuous hp ht,anti_eq,Complex.ofReal_mul,mul_left_comm]
  exact congrArg ((s:ℂ) * ·) (first_amplitude hg hc (by omega) hh hz κ m)

theorem gradient_waves (hg : ConeDecay G c D) (hc : 0 < c) (hd : 9 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (κ m s : ℝ) :
    ∃ X X' X'' Y Y' Y'' : Wave,
      Graph X X' ∧ Graph X' X'' ∧ Graph Y Y' ∧ Graph Y' Y'' ∧
      (∀ w : Plane, ∀ t, asReal (differential X Y w) t =
        anti s ((intercept w t:ℂ) * atPoint (generator G κ h m) 1 z t)) ∧
      (∀ t, 2*((cos t:ℂ)*asReal (project true X) t + (sin t:ℂ)*asReal (project true Y) t) =
        ((s*(2*κ*h^m*reconstructed (imagPart G) !₂[z 0,z 1/h]):ℝ):ℂ)) := by
  obtain ⟨b,hd',hb,ht,he⟩ := normal_wave hg hc hd hh hz κ m s
  let f := fun t : ℝ => -(sin t:ℂ)*asReal b t
  let g := fun t : ℝ => (cos t:ℂ)*asReal b t
  have hf : ContDiff ℝ 2 f := ((Complex.ofRealCLM.contDiff.comp contDiff_sin).neg).mul hd'
  have hg' : ContDiff ℝ 2 g := (Complex.ofRealCLM.contDiff.comp contDiff_cos).mul hd'
  have hp : Function.Periodic f (2*π) := by
    intro t
    simp only [f,sin_add_two_pi,asReal_periodic b t]
  have hq : Function.Periodic g (2*π) := by
    intro t
    simp only [g,cos_add_two_pi,asReal_periodic b t]
  obtain ⟨X,X',X'',hx,hx',hx''⟩ := twice_wave hp hf
  obtain ⟨Y,Y',Y'',hy,hy',hy''⟩ := twice_wave hq hg'
  refine ⟨X,X',X'',Y,Y',Y'',hx',hx'',hy',hy'',?_,fun t =>
    (first_energy hx' hy' (congrFun hx) (congrFun hy) ht t).trans he⟩
  intro w t
  change w 0 • asReal X t + w 1 • asReal Y t = _
  rw [hx,hy,← Complex.real_smul,map_smul]
  simp only [f,g,hb,Complex.real_smul,intercept]
  push_cast
  ring

#print axioms normal_wave
#print axioms gradient_waves
end Helmholtz.P1S5Cone
end

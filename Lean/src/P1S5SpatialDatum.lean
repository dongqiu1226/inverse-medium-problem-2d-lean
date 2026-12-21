import P1S5GradTaylor

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
Every entry of the generator has a genuine Fréchet derivative in
the uniform circle norm, including both vertical angles.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Real Set Metric Filter MeasureTheory
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1600000

variable {G : Plane → ℂ} {k l D N : ℕ} {κ c h m : ℝ} {z : Plane}

theorem datum_gradient (hg : ConeDecay G c D) (hd : 2*(k+2+l)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (κ m : ℝ) :
    Spatial z (fun y t => datum G κ h m y t k l) ∧
      ∀ v θ, Dx z v (fun y t => datum G κ h m y t k l) θ =
        rawGrad (datum G κ h m z θ) k l v θ := by
  let a := datum G κ h m
  have hw (y : Plane) : ∃ f : Wave, ‖y‖ ≤ 1 → asReal f = fun t => a y t k l := by
    by_cases hy : ‖y‖ ≤ 1
    · obtain ⟨f,hf⟩ := descend (f:=fun t => a y t k l)
        (fun t => by simp only [a,datum_periodic G κ h m y t])
        (datum_cont hg (r:=k+l) (by omega) κ m hh hy _ _ le_rfl)
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose F hF using hw
  have hv (v : Plane) : ∃ f : Wave, asReal f = fun t => rawGrad (a z t) k l v t :=
    descend (raw_periodic (datum_periodic G κ h m z) k l v)
      (continuous_iff_continuousAt.mpr (fun t =>
        (raw_deriv (datum_chain hg (r:=k+2+l) (by omega) κ m hh hz.le)
          (k:=k) (l:=l) (by omega) v t).continuousAt))
  obtain ⟨X,hX⟩ := hv (basisVec 0)
  obtain ⟨Y,hY⟩ := hv (basisVec 1)
  let A := differential X Y
  have he (v : Plane) (t : ℝ) :
      asReal (A v) t = rawGrad (a z t) k l v t := by
    change v 0 • asReal X t + v 1 • asReal Y t = _
    rw [raw_basis,hX,hY]
  obtain ⟨B,hB,hb⟩ := component_taylor hg hd hh κ m
  have hf : HasFDerivAt F A z := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    have ht : Continuous (fun y : Plane => B*‖y-z‖) := by fun_prop
    have ht' : B*‖z-z‖ < ε := by simpa using hε
    filter_upwards [unit_event hz,ht.continuousAt.eventually (gt_mem_nhds ht')]
      with y hy hu
    refine (real_bound (B:=B*‖y-z‖^2) (by positivity) ?_).trans
      ((show B*‖y-z‖^2 = B*‖y-z‖*‖y-z‖ by ring).trans_le
        (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)))
    intro t
    change ‖asReal (F y) t - asReal (F z) t - asReal (A (y-z)) t‖ ≤ _
    rw [hF y hy,hF z hz.le,he]
    exact hb z hz.le y hy t
  have hu : ∀ᶠ y in 𝓝 z, asReal (F y) = fun t => a y t k l :=
    (unit_event hz).mono hF
  refine ⟨⟨_,hf.differentiableAt,hu⟩,?_⟩
  intro v θ
  rw [wave_derivative hf.differentiableAt hu,hf.fderiv]
  exact he v θ

theorem datum_spatial (hg : ConeDecay G c D) (hd : 2*(N+2)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ < 1) (κ m : ℝ) :
    SData z (datum G κ h m) N := by
  intro k l h
  exact (datum_gradient hg (k:=k) (l:=l) (by omega) hh hz κ m).1

#print axioms datum_gradient
#print axioms datum_spatial
end Helmholtz.P1S5Cone
end

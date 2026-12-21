import HourShortAction
import Helmholtz.P1S4LegContinuous
import Helmholtz.P1S4MiddleError
import WFA3Resolve

/- Fixed reference limit in the diagonal part of the Gram estimate.
The flow used for the compactness argument solves the same two
directional equations as in the virial proof. Select the enlargement
inside the aperture and the non-return radius, before choosing h. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Set Filter MeasureTheory
open scoped Real Topology ContDiff InnerProduct
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Reference
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1Path (Flow)
open Helmholtz.Interfaces (Smoothing Trajectory LimitUniqueness separatedAt)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph

variable {m : ℝ → Plane → ℝ} {n : Fn} {T r d : ℝ} {χ : ℝ → ℝ}
    {z : Phase} {Ψ : ℝ → Flow} {Φ : Flow} {b : Symbol}

theorem trajectory_actual {u : ℝ → Phase} (hu : Trajectory n z u) : actual n u := by
  intro t
  obtain ⟨h₁,h₂⟩ := P1S4Energy.components hu t
  refine ⟨h₁,_,h₂,fun w => ?_⟩
  rw [real_inner_smul_right,real_inner_comm (gradient n (u t).1) w,inner_gradient_left]

theorem common_actual (ha : ContDiff ℝ 1 n) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hl : Approaches m n)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z)) :
    ∃ Φ : Flow, Close Ψ Φ ∧ ∀ z, Trajectory n z (fun t => Φ t z) := by
  obtain ⟨c,D,hc,h₁⟩ := P1S4Reference.bounds hm hl
  have hp (x) := hc.trans_le (h₁ x).1
  let σ := fun j : ℕ => 1/((j:ℝ)+1)
  have hσ : Tendsto σ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => (show (0:ℝ) < 1/((j:ℝ)+1) by positivity)⟩
  have uniq := P1S4Flow.entire (ha.differentiable one_ne_zero) hp
    (hu σ n hσ ha hp (fun K hK ε he => hσ.eventually (hl K hK ε he)))
  obtain ⟨Φ,hf,hΦ,_⟩ :=
    P1S4Flow.build ha hc (fun x => (h₁ x).1) (D:=D) (fun x => (h₁ x).2) uniq
  exact ⟨Φ,P1S4Reference.fixed hσ ha hp hm hu hl hΨ hΦ hf,hf⟩

theorem lifted_subset (b : Symbol) :
    tsupport (lift b) ⊆ tsupport (Function.uncurry b) := by
  apply closure_mono
  intro p hp
  change b p.1 p.2 ≠ 0
  intro h
  exact hp (by simp [lift,h])

theorem miss_separated (hT : 0 ≤ T) (hd : 0 < d) (hr : 3*d ≤ r)
    (hz : 4*d ≤ ‖z.2‖) (hb : near b z d)
    (hΦ : ∀ z, Trajectory n z (fun t => Φ t z)) (hc : Close Ψ Φ)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ¬ FlowNear n r t (tsupport (Function.uncurry b)) (tsupport (Function.uncurry b)) →
      separatedAt m Ψ (fun _ => lift b) (fun _ => lift b) χ d h t := by
  filter_upwards [hc (‖z‖+2*d) T d d hT hd hd] with h hflow t ht hmiss x y hx hy _
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hy
  have hU := lifted_subset b hu
  have hV := lifted_subset b hv
  have he : dist x z ≤ 2*d := (dist_triangle x u z).trans (by linarith [hb u hU])
  have hx' : ‖x‖ ≤ ‖z‖+2*d := by
    rw [dist_eq_norm] at he
    linarith [norm_sub_norm_le x z]
  have hp : d ≤ ‖x.2‖ := by
    have h₂ : dist x.2 z.2 ≤ 2*d := by
      rw [Prod.dist_eq] at he
      exact le_of_max_le_right he
    rw [dist_comm,dist_eq_norm] at h₂
    linarith [norm_sub_norm_le z.2 x.2]
  by_contra! hh
  apply hmiss
  refine ⟨_,trajectory_actual (hΦ x),u,hU,v,hV,?_,?_⟩
  · have hzero := (hΦ x).1
    dsimp only at hzero
    rw [hzero]
    linarith
  have hcl := hflow x hx' hp t ht
  rw [dist_comm] at hcl
  exact (dist_triangle _ (Ψ h t x) v).trans (by linarith [dist_triangle (Ψ h t x) y v])

theorem field_miss (calculusRules : Calculus) (hm : Smoothing m) (hu : LimitUniqueness m)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (ha : ContDiff ℝ 1 n) (hl : Approaches m n)
    (hT : 0 ≤ T) (hd : 0 < d) (hr : 3*d ≤ r) (hz : 4*d ≤ ‖z.2‖)
    (hb : Pure b) (hs : near b z d) (H : Profile χ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (-T) T,
      ¬ FlowNear n r t (tsupport (Function.uncurry b)) (tsupport (Function.uncurry b)) →
      ∀ x y, ‖fieldKernel m b b χ h t x y‖ ≤ C*h^N := by
  obtain ⟨Φ,hc,hΦ⟩ := common_actual ha hm hu hl hΨ
  let L := calculusRules.leg hm hu hΨ hc hb hb H hs hs hT hd
  obtain ⟨C,hC,hk⟩ := L.raw.pointwise hT hd N
  refine ⟨C,hC,?_⟩
  filter_upwards [hk,miss_separated hT hd hr hz hs hΦ hc m χ] with h hk' he t ht hn x y
  exact hk' t (abs_le.mpr ht) (he t (abs_le.mpr ht) hn) (x,y)

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

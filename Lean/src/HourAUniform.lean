import HourAFilter
import Helmholtz.P1S4MiddleError

/-!
The box radius is fixed before the bandwidth. The constant may depend
on the bandwidth, the three cut pairs and the time window, while the
threshold in h is independent of the test and the defect.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open Helmholtz.WFA3 (CutPair)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Kernel joint)
open Helmholtz.P1S4Integral (Field)
open scoped Real

variable {B Z : Set Phase} {R l T d r ε h C A S : ℝ}
    {m n : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {L J N : CutPair B R l}

set_option maxHeartbeats 800000 in
theorem outer_selected (L : CutPair B R l) (m : ℝ → Plane → ℝ) (hc : Profile χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h > 0, Joint (L.W m χ) h →
      ∀ T A : ℝ, D ≤ A → Selected T h A (outerLeg L m χ h) := by
  obtain ⟨D,hD,hb⟩ := physical_bound (m := m) L.ho L.hi hc
  refine ⟨D,hD.le,?_⟩
  intro h hh hj T A hA
  constructor
  · unfold Joint at hj
    have hswap : Continuous (fun p : ℝ × Plane × Plane => (-p.1,p.2.2,p.2.1)) :=
      continuous_fst.neg.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)
    have hcomp := Complex.continuous_conj.comp (hj.comp hswap)
    simpa only [joint,outerLeg,side,Function.comp_def] using! hcomp
  · intro t _ x y
    rw [outerLeg,side,RCLike.norm_conj,inv_pow]
    exact (hb h hh (-t) (y,x)).trans (mul_le_mul_of_nonneg_right hA (by positivity))

theorem center_selected (J : CutPair B R l) (m : ℝ → Plane → ℝ) (hc : Profile ϑ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h > 0, Joint (J.W m ϑ) h →
      ∀ T A : ℝ, D ≤ A → Selected T h A (centerLeg J m ϑ h) := by
  obtain ⟨D,hD,hb⟩ := physical_bound (m := m) J.ho J.hi hc
  refine ⟨D,hD.le,?_⟩
  intro h hh hj T A hA
  constructor
  · unfold Joint at hj
    have hswap : Continuous (fun p : ℝ × Plane × Plane => (p.1,p.2.2,p.2.1)) :=
      continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)
    have hcomp := Complex.continuous_conj.comp (hj.comp hswap)
    simpa only [joint,centerLeg,hub,Function.comp_def] using! hcomp
  · intro t _ x y
    rw [centerLeg,hub,RCLike.norm_conj,inv_pow]
    exact (hb h hh t (y,x)).trans (mul_le_mul_of_nonneg_right hA (by positivity))

structure ThreeBounds (T h A S : ℝ) (X J Y : Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Kernel) (q v : Field) : Prop where
  left : Selected T h A X
  center : Selected T h A J
  right : Selected T h A Y
  qtest : Test q
  vtest : Test v
  qmass : (∫ y, ‖q y‖) ≤ A*h⁻¹*A
  vmass : (∫ y, ‖v y‖) ≤ A*h⁻¹*S
  instantaneous : Instant T h A X J Y q v A S

def Uniform (u : Shape) (m n : ℝ → Plane → ℝ) (T ε : ℝ)
    (χ ϑ : ℝ → ℝ) (L J N : CutPair B R l) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ A : ℝ, D ≤ A → ∀ q v : Signal, ‖q‖ ≤ A → realTest v →
      ThreeBounds T h A (qNorm v)
        (outerLeg L m χ h) (centerLeg J m ϑ h) (outerLeg N n χ h)
        (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v)

set_option maxHeartbeats 1000000 in
theorem uniform_static (hc : Calculus) (a : Point → ℝ) (ha : ContDiff ℝ 1 a)
    (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hm : Smoothing m) (hn : Smoothing n)
    (hu : LimitUniqueness m) (hv : LimitUniqueness n)
    (hu' : Approaches m a) (hv' : Approaches n a) {Ψ Ξ : ℝ → Flow}
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (hΞ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (n h) z (fun t => Ξ h t z))
    (u : Shape) (R l : ℝ) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → 8*π*ε < r →
      ∀ {χ ϑ : ℝ → ℝ}, Profile χ → Profile ϑ →
      ∀ (L J N : CutPair B R l) (z : Phase), z ∈ Z →
      near L.incoming z r → near N.incoming z r →
      Uniform u m n T ε χ ϑ L J N := by
  obtain ⟨r,hr,H⟩ := instant_static hc a ha T hT hz hb he hm hn hu hv hu' hv' hΨ hΞ
    u.θ u.β u.θcompact u.βzero R l hl
  refine ⟨r,hr,?_⟩
  intro ε he₀ hε χ ϑ hχ hϑ L J N z hZ hL hN
  obtain ⟨C,hC,hbound⟩ := H ε he₀ hε hχ hϑ L J N z hZ hL hN
  obtain ⟨B₁,_,h₁⟩ := outer_selected L m hχ
  obtain ⟨B₂,_,h₂⟩ := center_selected J m hϑ
  obtain ⟨B₃,_,h₃⟩ := outer_selected N n hχ
  obtain ⟨G,D,_,_,hg⟩ := both hm hn u.θ u.β u.θcompact u.βzero he₀ zero_lt_one 0
  refine ⟨max C (max G (max B₁ (max B₂ B₃))),hC.trans (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,hbound,hg] with h hh H₀ H₁
  have hp : 0 < h := hh
  intro A hA q v hq hv
  simp only [max_le_iff] at hA
  obtain ⟨hac,hag,ha₁,ha₂,ha₃⟩ := hA
  have ha := hC.trans hac
  have hv' := qMass_norm v hv.1
  obtain ⟨hL,hJ,hN,h₀⟩ := H₀
  obtain ⟨hqt,hvt,he⟩ := h₀ q v
  obtain ⟨hqm,hvm⟩ := H₁ 1 le_rfl A D hag le_rfl q v
  refine ⟨h₁ h hp hL T A ha₁,h₂ h hp hJ T A ha₂,h₃ h hp hN T A ha₃,hqt,hvt,?_,?_,?_⟩
  · simpa only [pow_one] using hqm.physical.trans
      (mul_le_mul_of_nonneg_left hq (by positivity))
  · simpa only [pow_one] using hvm.physical.trans
      (mul_le_mul_of_nonneg_left hv' (by positivity))
  · intro x t ht w hw y hy
    exact (he x t ht w hw y hy).trans
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hac (by positivity)) hq
        (norm_nonneg _) (by positivity)) hv' (norm_nonneg _) (by positivity))

end Helmholtz.Nontrapping.ShellGain.Causal
end

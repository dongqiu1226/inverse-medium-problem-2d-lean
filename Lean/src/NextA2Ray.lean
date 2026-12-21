import NextA2RayCover
import NextA1Instant

/-! Proposition 4.1 at C¹,¹. Take the finite sum after the common
bound on all triples, before choosing any q,v or evaluating any
time. The outer symbols are independent apart from their shared
observation end. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set Filter Topology MeasureTheory Causal
open Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Motion fieldKernel)
open Helmholtz.P1S4Integral (term)
open scoped Real ComplexConjugate

variable {m n : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {B E J K F : Symbol}
    {Z : Set Phase} {z : Phase} {r h T ε : ℝ} {w : Fn}

def rayOuter (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (E B : Symbol) (h : ℝ) :=
  fun t => side (physical m E B χ) h (-t)

def rayCenter (m : ℝ → Plane → ℝ) (ϑ : ℝ → ℝ) (J K : Symbol) (h : ℝ) :=
  fun t => hub (physical m J K ϑ) h t

set_option maxHeartbeats 600000 in
theorem outer_cap (hm : Smoothing m) (hE : Pure E) (hB : Pure B) (H : Profile χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ T A : ℝ, D ≤ A →
      Selected T h A (rayOuter m χ E B h) := by
  obtain ⟨D,hD,hb⟩ := physical_bound (m:=m) hE hB H
  refine ⟨D,hD.le,?_⟩
  filter_upwards [self_mem_nhdsWithin,Late.mixed_joint hm hE hB H] with h hh hj T A ha
  have hp : 0 < h := hh
  constructor
  · have hcont := (hj.comp
      (show Continuous (fun p : ℝ × Plane × Plane => (-p.1,p.2.2,p.2.1)) by fun_prop)).star
    exact hcont
  intro t _ x y
  rw [rayOuter,side,RCLike.norm_conj,inv_pow]
  exact (hb h hp (-t) (y,x)).trans (mul_le_mul_of_nonneg_right ha (by positivity))

set_option maxHeartbeats 600000 in
theorem center_cap (hm : Smoothing m) (hJ : Pure J) (hK : Pure K) (H : Profile ϑ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ T A : ℝ, D ≤ A →
      Selected T h A (rayCenter m ϑ J K h) := by
  obtain ⟨D,hD,hb⟩ := physical_bound (m:=m) hJ hK H
  refine ⟨D,hD.le,?_⟩
  filter_upwards [self_mem_nhdsWithin,Late.mixed_joint hm hJ hK H] with h hh hj T A ha
  have hp : 0 < h := hh
  constructor
  · have hcont := (hj.comp
      (show Continuous (fun p : ℝ × Plane × Plane => (p.1,p.2.2,p.2.1)) by fun_prop)).star
    exact hcont
  intro t _ x y
  rw [rayCenter,hub,RCLike.norm_conj,inv_pow]
  exact (hb h hp t (y,x)).trans (mul_le_mul_of_nonneg_right ha (by positivity))

theorem ray_instant (hc : Calculus) (H : ChainReady w Z T r) (hT : 0 ≤ T)
    (M : Motion m) (N : Motion n)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w r ∧ C1Close (n h) w r)
    (u : Shape) (he : 0 < ε) (hε : 8*π*ε < r)
    (D : RayCover m χ E B r) (L : RayCover m ϑ J K r) (R : RayCover n χ F B r)
    (hz : z ∈ Z) (hb : near B z r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q v : Signal,
      Test (first m u.θ u.β ε h q) ∧ Test (divided m n u.θ u.β ε h v) ∧
      Instant T h C (rayOuter m χ E B h) (rayCenter m ϑ J K h) (rayOuter n χ F B h)
        (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v) ‖q‖ ‖v‖ := by
  let ι := R.Index × D.Index × L.Index
  let P : ι → Triplet m n Z r := RayCover.triples D L R hz hb
  obtain ⟨C,hC,hbound⟩ := instant_triplet hc H hT M N hclose u he hε P
  refine ⟨(Fintype.card ι:ℝ)*C,by positivity,?_⟩
  filter_upwards [hbound,RayCover.expanded D L R M.smooth N.smooth hz hb,
    first_test M.smooth u.θ u.β u.θcompact he,
    divided_test M.smooth N.smooth u.θ u.β u.θcompact he] with h hbound hsum hq hv q v
  refine ⟨hq q,hv v,?_⟩
  intro x t ht s hs y hy
  let τ : Times := ![t,s,y]
  have ht' : ∀ i, |τ i| ≤ T := by
    intro i
    fin_cases i
    · exact abs_le.mpr ht
    · exact abs_le.mpr hs.2
    · exact abs_le.mpr hy
  have hp : 0 ≤ τ 1 := (show 0 < s from hs.1).le
  change ‖term (side (physical m E B χ) h (-(τ 0)) x) (side (physical n F B χ) h (-(τ 2)) x)
    (hub (physical m J K ϑ) h (τ 1)) _ _‖ ≤ _
  rw [hsum x τ _ _ (hq q) (hv v)]
  refine (norm_sum_le _ _).trans ?_
  have hpoint (i : ι) := hbound i x τ ht' hp q v
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at htotal
  exact htotal.trans_eq (by ring)

theorem robust_uniform (hc : Calculus) (H : ChainReady w Z T r) (hT : 0 ≤ T)
    (M : Motion m) (N : Motion n)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w r ∧ C1Close (n h) w r)
    (u : Shape) (he : 0 < ε) (hε : 8*π*ε < r) (hχ : Profile χ) (hϑ : Profile ϑ)
    (hB : Pure B) (hE : Pure E) (hJ : Pure J) (hK : Pure K) (hF : Pure F)
    (hz : z ∈ Z) (hb : near B z r) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A ≥ P, ∀ q v : Signal, ‖q‖ ≤ A →
      realTest v → ThreeBounds T h A (qNorm v)
        (fun t x y => conj (fieldKernel m E B χ h (-t) y x))
        (fun t x y => conj (fieldKernel m J K ϑ h t y x))
        (fun t x y => conj (fieldKernel n F B χ h (-t) y x))
        (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v) := by
  obtain ⟨L⟩ := ray_cover m hE hB hχ H.pos
  obtain ⟨I⟩ := ray_cover m hJ hK hϑ H.pos
  obtain ⟨R⟩ := ray_cover n hF hB hχ H.pos
  obtain ⟨C,hC,hbound⟩ := ray_instant hc H hT M N hclose u he hε L I R hz hb
  obtain ⟨B₁,_,h₁⟩ := outer_cap M.smooth hE hB hχ
  obtain ⟨B₂,_,h₂⟩ := center_cap M.smooth hJ hK hϑ
  obtain ⟨B₃,_,h₃⟩ := outer_cap N.smooth hF hB hχ
  obtain ⟨G,D,_,_,hg⟩ := P1S4Budget.both M.smooth N.smooth u.θ u.β u.θcompact u.βzero
    he zero_lt_one 0
  refine ⟨max C (max G (max B₁ (max B₂ B₃))),hC.trans (le_max_left _ _),?_⟩
  filter_upwards [self_mem_nhdsWithin,hbound,hg,h₁,h₂,h₃] with h hh H₀ H₁ h₁ h₂ h₃
  have hp : 0 < h := hh
  intro A hA q v hq hv
  simp only [_root_.max_le_iff] at hA
  obtain ⟨hac,hag,ha₁,ha₂,ha₃⟩ := hA
  have ha := hC.trans hac
  have hv' := qMass_norm v hv.1
  obtain ⟨hqt,hvt,hi⟩ := H₀ q v
  obtain ⟨hqm,hvm⟩ := H₁ 1 le_rfl A D hag le_rfl q v
  refine ⟨h₁ T A ha₁,h₂ T A ha₂,h₃ T A ha₃,hqt,hvt,?_,?_,?_⟩
  · simpa only [pow_one] using hqm.physical.trans
      (mul_le_mul_of_nonneg_left hq (by positivity))
  · simpa only [pow_one] using hvm.physical.trans
      (mul_le_mul_of_nonneg_left hv' (by positivity))
  intro x t ht s hs y hy
  exact (hi x t ht s hs y hy).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hac (by positivity)) hq
      (norm_nonneg _) (by positivity)) hv' (norm_nonneg _) (by positivity))

end Helmholtz.Nontrapping.ShellGain.Early
end

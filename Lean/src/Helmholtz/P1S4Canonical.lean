import Helmholtz.P1S4UniqueRow
import Helmholtz.P1S4Integrated

/-! Lemma 4.4, C. Canonical normalized propagator, including
the spatially restricted input and either direction of time. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
open scoped Real ContDiff Classical
namespace Helmholtz.P1S4Actual

structure Pure (b : Symbol) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry b)
  compact : HasCompactSupport (Function.uncurry b)

def core (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) : Term := fun h =>
  if H : ∃ K : Single, ContinuousThree K ∧ Decodes b χ (resolvent (m h) h) h K
  then H.choose else 0

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol} {K : Term} {L : Plane → ℂ}

theorem family.canonical (hs : family m b χ K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), core m b χ h = K h := by
  filter_upwards [hs] with h hh
  have H : ∃ V : Single, ContinuousThree V ∧ Decodes b χ (resolvent (m h) h) h V :=
    ⟨K h,hh⟩
  rw [core,dif_pos H]
  exact H.choose_spec.2.unique hh.2 H.choose_spec.1 hh.1

theorem core_freezing (hm : Smoothing m) (H : Profile χ) (hb : Pure b) :
    family m b χ (core m b χ) ∧ bounded (core m b χ) ∧
      close (core m b χ) (principalRow m b χ) := by
  obtain ⟨K,hk,⟨A,hA,ha⟩,⟨B,hB,hb⟩⟩ := exists_family hm H hb.smooth hb.compact
  refine ⟨?_,⟨A,hA,?_⟩,⟨B,hB,?_⟩⟩
  · filter_upwards [hk,hk.canonical] with h hh he
    rwa [he]
  · filter_upwards [ha,hk.canonical] with h hh he
    rwa [he]
  filter_upwards [hb,hk.canonical] with h hh he
  rwa [he]

theorem family.support (hs : family m b χ K) (hb : Pure b) (hl : HasCompactSupport L)
    (σ : ℝ → ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), SupportedAt (twist σ L K) h := by
  filter_upwards [hs] with h hh
  refine ⟨_,(hb.compact.isCompact.image continuous_fst).prod hl.isCompact,?_⟩
  rintro ⟨p,y⟩ hn t
  change K h p y (σ t) * L y = 0
  by_cases hp : p ∈ Prod.fst '' tsupport (Function.uncurry b)
  · have hy : L y = 0 := by
      by_contra hne
      exact hn ⟨hp,subset_tsupport L hne⟩
    rw [hy,mul_zero]
  rw [hh.2.support hh.1 hp,zero_mul]

#print axioms family.canonical
#print axioms core_freezing
#print axioms family.support
end Helmholtz.P1S4Actual
end

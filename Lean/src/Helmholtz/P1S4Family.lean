import Helmholtz.P1S4FreezeJoin
import Helmholtz.P1S4Propagation

/-! Lemma 4.4, C. Fix a single family of physical kernels for
all small h. Restrict the input and allow either sign of the clock. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile Helmholtz.P1S4Wave
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
open scoped Real ContDiff
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b : Symbol}
variable {L : Plane → ℂ} {K V : Term} {σ : ℝ → ℝ}

def family (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (K : Term) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (K h) ∧
    Decodes b χ (resolvent (m h) h) h (K h)

def principalRow (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) : Term :=
  fun h p y t => lead b χ (m h p) p (h⁻¹ • (p-y)) t

def twist (σ : ℝ → ℝ) (L : Plane → ℂ) (K : Term) : Term :=
  fun h p y t => K h p y (σ t) * L y

theorem exists_family (hs : Smoothing m) (H : Profile χ)
    (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hk : HasCompactSupport (Function.uncurry b)) :
    ∃ K : Term, family m b χ K ∧ bounded K ∧ close K (principalRow m b χ) := by
  obtain ⟨U,Z,hU,hZ,h₁⟩ := one hs H hb hk
  obtain ⟨K,h₂⟩ := P1S4Resolvent.select h₁
  exact ⟨K,h₂.mono fun _ h => ⟨h.1,h.2.1⟩,⟨U,hU,h₂.mono fun _ h => h.2.2.1⟩,
    ⟨Z,hZ,h₂.mono fun _ h => h.2.2.2⟩⟩

theorem twist_bound (hb : bounded K) (hL : Continuous L) (hk : HasCompactSupport L)
    (σ : ℝ → ℝ) : bounded (twist σ L K) := by
  obtain ⟨U,hU,hu⟩ := hb
  obtain ⟨D,hD,hd⟩ := bounded_cutoff hk hL
  refine ⟨U*D,mul_pos hU hD,?_⟩
  filter_upwards [hu] with h hh p y t
  rw [twist,norm_mul]
  exact mul_le_mul (hh _ _ _) (hd _) (norm_nonneg _) hU.le

theorem twist_close (hb : close K V) (hL : Continuous L) (hk : HasCompactSupport L)
    (hσ : ∀ t, ‖σ t‖ = ‖t‖) : close (twist σ L K) (twist σ L V) := by
  obtain ⟨Z,hZ,hz⟩ := hb
  obtain ⟨D,hD,hd⟩ := bounded_cutoff hk hL
  refine ⟨Z*D,mul_pos hZ hD,?_⟩
  filter_upwards [hz] with h hh p y t
  rw [twist,twist,← sub_mul,norm_mul]
  have ha := hh p y (σ t)
  rw [hσ] at ha
  exact (mul_le_mul ha (hd _) (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq
    (by ring)

theorem family.continuous (hs : family m b χ K) (hl : Continuous L)
    (hσ : Continuous σ) : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (twist σ L K h) := by
  filter_upwards [hs] with h hh
  have hc := hh.1
  unfold ContinuousThree at *
  exact (hc.comp (show Continuous (fun z : Pair × ℝ => (z.1,σ z.2)) by fun_prop)).mul
    (hl.comp (continuous_snd.comp continuous_fst))

#print axioms exists_family
#print axioms twist_bound
#print axioms twist_close
#print axioms family.continuous
end Helmholtz.P1S4Actual
end

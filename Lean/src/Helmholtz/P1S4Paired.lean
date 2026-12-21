import Helmholtz.P1S4FixedRow

/-! Lemma 4.4, C. Input and output compact momentum cutoffs.
The paired row is the continuous kernel of the actual operator
with an adjoint cutoff on the right, normalized by h². -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile Helmholtz.P1S4Evolution
open Helmholtz.P1S4Calculus Helmholtz.P1ShortJoin
open scoped Real InnerProduct
namespace Helmholtz.P1S4Actual

def paired (m : ℝ → Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ) (σ : ℝ → ℝ) : Term :=
  fun h p y t => (h:ℂ)^2 * inner ℂ (fixedRow b h p)
    (operator m χ h (h*tau (σ t)) (fixedRow d h y))

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d : Symbol} {σ : ℝ → ℝ} {h : ℝ}

theorem paired_represents (hb : Pure b) (hd : Pure d) (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (σ : ℝ → ℝ) (t : ℝ) :
    Represents (fixedOp b h ∘L operator m χ h (h*tau (σ t)) ∘L (fixedOp d h)†)
      (fun z => ↑((h⁻¹:ℝ)^2) * paired m b d χ σ h z.1 z.2 t) := by
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have he (v : ℂ) : ↑((h⁻¹:ℝ)^2) * ((h:ℂ)^2 * v) = v := by
    rw [Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,inv_mul_cancel_left₀ (by positivity)]
  simp only [paired,he]
  exact P1S4Embed.actual (hb.realizes hh) (hd.realizes hh) _

theorem paired_integral (hm : Smoothing m) (H : Profile χ) (hb : Pure b) (d : Symbol)
    (σ : ℝ → ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p y t,
      paired m b d χ σ h p y t = ∫ z, core m b χ h p z (σ t) * fixedRow d h y z := by
  filter_upwards [self_mem_nhdsWithin,(core_freezing hm H hb).1] with h hh hk p y t
  rw [(hk.2 p (σ t) _).2,paired,hb.pairs hh]
  rfl

theorem paired_cont (hm : Smoothing m) (H : Profile χ) (hb : Pure b) (hd : Pure d)
    (hσ : Continuous σ) : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (paired m b d χ σ h) := by
  obtain ⟨q,g,hg⟩ := H.clock
  filter_upwards [self_mem_nhdsWithin,resolves hm] with h hh hj
  have h₁ := (hb.realizes hh).smooth.continuous
  have h₂ := (hd.realizes hh).smooth.continuous
  let J := P1S4Resolvent.resolvent (m h) h
  have ht (s : ℝ) : operator m χ h (h*tau s) =
      J * (wave (P1S4Evolution.smooth J q) (-(tau s)) * P1S4Evolution.smooth J g) := by
    unfold J
    rw [← hg.factor hj.2 hh,neg_mul_neg]
    rfl
  have hu : Continuous (fun t => operator m χ h (h*tau (σ t))) := by
    simp_rw [ht]
    have hw := wave_continuous (P1S4Evolution.smooth J q)
    unfold tau
    fun_prop
  unfold ContinuousThree paired
  exact continuous_const.mul ((h₁.comp (continuous_fst.comp continuous_fst)).inner (𝕜:=ℂ)
    ((hu.comp continuous_snd).clm_apply (h₂.comp (continuous_snd.comp continuous_fst))))

theorem paired_support (hb : Pure b) (hd : Pure d)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (σ : ℝ → ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), SupportedAt (paired m b d χ σ) h := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine ⟨_,(hb.compact_row hh).isCompact.prod (hd.compact_row hh).isCompact,?_⟩
  rintro ⟨p,y⟩ hn t
  by_cases hp : fixedRow b h p = 0
  · simp [paired,hp]
  have hy : fixedRow d h y = 0 := by
    by_contra he
    exact hn ⟨subset_tsupport _ hp,subset_tsupport _ he⟩
  simp [paired,hy]

#print axioms paired_represents
#print axioms paired_integral
#print axioms paired_cont
#print axioms paired_support
end Helmholtz.P1S4Actual
end

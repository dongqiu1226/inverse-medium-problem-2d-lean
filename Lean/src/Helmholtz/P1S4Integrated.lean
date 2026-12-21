import Helmholtz.P1S4IntegralOp
import Helmholtz.P1S4Parametric

/-! Lemma 4.4, C. The compact time integral determines a unique
operator at every good h. Only compactness at fixed h is needed
to construct the action, separately from uniform norm estimates. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1ShortJoin
open Helmholtz.P1S4Short Helmholtz.P1S4Representation
open scoped Real Classical
namespace Helmholtz.P1S4Actual

variable {u v : Term} {ω : ℝ → ℂ} {h : ℝ}

def integralOp (D : Term) (h : ℝ) : Op :=
  if H : ∃ A, All A (integrated D h) then H.choose else 0

theorem All.unique {A B : Op} {K : Pair → ℂ} (ha : All A K) (hb : All B K) :
    A = B := by
  ext f : 1
  apply Lp.ext
  filter_upwards [ha f,hb f] with p hp hq
  exact hp.2.trans hq.2.symm

theorem continuous_cut (hu : ContinuousThree (u h)) (hv : ContinuousThree (v h))
    (hc : Continuous ω) : ContinuousThree (cut ω u v h) := by
  unfold ContinuousThree cut
  exact (hc.comp (continuous_const.mul continuous_snd)).mul (hu.mul hv)

theorem time_cut (hu : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (u h))
    (hv : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (v h))
    (hc : Continuous ω) : time_measurable (cut ω u v) := by
  filter_upwards [hu,hv] with h hh he p y
  have h₁ := continuous_cut hh he hc
  exact (h₁.comp (show Continuous (fun t : ℝ => ((p,y),t)) by fun_prop)).measurable

theorem integrated_cont (hh : 0 < h) (hu : ContinuousThree (u h))
    (hv : ContinuousThree (v h)) (hc : Continuous ω) (hs : HasCompactSupport ω) :
    Continuous (integrated (cut ω u v) h) := by
  let G := fun (p : Pair) (t : ℝ) => cut ω u v h p.1 p.2 t
  have hg : Continuous (Function.uncurry G) := continuous_cut hu hv hc
  let S := (fun t => h⁻¹*t) '' tsupport ω
  have hk : IsCompact S := hs.isCompact.image (continuous_const.mul continuous_id)
  have he (p) (t) (ht : t ∉ S) : G p t = 0 := by
    have hz : ω (h*t) = 0 := by
      by_contra hn
      exact ht ⟨h*t,subset_tsupport _ hn,inv_mul_cancel_left₀ hh.ne' _⟩
    simp [G,cut,hz]
  exact continuous_const.mul (continuous_integral hg hk he)

def SupportedAt (u : Term) (h : ℝ) : Prop :=
  ∃ S : Set Pair, IsCompact S ∧ ∀ p ∉ S, ∀ t, u h p.1 p.2 t = 0

theorem integral_action (hh : 0 < h) (hu : ContinuousThree (u h))
    (hv : ContinuousThree (v h)) (hc : Continuous ω) (hs : HasCompactSupport ω)
    (hsu : SupportedAt u h) :
    All (integralOp (cut ω u v) h) (integrated (cut ω u v) h) := by
  obtain ⟨S,hS,hzero⟩ := hsu
  have hk : HasCompactSupport (integrated (cut ω u v) h) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro p hp
    by_contra hn
    exact hp (by simp [integrated,cut,hzero p hn])
  have hA := exists_op (integrated_cont hh hu hv hc hs) hk
  rw [integralOp,dif_pos hA]
  exact hA.choose_spec

theorem represents_cut (hu : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (u h))
    (hv : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousThree (v h))
    (hc : Continuous ω) (hs : HasCompactSupport ω)
    (hsu : ∀ᶠ h in 𝓝[>] (0:ℝ), SupportedAt u h) :
    represented (cut ω u v) (integralOp (cut ω u v)) := by
  filter_upwards [self_mem_nhdsWithin,hu,hv,hsu] with h hh h₁ h₂ h₃
  exact ⟨(integrated_cont hh h₁ h₂ hc hs).measurable,
    (integral_action hh h₁ h₂ hc hs h₃).represents⟩

#print axioms All.unique
#print axioms continuous_cut
#print axioms time_cut
#print axioms integrated_cont
#print axioms integral_action
#print axioms represents_cut
end Helmholtz.P1S4Actual
end

import WFA3CommonWindow
import HourGramFields

/-!
Select the time window *before* the finite patches and the trajectory.
In the proof of P1S4Avoid the compact support radius of the second
symbol can be taken to be the prescribed R. At that radius the Taylor
bound follows from the common coefficient and derivative bounds.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Energy (cost quadratic Controlled)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Short (bounded cut bounded_cutoff)
open Helmholtz.P1ShortJoin (Term rapid)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Motion)
open Helmholtz.WFA3 (LocalShort)

def duration (c u J r R e : ℝ) :=
  let A := cost c u J R + 1
  min (1/A) (((2*r/u)*e)/(4*A))

def Range (m : ℝ → Plane → ℝ) (c u J : ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, m h x ∈ Icc c u ∧ ‖fderiv ℝ (m h) x‖ ≤ J

variable {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d : Symbol}
    {c u J r R e ε T : ℝ}

theorem duration_pos (hc : 0 < c) (hu : 0 < u) (hJ : 0 < J)
    (hr : 0 < r) (hR : 0 < R) (he : 0 < e) : 0 < duration c u J r R e := by
  unfold duration cost
  dsimp
  positivity

theorem Range.control (hm : Range m c u J) (hs : Smoothing m)
    (hc : 0 < c) (hJ : 0 < J) (R : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Controlled (m h) R (cost c u J R+1) := by
  obtain ⟨_,_,_,_,he⟩ := hs.1
  filter_upwards [hm,he] with h hv he z hz w hw t
  exact (quadratic (he.1.differentiable (by simp)) hc (fun x => (hv x).1.1)
    (fun x => (hv x).1.2) hJ (fun x => (hv x).2) hz hw t).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem uniform_miss (hm : Smoothing m) (hn : Smoothing n)
    (hc : 0 < c) (hu : 0 < u) (hJ : 0 < J)
    (hm' : Range m c u J) (hn' : Range n c u J)
    (hw : Cutoffs b d χ r R e) (hd : ∀ x η, d x η ≠ 0 → ‖η‖ ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, |t| ≤ duration c u J r R e →
      0 < distance x y t → Miss (m h) b ε x y t ∨ Miss (n h) d ε x y (-t) := by
  let A := cost c u J R + 1
  let M := 2*R/c
  let γ := (2*r/u)*e
  have hr := hw.lower
  have he := hw.angle
  have hR := hw.radius
  have hA : 0 < A := by unfold A cost;positivity
  have hM : 0 < M := by unfold M;positivity
  have hg : 0 < γ := by unfold γ;positivity
  let ε := min (1/4:ℝ) (γ/(16*(2+M)))
  refine ⟨ε,by unfold ε;positivity,?_⟩
  filter_upwards [hm',hn',hm'.control hm hc hJ R,hn'.control hn hc hJ R]
    with h hl hk hp hq x y t ht hL
  change |t| ≤ min (1/A) (γ/(4*A)) at ht
  refine excludes hw hc (hl x).1 (hk x).1 hp hq hd hL ?_ ?_ ?_ ?_
  · rw [mul_comm]
    exact (le_div_iff₀ hA).mp (ht.trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*A)).mp (ht.trans (min_le_right _ _))
  · linarith [show ε ≤ 1/4 from min_le_left _ _]
  have hv := (le_div_iff₀ (by positivity : 0 < 16*(2+M))).mp
    (show ε ≤ γ/(16*(2+M)) from min_le_right _ _)
  change 8 * (2+M) * ε < γ
  linarith

/- This is the estimate of P1S4GainProduct with the duration and miss
radius exposed. The constants may depend on the right factors. -/
theorem product_at (hT : 0 < T) (he : 0 < ε)
    (ha : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, |t| ≤ T →
      0 < distance x y t → Miss (m h) b ε x y t ∨ Miss (n h) d ε x y (-t)) :
    ∀ U V : Term, Clamp U → bounded U → bounded V →
    Gain m b U → Gain n d V → ∀ «ω» : ℝ → ℂ, Continuous «ω» → HasCompactSupport «ω» →
    (∀ s, «ω» s ≠ 0 → |s| ≤ T/(2*π)) → rapid (cut «ω» U (reverseTime V)) := by
  intro U V hu hU hV h₁ h₂ «ω» hω hk hs N
  obtain ⟨D,hD,hd⟩ := hu
  obtain ⟨A,hA,hu⟩ := hU
  obtain ⟨B,hB,hv⟩ := hV
  obtain ⟨P,hP,hp⟩ := h₁ (T+D) (by positivity) ε he N
  obtain ⟨Q,hQ,hq⟩ := h₂ (T+D) (by positivity) ε he N
  obtain ⟨W,hW,hΩ⟩ := bounded_cutoff hk hω
  refine ⟨W*max (P*B) (Q*A),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hd,hu,hv,hp,hq] with h hh h₃ h₄ h₅ h₆ h₇ h₈ x y t
  apply restore hh
  by_cases ho : «ω» (h*t) = 0
  · rw [cut,ho,zero_mul,norm_zero,mul_zero]
    positivity
  by_cases hz : U h x y t = 0
  · rw [cut,hz,zero_mul,mul_zero,norm_zero,mul_zero]
    positivity
  have ht : |h*tau t| ≤ T := by
    rw [show h*tau t = h*t*(2*π) by unfold tau; ring,abs_mul,abs_of_pos
      (by positivity : 0 < 2*π)]
    exact (le_div_iff₀ (by positivity : 0 < 2*π)).mp (hs _ ho)
  have hL : distance x y (h*tau t) ≤ T+D := add_le_add ht (h₄ _ _ _ hz)
  have H : Miss (m h) b ε x y (h*tau t) ∨ Miss (n h) d ε x y (-(h*tau t)) := by
    rcases lt_or_ge 0 (distance x y (h*tau t)) with hl|hl
    · exact h₃ _ _ _ ht hl
    left
    intro ξ hξ w htraj
    exact (mul_nonpos_of_nonneg_of_nonpos he.le hl).trans (norm_nonneg _)
  have hp' := weight_pos hh x y (h*tau t)
  rw [cut,reverseTime,norm_mul,norm_mul,mul_left_comm]
  apply mul_le_mul (hΩ (h*t)) _ (by positivity) hW.le
  rcases H with hm'|hn'
  · rw [← mul_assoc]
    exact (mul_le_mul (h₇ _ _ _ hL hm') (h₆ _ _ _) (norm_nonneg _) hP.le).trans (le_max_left _ _)
  have hL' : distance x y (h*tau (-t)) ≤ T+D := by
    simpa only [tau_neg,mul_neg,distance,abs_neg] using hL
  have h₉ := h₈ x y (-t) hL' (by rwa [tau_neg,mul_neg])
  rw [tau_neg,mul_neg,weight_neg] at h₉
  rw [mul_comm ‖U h x y t‖,← mul_assoc]
  exact (mul_le_mul h₉ (h₅ _ _ _) (norm_nonneg _) hQ.le).trans (le_max_right _ _)


theorem uniform_local (rules : Calculus) (M : Motion m) (N : Motion n)
    (hc : 0 < c) (hu : 0 < u) (hJ : 0 < J)
    (hm : Range m c u J) (hn : Range n c u J)
    (H : Profile χ) (hw : Cutoffs b d χ r R e)
    (hd : ∀ x η, d x η ≠ 0 → ‖η‖ ≤ R) :
    LocalShort m n χ b d (duration c u J r R e / (2*π)) := by
  have hb : Pure b := ⟨hw.bSmooth,hw.bCompact⟩
  have hd' : Pure d := ⟨hw.dSmooth,hw.dCompact⟩
  obtain ⟨ε,hε,ha⟩ := uniform_miss M.smooth N.smooth hc hu hJ hm hn hw hd
  have hk := product_at (duration_pos hc hu hJ hw.lower hw.radius hw.angle) hε ha
  have h₁ := rules.gain M.smooth M.unique M.solves hb H
  have h₂ := rules.gain N.smooth N.unique N.solves hd' H
  intro e f he hf L hl hlk «ω» hω hωk hzero ht
  refine short_actual M.smooth N.smooth hw H.positive he hf hl hlk hω hωk hzero ?_ ?_
  · exact hk _ _ (paired_clamp m χ hb he) (paired_bound m hb he H) (paired_bound n hd' hf H)
      (h₁.paired M.smooth hb he H) (h₂.paired N.smooth hd' hf H) «ω» hω.continuous hωk ht
  exact hk _ _ (twist_clamp M.smooth H hb hlk)
    (twist_bound (core_freezing M.smooth H hb).2.1 hl hlk id)
    (twist_bound (core_freezing N.smooth H hd').2.1 hl hlk id)
    (h₁.twist hl hlk) (h₂.twist hl hlk) «ω» hω.continuous hωk ht

end Helmholtz.Nontrapping.ShellGain.Early
end

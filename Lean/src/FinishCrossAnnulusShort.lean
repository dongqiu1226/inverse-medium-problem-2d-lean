import FinishCrossAnnulusCaps

/-! §4.8 (C). Exact identification of the short row on the support
of the input plateau.  Apply Decodes to an actual truncated L² test,
insert an enlarged spectral profile, and recover equality at every
point by uniqueness of the continuous representative. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Real InnerProduct
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair State Smoothing)
open Helmholtz.P1S4Actual
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Main.Evaluation (Budget source evaluation Interior source_budget)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_mult bump)
open Helmholtz.P1S4Resolvent (resolvent operator)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 2400000

variable {m n : ℝ → Plane → ℝ} {χ η a : ℝ → ℝ} {l : Plane → ℝ}
    {h T L : ℝ} {B : Symbol} {j : ℕ}

private theorem row_eq (H : Profile χ) (G : Profile η)
    (he : ∀ s ∈ tsupport χ, η s = 1) (hb : Pure B) (hh : 0 < h)
    (hc : ContinuousThree (core m B χ h))
    (hd : Decodes B χ (Helmholtz.P1S4Resolvent.resolvent (m h) h) h (core m B χ h))
    (hv : Budget (Helmholtz.Main.Evaluation.source m η 2 h) j h L) (t : ℝ) (x y : Plane) :
    core m B χ h x y t * (cutoff 0 2 y:ℂ) =
      (h:ℂ)^2 * mixed B h (operator m χ h (h*tau t)) (Helmholtz.Main.Evaluation.source m η 2 h) (x,y) := by
  let V := operator m χ h (h*tau t)
  let F := Helmholtz.Main.Evaluation.source m η 2 h
  let R := fixedRow B h
  let u := core m B χ h
  let β := cutoff 0 2
  let k := P1S4Embed.kernel V R (evaluation F)
  have hF : P1S4Embed.Realization F (evaluation F) := ⟨hv.1,hv.2.1⟩
  have hk : Continuous (fun y => k (x,y)) :=
    (P1S4Embed.smooth_kernel (hb.realizes hh) hF V).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hr := (by norm_num : (0:ℝ)<2)
  have hβ : Continuous β := by
    rw [show β = cutoff 0 2 from rfl,cutoff,dif_pos hr]
    exact (Helmholtz.P1S4Local.bump hr 0).continuous
  have hbv : F * V† = truncate 0 2 * V† := by
    unfold F Helmholtz.Main.Evaluation.source V Helmholtz.P1S4Resolvent.operator
    rw [P1S4Actual.adjoint,mul_assoc,WFA0.band H G he]
  apply sub_eq_zero.mp
  apply test_zero (f:=fun z => u x z t*(β z:ℂ) - (h:ℂ)^2*k (x,z))
    (((hc.row x t).mul (Complex.continuous_ofReal.comp hβ)).sub (continuous_const.mul hk))
  intro f
  let g := truncate 0 2 f
  have ht := hd x t g
  have ht' : (fun z => u x z t*g z) =ᵐ[volume] fun z => u x z t*(β z:ℂ)*f z := by
    filter_upwards [cutoff_mult hr 0 f] with z hz
    change u x z t * truncate 0 2 f z = _
    rw [hz,mul_assoc]
  have hi : Integrable (fun z => u x z t*(β z:ℂ)*f z) := ht.1.congr ht'
  have hq := P1S4Embed.integrand hF V R x f
  have hj : Integrable (fun z => k (x,z)*f z) :=
    (L2.integrable_inner (𝕜:=ℂ) (F ((V†) (R x))) f).congr hq
  have hf : (∫ z, k (x,z)*f z) = inner ℂ (R x) (V g) := by
    rw [← integral_congr_ae hq,← L2.inner_def]
    change inner ℂ ((F * V†) (R x)) f = _
    rw [hbv]
    change inner ℂ (truncate 0 2 ((V†) (R x))) f = _
    rw [← adjoint_inner_right (truncate 0 2),(cutoff_mult hr 0).selfAdjoint,
      adjoint_inner_left]
  have he' : (∫ z, u x z t*(β z:ℂ)*f z) = (h:ℂ)^2 * inner ℂ (R x) (V g) := by
    rw [← integral_congr_ae ht',ht.2]
    exact congrArg ((h:ℂ)^2 * ·) (hb.pairs hh x (V g)).symm
  simp only [sub_mul,mul_assoc ((h:ℂ)^2)]
  refine ⟨hi.sub (hj.const_mul _),?_⟩
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,he',hf,sub_self]

def shortRow (m : ℝ → Plane → ℝ) (B : Symbol) (χ : ℝ → ℝ)
    (l : Plane → ℝ) (h t : ℝ) (p : Helmholtz.Interfaces.Pair) :=
  core m B χ h p.1 p.2 t * (l p.2:ℂ)

theorem short_jets (e : Interior) (hm : Smoothing m) (H : Profile χ)
    (hb : Pure B) (hl : plateau l (21/16) (23/16)) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ p, Continuous (fun t => shortRow m B χ l h t p)) ∧
      ∀ t, Cap j (C*(h^(j+2))⁻¹) (shortRow m B χ l h t) := by
  obtain ⟨η,G,he⟩ := H.enlarge
  obtain ⟨X,hX,hx⟩ := output_budget hb j
  obtain ⟨Y,hY,hy⟩ := source_budget e (show (0:ℝ)<2 by norm_num) hm G j
  obtain ⟨Z,hZ,hz⟩ := mask_cap hl j
  obtain ⟨A,hA,ha⟩ := P1S4Calculus.norm_bound H.smooth.continuous H.compact
  refine ⟨2^j*(Z*(A*(2^j*(X*Y)))),by positivity,?_⟩
  filter_upwards [hx,hy,(core_freezing hm H hb).1,small_schur] with h h₁ h₂ h₃ h₄
  have hp := h₄.1
  constructor
  · intro p
    have hc : Continuous (fun t => core m B χ h p.1 p.2 t) :=
      h₃.1.comp (show Continuous (fun t : ℝ => (p,t)) by fun_prop)
    exact hc.mul continuous_const
  intro t
  have eq : shortRow m B χ l h t =
      fun p => maskInput l p * ((h:ℂ)^2 *
        mixed B h (operator m χ h (h*tau t)) (Helmholtz.Main.Evaluation.source m η 2 h) p) := by
    funext p
    rw [shortRow,maskInput,← row_eq H G he hb hp h₃.1 h₃.2 h₂ t p.1 p.2]
    by_cases hs : 2 < ‖p.2‖
    · rw [mask_zero hl _ hs.le,Complex.ofReal_zero,mul_zero,zero_mul]
    rw [cutoff_one (by norm_num : (0:ℝ)<2) (by rw [dist_zero_right];exact le_of_not_gt hs)]
    simp [mul_comm]
  have hV : ‖operator m χ h (h*tau t)‖ ≤ A := ha _ _ _
  have hsmall : ‖(h:ℂ)^2‖ ≤ 1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact pow_le_one₀ hp.le h₄.2.1
  rw [eq]
  have cap := hz.mul ((mixed_cap hp h₄.2.1 hb hX hY h₁ h₂ hV).scale hsmall)
  convert cap using 1
  ring

#print axioms short_jets
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end

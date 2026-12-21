import NextA2Cover
import NextA1Quantize

/-! The only dependence of the inverse operator on the coefficient
pair is evaluation of a single compact template. Uniform estimates
survive a later increase of the common Schur constant. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory LongChain EscapeGraph
open Helmholtz.P1S4Joint (Parameters)
open Helmholtz.ShortSymbol (Symbol principal)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau)
open scoped ContDiff

variable {l u L s c δ C h : ℝ} {m n : Plane → ℝ} {N : ℕ}
  {B : Fin N → Symbol} {χ : ℝ → ℝ} {θ : Plane → ℝ} {φ : Plane → ℂ}

def EligiblePair (m n : Plane → ℝ) (l u L δ : ℝ) :=
  Media m n l u L ∧ ∀ x, |m x-n x| ≤ δ

def outputKernel (B : Fin N → Symbol) (χ : ℝ → ℝ)
    (m n : Plane → ℝ) (h : ℝ) (x y : Plane) :=
  ∑ j, Early.symbolKernel (principal m n (B j) (B j) χ) h x y

theorem outputKernel_eq (hl : 0 < l) (hu : l ≤ u) (hw : Windows B B χ)
    (hv : Values m n l u) (hh : 0 < h) :
    outputKernel B χ m n h = fun x y => quantize (sumSymbol m n B B χ) h x (x-y) := by
  funext x y
  let f := fun j ξ => (principal m n (B j) (B j) χ x ξ:ℂ)
  have hi (j : Fin N) : Integrable (fun p => posPhase (x-y) p * f j (scaled h p)) := by
    obtain ⟨_,_,_,hj⟩ := hw j
    obtain ⟨hs,hk⟩ := principal_slice hl hu hj hv x
    have hf : Continuous (f j) := Complex.continuous_ofReal.comp hs.continuous
    have hf' : HasCompactSupport (f j) := hk.comp_left Complex.ofReal_zero
    exact ((phase_cont _).mul (hf.comp (show Continuous (scaled h) from
      by unfold scaled; fun_prop))).integrable_of_hasCompactSupport
        (phase_compact (scaled_compact hf' hh) _)
  change (∑ j, ∫ p, posPhase (x-y) p * f j (scaled h p)) =
    ∫ p, posPhase (x-y) p * (massSymbol m n B B χ x (scaled h p):ℂ)
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with p
  rw [massSymbol,Complex.ofReal_sum,Finset.mul_sum] <;> rfl

def leftKernel (F : Parameters × Plane → ℂ) (m n : Plane → ℝ) (h : ℝ) (x y : Plane) :=
  quantize (Template.fiber F ∘ sampleAt m n) h x (x-y)

structure BoundsAt (F : Parameters × Plane → ℂ) (B : Fin N → Symbol) (χ : ℝ → ℝ)
    (φ : Plane → ℂ) (l u L δ b : ℝ) : Prop where
  inv : ∀ {m n : Plane → ℝ}, EligiblePair m n l u L δ → ∀ {h : ℝ}, 0 < h →
    LeftControl (quantize (Template.fiber F ∘ sampleAt m n) h) h b
  main : ∀ {m n : Plane → ℝ}, EligiblePair m n l u L δ → ∀ {h : ℝ}, 0 < h →
    LeftControl (quantize (sumSymbol m n B B χ) h) h b
  weight : ∀ {m n : Plane → ℝ}, EligiblePair m n l u L δ → WeightControl (inputWeight m n) b
  out : ∀ {h : ℝ}, 0 < h → ∀ z, ‖physical target h z‖ ≤ base h b z
  pad : ∀ {h : ℝ}, 0 < h → ∀ z, ‖physical φ h z‖ ≤ base h b z

theorem common_bounds {F : Parameters × Plane → ℂ} (hf : Template F)
    (hl : 0 < l) (hu : l ≤ u) (hL : 1 ≤ L) (hw : Windows B B χ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (δ : ℝ) :
    ∃ b : ℝ, 0 < b ∧ BoundsAt F B χ φ l u L δ b := by
  have hL' := zero_le_one.trans hL
  obtain ⟨ρ,hr⟩ := range_cut hl hu
  obtain ⟨a,ha,ha'⟩ := hf.sampled hL'
  obtain ⟨b,hb,hb'⟩ := (sum_template hr hw).sampled hL'
  obtain ⟨w,hw₀,hw'⟩ := weight_control hl hu hL
  obtain ⟨t,ht,ht'⟩ := kernel_control target_smooth target_compact
  obtain ⟨p,hp,hp'⟩ := kernel_control hφ hk
  let d := a+b+w+t+p
  refine ⟨d,by unfold d; positivity,?_,?_,?_,?_,?_⟩
  · intro m n hm h hh
    exact (ha' (hm.1.sample hL) hh).mono (by unfold d; linarith)
  · intro m n hm h hh
    rw [← sum_at hr hm.1.toValues]
    exact (hb' (hm.1.sample hL) hh).mono (by unfold d; linarith)
  · intro m n hm
    exact (hw' hm.1).mono (by unfold d; linarith)
  · intro h hh z
    exact (ht' hh z).trans (base_mono h (by unfold d; linarith) z)
  intro h hh z
  exact (hp' hh z).trans (base_mono h (by unfold d; linarith) z)

variable {F : Parameters × Plane → ℂ} {b R : ℝ}

def profiles (H : BoundsAt F B χ φ l u L δ b) (hm : EligiblePair m n l u L δ)
    (hh : 0 < h) (hu : h ≤ 1) (hb : 0 ≤ b) (ht : Tails R) (hc : b*R ≤ C)
    (hbc : b ≤ C) : Profiles (commonEnvelope hh hu hb ht hc) := by
  have hw := (H.weight hm).mono hbc
  refine ⟨quantize (Template.fiber F ∘ sampleAt m n) h,
    quantize (sumSymbol m n B B χ) h,castReal (inputWeight m n),
    (H.inv hm hh).1,(H.main hm hh).1,Complex.continuous_ofReal.comp hw.1,
    (H.inv hm hh).2.1,(H.main hm hh).2.1,?_,(H.main hm hh).2.2,?_⟩
  · intro x
    rw [castReal,Complex.norm_real,Real.norm_eq_abs]
    exact hw.2.1 x
  intro x y
  rw [castReal,castReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hw.2.2 x y

theorem choose_inverse (H : BoundsAt F B χ φ l u L δ b) (hb : 0 < b)
    (hr : 0 < R) (ht : Tails R) :
    ∃ V : (Plane → ℝ) → (Plane → ℝ) → ℝ → Op, ∀ {m n}, EligiblePair m n l u L δ →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → integralRep (V m n h) (leftKernel F m n h) := by
  classical
  have ex (m n : Plane → ℝ) (h : ℝ) :
      ∃ D : Op, EligiblePair m n l u L δ → 0 < h → h ≤ 1 →
        integralRep D (leftKernel F m n h) := by
    by_cases good : EligiblePair m n l u L δ ∧ 0 < h ∧ h ≤ 1
    · obtain ⟨hm,hh,hu⟩ := good
      have hc := H.inv hm hh
      let E := commonEnvelope hh hu hb.le ht (le_refl (b*R))
      obtain ⟨D,hd⟩ := Early.realize E (mul_pos hb hr) hc.kernel
        (fun x y => hc.2.1 x (x-y))
      exact ⟨D,fun _ _ _ => hd⟩
    exact ⟨0,fun hm hh hu => (good ⟨hm,hh,hu⟩).elim⟩
  choose V hv using ex
  exact ⟨V,fun {m n} hm {h} => hv m n h hm⟩

end Helmholtz.Nontrapping.ShellGain.Arc
end

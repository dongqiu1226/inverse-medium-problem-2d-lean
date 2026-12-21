import NextA2GreenMatrix

/-! After the factor i/h in the positive-time integral, the O(h)
two-sided localization error is a bounded source resolvent error.
The estimate uses arbitrary L² test vectors after the spatial masks. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology InnerProduct ComplexConjugate
open Helmholtz.WaveWindow.FirstWave.CommonDisk (mem_ball)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure fixedOp)
open Helmholtz.ShortSymbol (Symbol)

variable {m : ℝ → Plane → ℝ} {χ ω : ℝ → ℝ} {B : Symbol}
    {T h J W R E a b : ℝ} {U V : ℝ → Op} {Q P X : Op}

def PairClose (U V : ℝ → Op) (Q P : Op) (T h J : ℝ) :=
  ∀ t, |t| ≤ T → ∀ g f : Signal, Inside 3 g → Inside 3 f →
    ‖inner ℂ g (U t (Q f) - V t (P f))‖ ≤ J*h*‖g‖*‖f‖

theorem normalized_wave (H : Profile χ) (hB : Pure B) (hh : 0 < h)
    (hu : ∀ f, Continuous (fun t => U t (Q f)))
    (he : ∀ t, (U t).comp Q = P1S4Resolvent.operator m χ h t)
    (hl : ∀ t, |t| ≤ T → ∀ g f : Signal, Inside 3 g → Inside 3 f →
      ‖inner ℂ g (P1S4Resolvent.operator m χ h t f - sandwichWave m χ B h t f)‖
        ≤ J*h*‖g‖*‖f‖) :
    ∃ (V : ℝ → Op) (P : Op), (∀ t, ‖V t‖ ≤ 1) ∧
      (∀ f, Continuous (fun t => V t (P f))) ∧
      KernelOf (fieldKernel m B B χ h) (fun t => (V t).comp P) ∧ PairClose U V Q P T h J := by
  obtain ⟨A,hA,ha⟩ := P1S4Calculus.norm_bound H.smooth.continuous H.compact
  let Y := fixedOp B h
  let L := 1+‖Y‖*(A*‖ContinuousLinearMap.adjoint Y‖)
  have hL : 0 < L := by unfold L; positivity
  let V := fun t => ((L:ℂ)⁻¹) • sandwichWave m χ B h t
  let P : Op := (L:ℂ) • (1:Op)
  have hne : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hid (t : ℝ) (f : Signal) : V t (P f) = sandwichWave m χ B h t f := by
    simp only [V,P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_smul,
      smul_inv_smul₀ hne]
  have hU (t : ℝ) (f : Signal) : U t (Q f) = P1S4Resolvent.operator m χ h t f :=
    congrArg (fun A : Op => A f) (he t)
  refine ⟨V,P,?_,?_,?_,?_⟩
  · intro t
    have hc : ‖sandwichWave m χ B h t‖ ≤ L :=
      (comp_bound (le_refl ‖Y‖) (comp_bound (ha (P1S4Resolvent.resolvent (m h) h) h t)
        (le_refl ‖ContinuousLinearMap.adjoint Y‖))).trans (le_add_of_nonneg_left zero_le_one)
    unfold V
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hL.le]
    exact (inv_mul_le_iff₀ hL).mpr (by rwa [mul_one])
  · intro f
    simp_rw [hid,sandwichWave,tested,ContinuousLinearMap.comp_apply,← hU]
    exact Y.continuous.comp (hu _)
  · intro t f
    rw [ContinuousLinearMap.comp_apply,hid]
    exact sandwich_kernel hB hh t f
  intro t ht g f hg hf
  rw [hid,hU]
  exact hl t ht g f hg hf

theorem half_close (hh : 0 < h) (ht : 0 ≤ T)
    (hw : Continuous ω) (hw' : ∀ t, |ω t| ≤ W) (hj : 0 ≤ J)
    (hu : ∀ f, Continuous (fun t => U t (Q f)))
    (hv : ∀ f, Continuous (fun t => V t (P f)))
    (hc : PairClose U V Q P T h J) (E : ℝ) (g f : Signal) (hg : Inside 3 g) (hf : Inside 3 f) :
    ‖inner ℂ g (halfResolvent U h E T ω (Q f) - halfResolvent V h E T ω (P f))‖
      ≤ W*J*T*‖g‖*‖f‖ := by
  have hwave : Continuous (fun t => Complex.I/(h:ℂ)*oscillation h ω E t) := by
    unfold oscillation; fun_prop
  have hi : IntervalIntegrable (cutDrive U h E ω (Q f)) volume 0 T := by
    apply Continuous.intervalIntegrable
    change Continuous (fun t => cutDrive U h E ω (Q f) t)
    simp_rw [cut_identity]
    exact hwave.smul (hu f)
  have hi' : IntervalIntegrable (cutDrive V h E ω (P f)) volume 0 T := by
    apply Continuous.intervalIntegrable
    change Continuous (fun t => cutDrive V h E ω (P f) t)
    simp_rw [cut_identity]
    exact hwave.smul (hv f)
  rw [halfResolvent,halfResolvent,← intervalIntegral.integral_sub hi hi',
    intervalIntegral.integral_of_le ht,← integral_inner (hi.sub hi').1,
    ← intervalIntegral.integral_of_le ht]
  have he (t : ℝ) (ht' : t ∈ uIoc 0 T) :
      ‖inner ℂ g (cutDrive U h E ω (Q f) t - cutDrive V h E ω (P f) t)‖ ≤ W*J*‖g‖*‖f‖ := by
    rw [uIoc_of_le ht] at ht'
    have hb := hc t (by rw [abs_of_pos ht'.1];exact ht'.2) g f hg hf
    rw [cut_identity,cut_identity,← smul_sub,inner_smul_right,norm_mul,norm_mul,
      norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hh.le,oscillation_norm]
    calc
      _ ≤ 1/h*|ω t| * (J*h*‖g‖*‖f‖) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |ω t| * J*‖g‖*‖f‖ := by field_simp <;> ring
      _ ≤ _ := by gcongr; exact hw' t
  exact (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq (by
    rw [sub_zero,abs_of_nonneg ht];ring)

theorem weighted_close {n η : Plane → ℝ} (hη : plateau η 2 3) (hx : spatial η X)
    (hX : ‖X‖ ≤ 1) (p : Weights n) (hR : ‖p.B‖ ≤ R)
    (hE : E ∈ Icc (a^2) (b^2)) (hh : 0 < h) (ht : 0 ≤ T)
    (hw : Continuous ω) (hw' : ∀ t, |ω t| ≤ W) (hj : 0 ≤ J)
    (hu : ∀ f, Continuous (fun t => U t (Q f)))
    (hv : ∀ f, Continuous (fun t => V t (P f)))
    (hc : PairClose U V Q P T h J) (f : Signal) :
    ‖X ((E:ℂ) • p.B (halfResolvent U h E T ω (Q (p.B (X f)))) -
        (E:ℂ) • p.B (halfResolvent V h E T ω (P (p.B (X f)))))‖
      ≤ b^2*(W*J*T*R^2)*‖f‖ := by
  have hW := (abs_nonneg _).trans (hw' 0)
  have hr := (norm_nonneg _).trans hR
  let F : Signal → Signal := fun g => p.B (X g)
  have hF (g : Signal) : Inside 3 (F g) := by
    filter_upwards [hx g,p.inverse (X g)] with x hx' hp hn
    have hz : 3 ≤ ‖x‖ := le_of_not_gt (mt mem_ball.mpr hn)
    simp [F,hp,hx',hη.2.2.2.2 x hz]
  have hb (g : Signal) : ‖F g‖ ≤ R*‖g‖ :=
    (p.B.le_opNorm _).trans (mul_le_mul hR
      ((X.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg _) hX))
      (norm_nonneg _) hr)
  let u := halfResolvent U h E T ω (Q (F f)) - halfResolvent V h E T ω (P (F f))
  let g := X ((E:ℂ) • p.B u)
  rw [← smul_sub,← map_sub]
  change ‖g‖ ≤ _
  by_cases hz : g = 0
  · rw [hz,norm_zero];positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have hi : inner ℂ g g = (E:ℂ)*inner ℂ (F g) u := by
    change inner ℂ g (X ((E:ℂ) • p.B u)) = _
    rw [← spatial_symmetric hx,inner_smul_right,← spatial_symmetric p.inverse]
  calc
    _ = ‖inner ℂ g g‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    _ ≤ b^2*(W*J*T*‖F g‖*‖F f‖) := by
      rw [hi,norm_mul,Complex.norm_real,Real.norm_of_nonneg ((sq_nonneg _).trans hE.1)]
      exact mul_le_mul hE.2 (half_close hh ht hw hw' hj hu hv hc E _ _ (hF g) (hF f))
        (norm_nonneg _) (sq_nonneg _)
    _ ≤ b^2*(W*J*T*(R*‖g‖)*(R*‖f‖)) := by gcongr <;> apply hb
    _ = _ := by ring

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end

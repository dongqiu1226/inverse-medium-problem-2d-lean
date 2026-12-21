import HourCExtraction

/-!
Closure of the full-symbol estimates under signed finite algebra.
No cancellation is used in the estimates on derivatives.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

variable {J l : ℕ} {M : Model ℂ} {T U : Operators J Directions X}

theorem mixed_add {f g : Full} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : Word) :
    mixed (f+g) α = mixed f α + mixed g α := by
  induction α with
  | nil => rfl
  | cons a α ih =>
    funext x
    rw [mixed,ih]
    dsimp only
    rw [fderiv_add ((mixed_smooth hf α).differentiable (by simp) x)
      ((mixed_smooth hg α).differentiable (by simp) x)]
    rfl

theorem mixed_sub {f g : Full} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (α : Word) :
    mixed (f-g) α = mixed f α - mixed g α := by
  induction α with
  | nil => rfl
  | cons a α ih =>
    funext x
    rw [mixed,ih]
    dsimp only
    rw [fderiv_sub ((mixed_smooth hf α).differentiable (by simp) x)
      ((mixed_smooth hg α).differentiable (by simp) x)]
    rfl

theorem jet_local {f : Full} (hf : ContDiff ℝ ∞ f) (α : Word) (j : ℕ) (x : Base) (η : ℝ) :
    ContDiffAt ℝ j (fun t => mixed f α (x,t)) η :=
  (contDiff_infty.mp (mixed_smooth hf α) j).contDiffAt.comp η
    (contDiffAt_const.prodMk contDiffAt_id)

theorem OrderZero.add (hT : OrderZero M l T) (hU : OrderZero M l U) :
    OrderZero M l (fun w => T w + U w) := by
  obtain ⟨ht,f,hf,hr,h,hfix⟩ := hT
  obtain ⟨hu,g,hg,hs,k,kfix⟩ := hU
  refine ⟨?_,fun w => f w + g w,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨a,ha⟩ := ht w
    obtain ⟨b,hb⟩ := hu w
    exact ⟨a+b,by dsimp only; rw [← ha,← hb]; rfl⟩
  · intro w
    exact ⟨(hf w).1.add (hg w).1,fun x hx => by
      simp only [Pi.add_apply,(hf w).2 x hx,(hg w).2 x hx,zero_add]⟩
  · intro w ζ
    obtain ⟨a,ha,h₁⟩ := hr w ζ
    obtain ⟨b,hb,h₂⟩ := hs w ζ
    refine ⟨sumTest a b,by rw [insert_sum,ha,hb,LinearMap.add_apply],?_⟩
    intro z
    change a.val z + b.val z = _
    simp only [h₁,h₂,Pi.add_apply,mul_add]
  · intro t
    obtain ⟨C,hC,h⟩ := h t
    obtain ⟨D,hD,k⟩ := k t
    refine ⟨C+D,add_nonneg hC hD,(h.and k).mono ?_⟩
    intro w hw α hα j hj x η
    rw [mixed_add (hf w).1 (hg w).1]
    change ‖iteratedDeriv j ((fun y => mixed (f w) α (x,y)) +
        (fun y => mixed (g w) α (x,y))) η‖ ≤ _
    rw [iteratedDeriv_add (jet_local (hf w).1 α j x η) (jet_local (hg w).1 α j x η),add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hw.1 α hα j hj x η) (hw.2 α hα j hj x η))
  intro w α j
  obtain ⟨C,hC⟩ := hfix w α j
  obtain ⟨D,hD⟩ := kfix w α j
  refine ⟨C+D,?_⟩
  intro x η
  rw [mixed_add (hf w).1 (hg w).1]
  change ‖iteratedDeriv j ((fun y => mixed (f w) α (x,y)) +
      (fun y => mixed (g w) α (x,y))) η‖ ≤ _
  rw [iteratedDeriv_add (jet_local (hf w).1 α j x η) (jet_local (hg w).1 α j x η)]
  exact (norm_add_le _ _).trans (add_le_add (hC x η) (hD x η))

theorem OrderZero.sub (hT : OrderZero M l T) (hU : OrderZero M l U) :
    OrderZero M l (fun w => T w - U w) := by
  obtain ⟨ht,f,hf,hr,h,hfix⟩ := hT
  obtain ⟨hu,g,hg,hs,k,kfix⟩ := hU
  refine ⟨?_,fun w => f w - g w,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨a,ha⟩ := ht w
    obtain ⟨b,hb⟩ := hu w
    exact ⟨a-b,by dsimp only; rw [← ha,← hb]; rfl⟩
  · intro w
    exact ⟨(hf w).1.sub (hg w).1,fun x hx => by
      simp only [Pi.sub_apply,(hf w).2 x hx,(hg w).2 x hx,sub_zero]⟩
  · intro w ζ
    obtain ⟨a,ha,h₁⟩ := hr w ζ
    obtain ⟨b,hb,h₂⟩ := hs w ζ
    refine ⟨sumTest a (scaleTest (-1) b),?_,?_⟩
    · rw [insert_sum,insert_scale,ha,hb,LinearMap.sub_apply,neg_one_smul,sub_eq_add_neg]
    intro z
    change a.val z + (-1)*b.val z = _
    simp only [h₁,h₂,Pi.sub_apply,mul_sub,neg_one_mul,sub_eq_add_neg,mul_add,mul_neg]
  · intro t
    obtain ⟨C,hC,h⟩ := h t
    obtain ⟨D,hD,k⟩ := k t
    refine ⟨C+D,add_nonneg hC hD,(h.and k).mono ?_⟩
    intro w hw α hα j hj x η
    rw [mixed_sub (hf w).1 (hg w).1]
    change ‖iteratedDeriv j ((fun y => mixed (f w) α (x,y)) -
        (fun y => mixed (g w) α (x,y))) η‖ ≤ _
    rw [iteratedDeriv_sub (jet_local (hf w).1 α j x η) (jet_local (hg w).1 α j x η),add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw.1 α hα j hj x η) (hw.2 α hα j hj x η))
  intro w α j
  obtain ⟨C,hC⟩ := hfix w α j
  obtain ⟨D,hD⟩ := kfix w α j
  refine ⟨C+D,?_⟩
  intro x η
  rw [mixed_sub (hf w).1 (hg w).1]
  change ‖iteratedDeriv j ((fun y => mixed (f w) α (x,y)) -
      (fun y => mixed (g w) α (x,y))) η‖ ≤ _
  rw [iteratedDeriv_sub (jet_local (hf w).1 α j x η) (jet_local (hg w).1 α j x η)]
  exact (norm_sub_le _ _).trans (add_le_add (hC x η) (hD x η))

theorem OrderZero.raise (hT : OrderZero M l T) {d : ℕ} (hd : l ≤ d) :
    OrderZero M d T := by
  obtain ⟨ht,f,hf,hr,h,hfix⟩ := hT
  refine ⟨ht,f,hf,hr,?_,hfix⟩
  intro t
  obtain ⟨C,hC,h⟩ := h t
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw α hα j hj x η
  refine (hw α hα j hj x η).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [RealWindow.weight,pow_zero,div_one]
  exact pow_le_pow_right₀ w.large hd

#print axioms OrderZero.add
#print axioms OrderZero.sub
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end

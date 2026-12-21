import ScDilation
import ScSmoothFamily

/-!
Lemma 4.2, lines 777–779, 811–818. Semiclassical weighted
derivative bounds reduce to the ordinary multiplication and
composition estimate in unit-scale integer Sobolev spaces.
All variable coefficient and scale choices are made after the
unit-scale constants.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph


variable {n : ScalarField} {h D a : ℝ}

theorem step_rescaled (hn : ContDiff ℝ ∞ n) (b h : ℝ) (v : Plane) :
    step (fun x ↦ b * n (h • x)) v = fun x ↦ b*h * step n v (h • x) := by
  funext x
  have h₁ : HasFDerivAt (fun u : Plane ↦ h • u)
      (h • ContinuousLinearMap.id ℝ Plane) x := by
    simpa using! (hasFDerivAt_id x).const_smul h
  have h₂ := ((hn.differentiable (by simp)) (h • x)).hasFDerivAt.comp x h₁
  have h₃ := h₂.const_mul b
  unfold step
  rw [show (fun x ↦ b * n (h • x)) =
    (fun x ↦ b * (n ∘ fun u : Plane ↦ h • u) x) by rfl,h₃.fderiv]
  change b * fderiv ℝ n (h • x) (h • v) = _
  rw [map_smul,smul_eq_mul,mul_assoc]

theorem along_rescaled (hn : ContDiff ℝ ∞ n) (b h : ℝ) (vs : List Plane) :
    along (fun x ↦ b * n (h • x)) vs =
    fun x ↦ b*h^vs.length * along n vs (h • x) := by
  induction vs with
  | nil => simp [along]
  | cons v vs ih =>
    rw [along,ih,step_rescaled (along_smooth hn vs)]
    simp only [along,List.length_cons,pow_succ,mul_assoc]

theorem directional_dilation (hn : ContDiff ℝ ∞ n) (h : ℝ) (v : Plane) (vs : List Plane) :
    along (step (rescale h n) v) vs =
      fun x ↦ h^(vs.length+1) * along (step n v) vs (h • x) := by
  have he : step (rescale h n) v = fun x ↦ h * step n v (h • x) := by
    simpa only [rescale,one_mul] using! step_rescaled hn 1 h v
  rw [he,along_rescaled (step_smooth hn v),pow_succ']
 
def JetBound (n : ScalarField) (L : Plane → List Plane → ℝ) : Prop :=
  ∀ v vs x, |along (step n v) vs x| ≤ L v vs

theorem scaled_jet (hn : ContDiff ℝ ∞ n) (hh : 0 < h) (hs : h ≤ 1)
    {L : Plane → List Plane → ℝ}
    (hb : ∀ v vs x, |along (step n v) vs x| ≤
      L v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) :
    JetBound (rescale h n) L := by
  intro v vs x
  have hp : 0 < h ^ (-(39/40:ℝ)*(vs.length:ℝ)) := by positivity
  have hL : 0 ≤ L v vs := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hb v vs x)) hp
  rw [directional_dilation hn,abs_mul,abs_of_pos (by positivity : 0 < h^(vs.length+1))]
  refine (mul_le_mul_of_nonneg_left (hb v vs (h • x)) (by positivity :
    0 ≤ h^(vs.length+1))).trans ?_
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hh]
  exact mul_le_of_le_one_right hL
    (Real.rpow_le_one hh.le hs (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) vs.length)]))


/-- Standard integer Sobolev multiplication plus the scalar
chain rule on a positive compact interval. No semiclassical
weights or parameter-dependent coefficient bounds appear. -/
def UnitScaleProduct : Prop :=
  ∀ g : ℝ → ℝ, (∀ x, 0 < x → ContDiffAt ℝ ∞ g x) →
  ∀ a D : ℝ, 0 < a → 0 < D → ∀ L : Plane → List Plane → ℝ, ∀ j : ℕ,
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ScalarField, ContDiff ℝ ∞ n →
      (∀ x, n x ∈ Icc a D) → JetBound n L →
      ∀ A : Op, spatial (g ∘ n) A → ∀ i ≤ j, preservesOrder 1 i A C

theorem uniform_composition (rule : UnitScaleProduct) (dil : FourierDilation)
    (g : ℝ → ℝ) (hg : ∀ x, 0 < x → ContDiffAt ℝ ∞ g x)
    (ha : 0 < a) (hd : 0 < D) (L : Plane → List Plane → ℝ) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ n : ScalarField, ContDiff ℝ ∞ n → (∀ x, n x ∈ Icc a D) →
      (∀ v vs x, |along (step n v) vs x| ≤
        L v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ A : Op, spatial (g ∘ n) A → ∀ i ≤ j, preservesOrder h i A C := by
  obtain ⟨C,hC,hprod⟩ := rule g hg a D ha hd L j
  refine ⟨C,hC,?_⟩
  intro h hh hs n hn hb hk A hw i hi
  obtain ⟨hp,hq,T,ht,ht'⟩ := dil _ hh
  have hc : ContDiff ℝ ∞ (rescale h n) := hn.comp (show ContDiff ℝ ∞ (fun x : Plane => h • x) from by fun_prop)
  have hy := hprod (rescale h n) hc (fun x ↦ hb _) (scaled_jet hn hh hs hk)
    (conjugate T A) (dilated_multiplication ht hp hw) i hi
  exact recover_order hh ht ht' hq hp hy

theorem order_enlarge {A : Op} {i : ℕ} {C : ℝ}
    (hs : preservesOrder h i A D) (hd : D ≤ C) : preservesOrder h i A C := by
  intro u r hu
  have hr : 0 ≤ r := by
    obtain ⟨v,hv,_⟩ := hu
    exact (norm_nonneg _).trans hv
  exact order_increase (hs _ _ hu) (mul_le_mul_of_nonneg_right hd hr)

theorem uniform_root_multipliers (rule : UnitScaleProduct) (dil : FourierDilation)
    (ha : 0 < a) (hd : 0 < D) (L : Plane → List Plane → ℝ) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ n : ScalarField, ContDiff ℝ ∞ n → (∀ x, n x ∈ Icc a D) →
      (∀ v vs x, |along (step n v) vs x| ≤
        L v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ p : Weights n, ∀ i ≤ j,
        preservesOrder h i p.B C ∧ preservesOrder h i p.T C := by
  have hs (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ Real.sqrt x :=
    Real.contDiffAt_sqrt hx.ne'
  obtain ⟨C₁,h₁,ht⟩ := uniform_composition rule dil _ hs ha hd L j
  obtain ⟨C₂,h₂,hb⟩ := uniform_composition rule dil (fun x ↦ (Real.sqrt x)⁻¹)
    (fun x hx ↦ (hs _ hx).inv (Real.sqrt_pos.mpr hx).ne') ha hd L j
  refine ⟨max C₁ C₂,h₁.trans (le_max_left _ _),?_⟩
  intro h hh hu n hn hn' hk p i hi
  exact ⟨order_enlarge (hb h hh hu n hn hn' hk p.B p.inverse i hi) (le_max_right _ _),
    order_enlarge (ht h hh hu n hn hn' hk p.T p.root i hi) (le_max_left _ _)⟩

#print axioms step_rescaled
#print axioms along_rescaled
#print axioms directional_dilation
#print axioms scaled_jet
#print axioms uniform_composition
#print axioms order_enlarge
#print axioms uniform_root_multipliers

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

import HourCBump

/-!
Leibniz estimates for extending local symbols by the compact bump.
The uniform constant for a fixed order depends on this bump alone
and applies to every window, including the shrinking residuals.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

variable {b : Full} {t : ℕ} {D : ℝ}

def extend (b : Full) (u : Symbols M c) (β : Word) : Full :=
  fun x => b x * u.val.val β x.1 x.2

theorem extend_zero (hb : CompactBump c b) (u : Symbols M c) (β : Word)
    {x : Space} (hx : x ∉ box ∨ x.2 ∉ zone c 3) : extend b u β =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hb.2 _ hx] with y hy
  rw [extend,hy,zero_mul]

theorem extend_smooth (hb : CompactBump c b) (u : Symbols M c) (β : Word) :
    ContDiff ℝ ∞ (extend b u β) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x.2 ∈ zone c 3
  · exact hb.1.contDiffAt.mul (u.property.2 β x.1 x.2 h)
  exact contDiffAt_const.congr_of_eventuallyEq (extend_zero hb u β (Or.inr h))

theorem extend_derivative (hb : CompactBump c b) (u : Symbols M c) (β : Word) (a : Axis) :
    directional (extend b u β) (unitAxis a) =
      extend (directional b (unitAxis a)) u β + extend b u (a::β) := by
  funext x
  by_cases h : x.2 ∈ zone c 3
  · have hh := (mixed_line hb.1 a [] x.1 x.2).mul (u.val.property.2.2 a β x.1 x.2 h)
    have hh' := (mixed_line (extend_smooth hb u β) a [] x.1 x.2).unique hh
    have hz : line x.1 a 0 = x.1 := by funext i; simp [line]
    simpa only [mixed,hz,Pi.add_apply,directional,extend] using hh'
  have he := extend_zero hb u β (x := x) (Or.inr h)
  rw [directional,he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply,Pi.add_apply,
    (extend_zero (hb.diff _) u β (x := x) (Or.inr h)).eq_of_nhds,
    (extend_zero hb u (a::β) (x := x) (Or.inr h)).eq_of_nhds,zero_add]

theorem mixed_last (f : Full) (α : Word) (a : Axis) :
    mixed f (α ++ [a]) = mixed (directional f (unitAxis a)) α := by
  induction α with
  | nil => rfl
  | cons i α ih => simp only [List.cons_append,mixed,ih]

def RowsBound (t : ℕ) (D : ℝ) (u : Symbols M c) :=
  ∀ i : Site c 3, (diskJets M c).tier i ≤ t → ∀ j ≤ t, ‖(diskJets M c).value i j u‖ ≤ D

def GlobalBound (t : ℕ) (D : ℝ) (f : Full) :=
  ∀ α : Word, α.length ≤ t → ∀ j ≤ t, ∀ x : Base, ∀ η : ℝ,
    ‖iteratedDeriv j (fun y => mixed f α (x,y)) η‖ ≤ D

theorem extend_vertical (M : Model ℂ) (hb : CompactBump c b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ), j ≤ t → ∀ β : Word, β.length ≤ t →
    ∀ D : ℝ, 0 ≤ D → ∀ u : Symbols M c, RowsBound t D u → ∀ x : Base, ∀ η : ℝ,
      ‖iteratedDeriv j (fun y => extend b u β (x,y)) η‖ ≤ C*D := by
  choose B hB h using hb.bound
  let C := ∑ k ∈ Finset.range (j+1), (j.choose k:ℝ) * B k
  have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (hB _))
  refine ⟨C,hC,?_⟩
  intro t hj β hβ D hD u hu x η
  by_cases he : η ∈ zone c 3
  · let p := fun y => b (x,y)
    let q := u.val.val β x
    have hp : ContDiffAt ℝ j p η := jet_local hb.1 [] j x η
    have hq : ContDiffAt ℝ j q η := Symbol.smooth u.val ⟨β,x,η,he⟩ j
    change ‖iteratedDeriv j (p*q) η‖ ≤ _
    unfold C
    rw [iteratedDeriv_mul hp hq,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro k hk
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have hq' : ‖iteratedDeriv (j-k) q η‖ ≤ D :=
      hu ⟨β,x,η,he⟩ hβ _ (by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h k x η) (by positivity)) hq'
      (norm_nonneg _) (mul_nonneg (by positivity) (hB _))
  have hz : (fun y => extend b u β (x,y)) =ᶠ[𝓝 η] (fun _ => 0) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (extend_zero hb u β (x := (x,η)) (Or.inr he))
  rw [hz.iteratedDeriv_eq j,iteratedDeriv_const]
  simp only [ite_self,norm_zero]
  exact mul_nonneg hC hD

theorem extend_mixed (M : Model ℂ) (α : Word) (hb : CompactBump c b) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ), j ≤ t → ∀ β : Word, α.length + β.length ≤ t →
    ∀ D : ℝ, 0 ≤ D → ∀ u : Symbols M c, RowsBound t D u → ∀ x : Base, ∀ η : ℝ,
      ‖iteratedDeriv j (fun y => mixed (extend b u β) α.reverse (x,y)) η‖ ≤ C*D := by
  induction α generalizing b with
  | nil =>
    simpa only [List.length_nil,zero_add,List.reverse_nil,mixed] using extend_vertical M hb j
  | cons a α ih =>
    obtain ⟨C,hC,h⟩ := ih (hb.diff (unitAxis a))
    obtain ⟨E,hE,k⟩ := ih hb
    refine ⟨C+E,add_nonneg hC hE,?_⟩
    intro t hj β hβ D hD u hu x η
    have h₁ := h t hj β (by simp only [List.length_cons] at hβ; omega) D hD u hu x η
    have h₂ := k t hj (a::β) (by simp only [List.length_cons] at hβ ⊢; omega) D hD u hu x η
    have hs := extend_smooth (hb.diff (unitAxis a)) u β
    have hr := extend_smooth hb u (a::β)
    rw [List.reverse_cons,mixed_last,extend_derivative hb,mixed_add hs hr,add_mul]
    let f := extend (directional b (unitAxis a)) u β
    let g := extend b u (a::β)
    change ‖iteratedDeriv j ((fun y => mixed f α.reverse (x,y)) +
      (fun y => mixed g α.reverse (x,y))) η‖ ≤ _
    rw [iteratedDeriv_add (jet_local hs _ j x η) (jet_local hr _ j x η)]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem extension_constant (M : Model ℂ) (hb : CompactBump c b) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : Symbols M c,
      RowsBound t D u → GlobalBound t (C*D) (extend b u []) := by
  choose C hC h using fun (α : Word) (j : ℕ) => extend_mixed M α.reverse hb j
  let s := (words t) ×ˢ Finset.range (t+1)
  have hn : 0 ≤ ∑ i ∈ s, C i.1 i.2 := Finset.sum_nonneg (fun i _ => hC _ _)
  refine ⟨_,hn,?_⟩
  intro D hD u hu α ha j hj x η
  have hh := h α j t hj [] (by simpa using ha) D hD u hu x η
  rw [List.reverse_reverse] at hh
  have hi : (α,j) ∈ s := Finset.mem_product.mpr
    ⟨word_mem ha,Finset.mem_range.mpr (by omega)⟩
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => C i.1 i.2) (fun i _ => hC _ _) hi) hD)

#print axioms extend_derivative
#print axioms extension_constant
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end

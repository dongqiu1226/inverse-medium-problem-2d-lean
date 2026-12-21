import HourCPreparedFlow

/-!
From a globally smooth left symbol to the separated chart. The same
derivative words are used on both sides of the restriction. Extension
by zero at the artificial vertical boundary does not enter any jet
of the chart.
-/
noncomputable section
open Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

abbrev Space := Base × ℝ
abbrev Full := Space → ℂ

def unitAxis (i : Axis) : Space := (fun j => if j = i then 1 else 0,0)

def mixed (f : Full) : Word → Full
  | [] => f
  | a::α => fun x => fderiv ℝ (mixed f α) x (unitAxis a)

theorem axis_line (a : Axis) (x : Base) (η t : ℝ) :
    (line x a t,η) = (x,η) + t • unitAxis a := by
  apply Prod.ext
  · funext i
    by_cases h : i = a <;> simp [unitAxis,line,h]
  simp [unitAxis]

variable {f g : Full} {D : Set ℂ} {c : ℝ}

theorem mixed_smooth (hf : ContDiff ℝ ∞ f) (α : Word) : ContDiff ℝ ∞ (mixed f α) := by
  induction α with
  | nil => exact hf
  | cons a α ih =>
    exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem mixed_line (hf : ContDiff ℝ ∞ f) (a : Axis) (α : Word) (x : Base) (η : ℝ) :
    HasDerivAt (fun t : ℝ => mixed f α (line x a t,η)) (mixed f (a::α) (x,η)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (x,η) + t • unitAxis a) (unitAxis a) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (unitAxis a)).const_add (x,η)
  have h := ((mixed_smooth hf α).differentiable (by simp)
    ((x,η) + (0:ℝ) • unitAxis a)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  simp only [axis_line]
  simpa only [Function.comp_def,zero_smul,add_zero,mixed] using h

def Lives (D : Set ℂ) (f : Full) :=
  ContDiff ℝ ∞ f ∧ ∀ x : Space, position x.1 ∉ D → f x = 0

theorem mixed_vanish (hD : IsClosed D) (hf : Lives D f) (α : Word)
    (x : Space) (hx : position x.1 ∉ D) : mixed f α x = 0 := by
  induction α generalizing x with
  | nil => exact hf.2 x hx
  | cons a α ih =>
    have h : Continuous (fun y : Space => position y.1) := by
      unfold position
      fun_prop
    have he : mixed f α =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h.continuousAt.eventually (hD.isOpen_compl.mem_nhds hx)] with y hy
      exact ih y hy
    rw [mixed]
    dsimp only
    rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

def clip (c : ℝ) (f : Full) (α : Word) (x : Base) (η : ℝ) : ℂ :=
  if η ∈ zone c 3 then mixed f α (x,η) else 0

theorem clip_eq (f : Full) (α : Word) (x : Base) {η : ℝ} (hη : η ∈ zone c 3) :
    clip c f α x =ᶠ[𝓝 η] fun t => mixed f α (x,t) := by
  filter_upwards [(zone_open c 3).mem_nhds hη] with t ht
  rw [clip,if_pos ht]

def clipped (c : ℝ) (hD : IsClosed D) (f : Full) (hf : Lives D f) : localRows D c 3 :=
  ⟨⟨clip c f,by
    refine ⟨?_,?_,?_⟩
    · intro α x η hη
      rw [clip,if_neg hη]
    · intro α x η hη
      exact ((mixed_smooth hf.1 α).contDiffAt.comp η
        (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq (clip_eq f α x hη)
    intro a α x η hη
    simp only [clip,if_pos hη]
    exact mixed_line hf.1 a α x η⟩,by
    refine ⟨?_,?_⟩
    · intro α x η h
      change clip c f α x η = 0
      unfold clip
      split
      · exact mixed_vanish hD hf α _ h
      rfl
    intro α x η hη
    apply (mixed_smooth hf.1 α).contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      ((zone_open c 3).mem_nhds hη)] with y hy
    change clip c f α y.1 y.2 = _
    rw [clip,if_pos (show y.2 ∈ zone c 3 from hy)]⟩

theorem clipped_value (hD : IsClosed D) (hf : Lives D f) (z ζ : ℂ) (hζ : ζ.im ∈ zone c 3) :
    RealWindow.Symbol.value (clipped c hD f hf) z ζ = f (baseAt z ζ.re,ζ.im) := by
  change clip c f [] (baseAt z ζ.re) ζ.im = _
  rw [clip,if_pos hζ,mixed]

theorem clipped_jet (hD : IsClosed D) (hf : Lives D f) (i : Site c 3) (j : ℕ) :
    (localJets D c 3).value i j (clipped c hD f hf) =
      iteratedDeriv j (fun t => mixed f i.α (i.x,t)) i.η :=
  (clip_eq f i.α i.x i.inside).iteratedDeriv_eq j

variable {J l : ℕ}

def FullSize (l : ℕ) (f : Window J → Full) :=
  ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ Large fun w : Window J =>
    ∀ α : Word, α.length ≤ t → ∀ j ≤ t, ∀ x : Base, ∀ η : ℝ,
      ‖iteratedDeriv j (fun y => mixed (f w) α (x,y)) η‖ ≤ C*weight l 0 w

theorem restrict_size (c : ℝ) (hD : IsClosed D) {f : Window J → Full}
    (hf : ∀ w, Lives D (f w)) (hs : FullSize l f) :
    Size (localJets D c 3) l 0 (fun w => clipped c hD (f w) (hf w)) := by
  intro t
  obtain ⟨C,hC,h⟩ := hs t
  refine ⟨C,hC,h.mono ?_⟩
  intro w hw i hi j hj
  rw [clipped_jet]
  exact hw i.α hi j hj i.x i.η

#print axioms mixed_line
#print axioms clipped_jet
#print axioms restrict_size
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end

import HourCJetRules

/-!
A separated symbol chart in the four coordinates (x,y,ξ,η). A row
indexed by a word in Fin 3 is its indicated mixed derivative in the
first three coordinates. The defining relation enforces this at every
point. Values outside the vertical band are zero and no estimates at
the artificial boundary of that band are used.
-/
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace Helmholtz.Instability.RealWindow.Symbol
open OffAxis

abbrev Axis := Fin 3
abbrev Base := Axis → ℝ
abbrev Word := List Axis
abbrev ArrayFn := Word → Base → ℝ → ℂ

def zone (c R : ℝ) : Set ℝ := {η | c/2 < |η| ∧ |η| < R}

theorem zone_open (c R : ℝ) : IsOpen (zone c R) :=
  (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)

def line (x : Base) (a : Axis) (t : ℝ) : Base := fun i => x i + if i = a then t else 0

def rows (c R : ℝ) : Submodule ℝ ArrayFn where
  carrier := {f | (∀ α x η, η ∉ zone c R → f α x η = 0) ∧
    (∀ α x η, η ∈ zone c R → ContDiffAt ℝ ∞ (f α x) η) ∧
    ∀ a α x η, η ∈ zone c R →
      HasDerivAt (fun t => f α (line x a t) η) (f (a::α) x η) 0}
  zero_mem' := by
    refine ⟨by simp,?_,?_⟩
    · intro α x η _
      exact contDiffAt_const
    intro a α x η _
    exact hasDerivAt_const _ _
  add_mem' := by
    intro f g hf hg
    refine ⟨?_,?_,?_⟩
    · intro α x η hη
      simp only [Pi.add_apply,hf.1 α x η hη,hg.1 α x η hη,add_zero]
    · intro α x η hη
      exact (hf.2.1 α x η hη).add (hg.2.1 α x η hη)
    intro a α x η hη
    exact (hf.2.2 a α x η hη).add (hg.2.2 a α x η hη)
  smul_mem' := by
    intro b f hf
    refine ⟨?_,?_,?_⟩
    · intro α x η hη
      simp only [Pi.smul_apply,hf.1 α x η hη,smul_zero]
    · intro α x η hη
      exact (show ContDiffAt ℝ ∞ (fun _ : ℝ => b) η from contDiffAt_const).smul (hf.2.1 α x η hη)
    intro a α x η hη
    simp only [Pi.smul_apply,Complex.real_smul]
    exact (hf.2.2 a α x η hη).const_mul (b:ℂ)

structure Site (c R : ℝ) where
  α : Word
  x : Base
  η : ℝ
  inside : η ∈ zone c R

variable {c R : ℝ}

theorem smooth (u : rows c R) (z : Site c R) (j : ℕ) :
    ContDiffAt ℝ j (u.val z.α z.x) z.η :=
  contDiffAt_infty.mp (u.property.2.1 _ _ _ z.inside) j

def evaluate (z : Site c R) (j : ℕ) : rows c R →ₗ[ℝ] ℂ where
  toFun u := iteratedDeriv j (u.val z.α z.x) z.η
  map_add' u v := iteratedDeriv_add (smooth u z j) (smooth v z j)
  map_smul' b u := by
    change iteratedDeriv j (fun t => b • u.val z.α z.x t) z.η =
      b • iteratedDeriv j (u.val z.α z.x) z.η
    simp only [Complex.real_smul]
    exact constant_jet _ _ (smooth u z j)

def jets (c R : ℝ) : Jets (rows c R) (Site c R) where
  tier z := z.α.length
  eta z := z.η
  value := evaluate

theorem eval_zero (u : rows c R) (z : Site c R) :
    (jets c R).value z 0 u = u.val z.α z.x z.η := by
  change iteratedDeriv 0 (u.val z.α z.x) z.η = _
  rw [iteratedDeriv_zero]

theorem determine {u v : rows c R} (h : ∀ z : Site c R, (jets c R).tier z = 0 →
    (jets c R).value z 0 u = (jets c R).value z 0 v) : u = v := by
  apply Subtype.ext
  funext α x η
  by_cases hη : η ∈ zone c R
  · induction α generalizing x with
    | nil =>
      have he := h ⟨[],x,η,hη⟩ rfl
      rw [eval_zero,eval_zero] at he
      exact he
    | cons a α ih =>
      have he : (fun t => u.val α (line x a t) η) = (fun t => v.val α (line x a t) η) :=
        funext (fun t => ih (line x a t))
      have hd := u.property.2.2 a α x η hη
      rw [he] at hd
      exact hd.unique (v.property.2.2 a α x η hη)
  rw [u.property.1 α x η hη,v.property.1 α x η hη]

def product (f : ℝ → ℂ) (hf : ∀ η ∈ zone c R, ContDiffAt ℝ ∞ f η)
    (u : rows c R) : rows c R :=
  ⟨fun α x η => f η * u.val α x η,by
    refine ⟨?_,?_,?_⟩
    · intro α x η hη
      simp only [u.property.1 α x η hη,mul_zero]
    · intro α x η hη
      exact (hf _ hη).mul (u.property.2.1 α x η hη)
    intro a α x η hη
    exact (u.property.2.2 a α x η hη).const_mul (f η)⟩

theorem acts (f : ℝ → ℝ) (hf : ∀ η ∈ zone c R, ContDiffAt ℝ ∞ (fun y => (f y:ℂ)) η)
    (u : rows c R) :
    Matches (jets c R) f u (product _ hf u) := by
  intro z _
  rw [eval_zero,eval_zero]
  rfl

theorem chart (c R : ℝ) : Chart (jets c R) c R where
  lower z := z.inside.1.le
  upper z := z.inside.2.le
  ext _ _ h := determine h
  smooth_mul f hf u := by
    have hs (η : ℝ) (hη : η ∈ zone c R) : ContDiffAt ℝ ∞ (fun y => (f y:ℂ)) η := by
      have h : ContDiffAt ℝ ∞ f η := (hf.mono (show zone c R ⊆ cutRegion c from
        fun _ hx => hx.1.le)).contDiffAt ((zone_open c R).mem_nhds hη)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
    exact ⟨_,acts f hs u⟩
  affine b e u v h z j := by
    have hs (η : ℝ) (_ : η ∈ zone c R) : ContDiffAt ℝ ∞
        (fun y => ((b*y+e:ℝ):ℂ)) η :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp η (show ContDiffAt ℝ ∞ (fun y : ℝ => b*y+e) η by fun_prop)
    have he : v = product _ hs u := by
      apply determine
      intro i hi
      exact (h i hi).trans ((acts (fun y => b*y+e) hs u i hi).symm)
    rw [he]
    exact affine_jet b e j (smooth u z j)

#print axioms determine
#print axioms chart
end Helmholtz.Instability.RealWindow.Symbol
end

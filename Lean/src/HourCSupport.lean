import HourCSpatial

/-!
Restrict the chart to jointly smooth symbols with fixed spatial
support. The support requirement includes all rows, so neither
differentiation nor reciprocal multiplication changes the patch set.
-/
noncomputable section
open Set
open scoped ContDiff
namespace Helmholtz.Instability.RealWindow.Symbol
open OffAxis

def position (x : Base) : ℂ := (x 0:ℂ) + (x 1:ℂ)*Complex.I

def baseAt (z : ℂ) (ξ : ℝ) : Base := ![z.re,z.im,ξ]

theorem base_position (x : Base) : baseAt (position x) (x 2) = x := by
  funext i
  fin_cases i <;> simp [baseAt,position]

theorem position_base (z : ℂ) (ξ : ℝ) : position (baseAt z ξ) = z := by
  apply Complex.ext <;> simp [baseAt,position]

def localRows (D : Set ℂ) (c R : ℝ) : Submodule ℝ (rows c R) where
  carrier := {u | (∀ α x η, position x ∉ D → u.val α x η = 0) ∧
    ∀ α x η, η ∈ zone c R → ContDiffAt ℝ ∞
      (fun v : Base × ℝ => u.val α v.1 v.2) (x,η)}
  zero_mem' := by
    refine ⟨fun _ _ _ _ => rfl,?_⟩
    intro α x η _
    exact contDiffAt_const
  add_mem' := by
    intro u v hu hv
    refine ⟨?_,?_⟩
    · intro α x η h
      exact (congrArg₂ (·+·) (hu.1 α x η h) (hv.1 α x η h)).trans (zero_add _)
    intro α x η h
    exact (hu.2 α x η h).add (hv.2 α x η h)
  smul_mem' := by
    intro b u hu
    refine ⟨?_,?_⟩
    · intro α x η h
      exact (congrArg (fun y : ℂ => b • y) (hu.1 α x η h)).trans (smul_zero _)
    intro α x η h
    exact (show ContDiffAt ℝ ∞ (fun _ : Base × ℝ => b) (x,η) from contDiffAt_const).smul (hu.2 α x η h)

variable {D : Set ℂ} {c R : ℝ}

def localJets (D : Set ℂ) (c R : ℝ) : Jets (localRows D c R) (Site c R) where
  tier z := z.α.length
  eta z := z.η
  value z j := (evaluate z j).comp (localRows D c R).subtype

theorem product_local {f : ℝ → ℂ} (hf : ∀ η ∈ zone c R, ContDiffAt ℝ ∞ f η)
    (u : localRows D c R) : product f hf u.val ∈ localRows D c R := by
  refine ⟨?_,?_⟩
  · intro α x η h
    change f η * u.val.val α x η = 0
    rw [u.property.1 _ _ _ h,mul_zero]
  intro α x η h
  exact ((hf _ h).comp (x,η) contDiffAt_snd).mul (u.property.2 α x η h)

theorem localChart (D : Set ℂ) (c R : ℝ) : Chart (localJets D c R) c R where
  lower z := z.inside.1.le
  upper z := z.inside.2.le
  ext u v h := Subtype.ext (determine h)
  smooth_mul f hf u := by
    have hs (η : ℝ) (hη : η ∈ zone c R) : ContDiffAt ℝ ∞ (fun y => (f y:ℂ)) η := by
      have h : ContDiffAt ℝ ∞ f η := (hf.mono (show zone c R ⊆ cutRegion c from
        fun _ hx => hx.1.le)).contDiffAt ((zone_open c R).mem_nhds hη)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h
    exact ⟨⟨_,product_local hs u⟩,acts f hs u.val⟩
  affine b e u v h := (chart c R).affine b e u.val v.val h

theorem spatial_local (a : Axis) (u : localRows D c R) :
    spatial c R a u.val ∈ localRows D c R := by
  refine ⟨?_,?_⟩
  · intro α x η h
    change -Complex.I * u.val.val (α ++ [a]) x η = 0
    rw [u.property.1 _ _ _ h,mul_zero]
  intro α x η h
  exact contDiffAt_const.mul (u.property.2 (α ++ [a]) x η h)

variable {J : ℕ} {Y : Type}

def spatialLocal (D : Set ℂ) (c R : ℝ) (a : Axis) : Step J Y (localRows D c R) :=
  fun _ => {
    toFun := fun u => ⟨_,spatial_local a u⟩
    map_zero' := Subtype.ext (map_zero (spatial c R a))
    map_add' := fun u v => Subtype.ext (map_add (spatial c R a) u.val v.val) }

theorem local_stable (D : Set ℂ) (c R : ℝ) (a : Axis) :
    StableStep (localJets D c R) (spatialLocal (J := J) (Y := Y) D c R a) := by
  intro l s f hf
  exact spatial_stable c R a l s (fun w => (f w).val) hf

def value (u : localRows D c R) (z ζ : ℂ) : ℂ := u.val.val [] (baseAt z ζ.re) ζ.im

theorem value_zero (z ζ : ℂ) : value (0 : localRows D c R) z ζ = 0 := rfl

theorem value_add (u v : localRows D c R) (z ζ : ℂ) :
    value (u+v) z ζ = value u z ζ + value v z ζ := rfl

theorem value_smul (u : localRows D c R) (b : ℝ) (z ζ : ℂ) :
    value (b • u) z ζ = b • value u z ζ := rfl

theorem value_support (u : localRows D c R) {z : ℂ} (hz : z ∉ D) (ζ : ℂ) :
    value u z ζ = 0 := u.property.1 _ _ _ (by rwa [position_base])

theorem value_ext {u v : localRows D c R}
    (h : ∀ z ζ : ℂ, ζ.im ∈ zone c R → value u z ζ = value v z ζ) : u = v := by
  apply Subtype.ext
  apply determine
  intro i hi
  rw [eval_zero,eval_zero]
  have hn : i.α = [] := List.length_eq_zero_iff.mp hi
  rw [hn]
  let ζ := (i.x 2:ℂ)+(i.η:ℂ)*Complex.I
  have hr : ζ.re = i.x 2 := by simp [ζ]
  have hm : ζ.im = i.η := by simp [ζ]
  have he := h (position i.x) ζ (by rw [hm]; exact i.inside)
  rw [value,value,hr,hm,base_position] at he
  exact he

#print axioms localChart
#print axioms local_stable
#print axioms value_ext
end Helmholtz.Instability.RealWindow.Symbol
end

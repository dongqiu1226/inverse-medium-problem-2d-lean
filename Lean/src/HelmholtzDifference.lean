import UniformSmoothing

/- Sections 2.2 and 4.5, energy one, h = 1/κ. Use the flat volume
form and the equation multiplied by the medium. A common distributional
source permits both a point mass and a zero source. The incident field
must be the same. No total field is assumed to be outgoing. -/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.LocalResolvent
open Virial

abbrev Wave := Plane → ℂ
abbrev Density := Plane → ℝ

def lap (φ : Wave) (x : Plane) : ℂ :=
  ∑ i : Fin 2, fderiv ℝ (fderiv ℝ φ) x (basisVec i) (basisVec i)

def testAction (h : ℝ) (m : Density) (φ : Wave) (x : Plane) : ℂ :=
  -((h:ℂ)^2)*lap φ x - (m x:ℂ)*φ x

def equation (h : ℝ) (m : Density) (u : Wave) (L : Wave → ℂ) : Prop :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => u x * testAction h m φ x) volume ∧
    (∫ x : Plane, u x * testAction h m φ x) = L φ

def forced (h : ℝ) (m : Density) (u F : Wave) : Prop :=
  ∀ φ : Wave, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let b := fun x => u x * testAction h m φ x - F x * φ x
    Integrable b volume ∧ (∫ x : Plane, b x) = 0

def radial (h : ℝ) (u : Wave) (x : Plane) :=
  (Real.sqrt ‖x‖ : ℂ) * (fderiv ℝ u x (‖x‖⁻¹ • x) - Complex.I/(h:ℂ) * u x)

def radiates (h : ℝ) (u : Wave) : Prop :=
  (∀ᶠ x in Bornology.cobounded Plane, DifferentiableAt ℝ u x) ∧
    Tendsto (radial h u) (Bornology.cobounded Plane) (𝓝 0)

def errorSource (m n : Density) (v : Wave) : Wave :=
  fun x => ((n x:ℂ)-(m x:ℂ))*v x

variable {h : ℝ} {m n : Density} {u v z : Wave} {L : Wave → ℂ}

theorem radiates.sub (hv : radiates h v) (hu : radiates h u) : radiates h (v-u) := by
  have he : radial h (v-u) =ᶠ[Bornology.cobounded Plane]
      fun x => radial h v x - radial h u x := by
    filter_upwards [hv.1,hu.1] with x hv' hu'
    have hd : fderiv ℝ (v-u) x = fderiv ℝ v x - fderiv ℝ u x :=
      (hv'.hasFDerivAt.sub hu'.hasFDerivAt).fderiv
    rw [radial,hd,ContinuousLinearMap.sub_apply,Pi.sub_apply,radial,radial]
    ring
  refine ⟨(hv.1.and hu.1).mono fun _ h => h.1.sub h.2,?_⟩
  have ht := hv.2.sub hu.2
  rw [sub_zero] at ht
  exact ht.congr' he.symm

theorem common_incident (hv : radiates h (v-z)) (hu : radiates h (u-z)) :
    radiates h (v-u) := by
  simpa only [sub_sub_sub_cancel_right] using hv.sub hu

theorem equation_difference (hu : equation h m u L) (hv : equation h n v L) :
    forced h m (v-u) (errorSource m n v) := by
  intro φ hd hs
  obtain ⟨hi,h₁⟩ := hu φ hd hs
  obtain ⟨hj,h₂⟩ := hv φ hd hs
  have he : (fun x => (v-u) x * testAction h m φ x - errorSource m n v x * φ x) =
      fun x => v x * testAction h n φ x - u x * testAction h m φ x := by
    funext x
    simp only [Pi.sub_apply,testAction,errorSource]
    ring
  change Integrable (fun x => (v-u) x * testAction h m φ x - errorSource m n v x * φ x) volume ∧
    (∫ x : Plane, (v-u) x * testAction h m φ x - errorSource m n v x * φ x) = 0
  simp only [he]
  refine ⟨hj.sub hi,?_⟩
  rw [integral_sub hj hi,h₁,h₂,sub_self]

theorem errorSource_supported {R : ℝ} (hm : flatOutside m R) (hn : flatOutside n R)
    (v : Wave) : tsupport (errorSource m n v) ⊆ closedBall (0:Plane) R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! ho
  exact hx (by simp [errorSource,hm x ho,hn x ho])

theorem errorSource_pointwise {δ : ℝ} (hh : ∀ x, |n x-m x| ≤ δ)
    (v : Wave) (x : Plane) : ‖errorSource m n v x‖^2 ≤ δ^2*‖v x‖^2 := by
  rw [errorSource,norm_mul,mul_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hh x) 2)
    (sq_nonneg _)

#print axioms radiates.sub
#print axioms common_incident
#print axioms equation_difference
#print axioms errorSource_supported
#print axioms errorSource_pointwise
end Helmholtz.Concentration.LocalResolvent
end

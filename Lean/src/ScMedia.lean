import ScMaximalGraph
import ShellMultipliers
import HamiltonExistence

/-!
Lemmas 4.2 and 4.3, manuscript lines 788–793. Weighted space L²(m dx) with underlying
functions in the ordinary L² class, valid by the two uniform
bounds on the coefficient and its reciprocal. Multiplication by
sqrt m is the exact isometry into the fixed complex Signal space.
The physical operator P_h is -h² m⁻¹ Δ. The Laplacian graph is
defined by its real Fourier symbol under the 2π convention.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def spatial (a : Plane → ℝ) (M : Op) : Prop :=
  ∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane), M f x = (a x : ℂ) * f x

theorem spatial_map {a : Plane → ℝ} (ha : Measurable a)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, |a x| ≤ C) :
    ∃ M : Op, ‖M‖ ≤ C ∧ spatial a M := by
  let F : Frame := LinearIsometryEquiv.refl ℂ Signal
  have h := multiplier_exists F (Complex.continuous_ofReal.measurable.comp ha) hc
    (fun x => by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hb x)
  exact h

theorem spatial_unique {a : Plane → ℝ} {S T : Op}
    (hs : spatial a S) (ht : spatial a T) : S = T := by
  ext f : 1
  apply Lp.ext
  filter_upwards [hs f, ht f] with x h₁ h₂
  exact h₁.trans h₂.symm

theorem spatial_symmetric {a : Plane → ℝ} {S : Op}
    (hs : spatial a S) : SymmetricMap S := by
  intro f g
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs f,hs g] with x hf hg
  change g x * conj (S f x) = S g x * conj (f x)
  rw [hf,hg,map_mul,Complex.conj_ofReal]
  ring

theorem spatial_comp {a b c : Plane → ℝ} {S T : Op}
    (hs : spatial a S) (ht : spatial b T) (hc : ∀ x, a x * b x = c x) :
    spatial c (S.comp T) := by
  intro f
  filter_upwards [hs (T f),ht f] with x h₁ h₂
  rw [ContinuousLinearMap.comp_apply,h₁,h₂,← mul_assoc,← Complex.ofReal_mul,hc]

theorem spatial_one {S : Op} (h : spatial (fun _ => 1) S) (f : Signal) : S f = f := by
  apply Lp.ext
  filter_upwards [h f] with x hx
  simpa only [Complex.ofReal_one,one_mul] using hx

structure Weights (m : Plane → ℝ) where
  T : Op
  B : Op
  root : spatial (fun x => Real.sqrt (m x)) T
  inverse : spatial (fun x => (Real.sqrt (m x))⁻¹) B

variable {m : Plane → ℝ} {C : ℝ}

theorem choose_weights_measurable (hm : Measurable m)
    (hu : ∀ x, m x ≤ C) (hi : ∀ x, 1 / m x ≤ C) :
    ∃ p : Weights m, ‖p.T‖ ≤ Real.sqrt C ∧ ‖p.B‖ ≤ Real.sqrt C := by
  have h : Measurable (fun x => Real.sqrt (m x)) :=
    Real.continuous_sqrt.measurable.comp hm
  have ht (x : Plane) : |Real.sqrt (m x)| ≤ Real.sqrt C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hu x)
  have hb (x : Plane) : |(Real.sqrt (m x))⁻¹| ≤ Real.sqrt C := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by simpa only [one_div] using hi x)
  obtain ⟨T,ht',hT⟩ := spatial_map h (Real.sqrt_nonneg _) ht
  obtain ⟨B,hb',hB⟩ := spatial_map h.inv (Real.sqrt_nonneg _) hb
  exact ⟨⟨T,B,hT,hB⟩,ht',hb'⟩

theorem choose_weights (hm : Coefficient m C) :
    ∃ p : Weights m, ‖p.T‖ ≤ Real.sqrt C ∧ ‖p.B‖ ≤ Real.sqrt C :=
  choose_weights_measurable hm.diff.continuous.measurable hm.upper hm.inv

theorem weights_unique (p q : Weights m) : p = q := by
  have ht := spatial_unique p.root q.root
  have hb := spatial_unique p.inverse q.inverse
  cases p
  cases q
  simp only at ht hb
  subst_vars
  rfl

def mass (p : Weights m) : Op := p.T.comp p.T

theorem mass_action (p : Weights m) (hm : ∀ x, 0 < m x) : spatial m (mass p) :=
  spatial_comp p.root p.root (by
    intro x
    rw [← sq,Real.sq_sqrt (hm x).le])

theorem root_inverse (p : Weights m) (hm : ∀ x, 0 < m x)
    (f : Signal) : p.T (p.B f) = f := by
  exact spatial_one (spatial_comp p.root p.inverse
    (c := fun _ => 1) (fun x => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hm x)).ne')) f

theorem inverse_root (p : Weights m) (hm : ∀ x, 0 < m x)
    (f : Signal) : p.B (p.T f) = f := by
  exact spatial_one (spatial_comp p.inverse p.root
    (c := fun _ => 1) (fun x => inv_mul_cancel₀ (Real.sqrt_pos.mpr (hm x)).ne')) f

def weightedInner (m : Plane → ℝ) (f g : Signal) : ℂ :=
  ∫ x, (m x : ℂ) * inner ℂ (f x) (g x)

theorem weighted_inner (p : Weights m) (hm : ∀ x, 0 < m x) (f g : Signal) :
    Integrable (fun x => (m x : ℂ) * inner ℂ (f x) (g x)) ∧
    inner ℂ (p.T f) (p.T g) = weightedInner m f g := by
  have he : (fun x => inner ℂ (p.T f x) (p.T g x)) =ᵐ[volume]
      fun x => (m x : ℂ) * inner ℂ (f x) (g x) := by
    filter_upwards [p.root f,p.root g] with x hf hg
    change p.T g x * conj (p.T f x) = (m x : ℂ) * (g x * conj (f x))
    rw [hf,hg,map_mul,Complex.conj_ofReal]
    have ht : (Real.sqrt (m x) : ℂ)^2 = (m x : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (hm x).le]
    linear_combination (g x * conj (f x)) * ht
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (p.T f) (p.T g)).congr he,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he


/-- Fourier realization in cycles per unit length. -/
def free (h : ℝ) : Graph := spectralGraph
  (physicalFrame.toLinearIsometry : Coordinates (volume : Measure Plane))
  (fun ξ => ‖scaled h ξ‖^2)

def operator (p : Weights m) (h : ℝ) : Graph := sandwich (free h) p.B p.T

theorem free_positive (h : ℝ) : PositiveSA (free h) := by
  apply spectral_positiveSA physicalFrame.surjective
  · unfold scaled
    fun_prop
  · exact fun _ => sq_nonneg _

theorem operator_positive (p : Weights m) (hm : ∀ x, 0 < m x) (h : ℝ) :
    PositiveSA (operator p h) :=
  sandwich_positiveSA (free_positive h) (spatial_symmetric p.inverse)
    (spatial_symmetric p.root) (inverse_root p hm) (root_inverse p hm)

/-- Strong equation (-h²Δ - z m)u = f on the whole space. In
particular no outgoing real-axis solution is assumed to belong to L². -/
def stationary (m : Plane → ℝ) (h : ℝ) (z : ℂ) (u f : Signal) : Prop :=
  ∃ g, free h u g ∧ ∀ᵐ x ∂(volume : Measure Plane),
    g x = f x + z * (m x : ℂ) * u x

theorem sum_mass (p : Weights m) (hm : ∀ x, 0 < m x) (z : ℂ) (u f : Signal) :
    ∀ᵐ x ∂(volume : Measure Plane),
      (f + z • mass p u : Signal) x = f x + z * (m x : ℂ) * u x := by
  filter_upwards [Lp.coeFn_add f (z • mass p u),Lp.coeFn_smul z (mass p u),
    mass_action p hm u] with x ha hs ht
  simp only [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,ht,mul_assoc]

theorem stationary_iff (p : Weights m) (hm : ∀ x, 0 < m x)
    (h : ℝ) (z : ℂ) (u f : Signal) :
    stationary m h z u f ↔ operator p h (p.T u) (p.B f + z • p.T u) := by
  rw [operator,sandwich,inverse_root p hm,map_add,map_smul,root_inverse p hm]
  change stationary m h z u f ↔ free h u (f + z • mass p u)
  constructor
  · rintro ⟨g,hg,he⟩
    have e : g = f + z • mass p u := by
      apply Lp.ext
      filter_upwards [he, sum_mass p hm z u f] with x h₁ h₂
      exact h₁.trans h₂.symm
    rwa [← e]
  · exact fun hg => ⟨_,hg,sum_mass p hm z u f⟩

#print axioms spatial_map
#print axioms spatial_unique
#print axioms spatial_symmetric
#print axioms spatial_comp
#print axioms spatial_one
#print axioms choose_weights_measurable
#print axioms choose_weights
#print axioms weights_unique
#print axioms mass_action
#print axioms root_inverse
#print axioms inverse_root
#print axioms weighted_inner
#print axioms free_positive
#print axioms operator_positive
#print axioms sum_mass
#print axioms stationary_iff

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

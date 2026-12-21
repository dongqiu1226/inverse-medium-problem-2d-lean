import CnCut
import DiskMeasurement

/-!
TeX 139–168, 2035–2061. Forward takes the medium, the frequency,
the observation angle and the incident angle in that order. Both
angular integrals use the unnormalized arc measure dθ.

The classical assumptions below concern an arbitrary smooth positive
coefficient equal to one outside the unit disk at a fixed positive
frequency. Candidate reference in the paper is D. Colton and R. Kress,
Inverse Acoustic and Electromagnetic Scattering Theory, fourth edition,
DOI 10.1007/978-3-030-30351-8. The exact 2D statements and chapter
numbers are pending independent source verification.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Cut Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Optimality.AngularParity Helmholtz.Optimality.AngularParity.Disk

abbrev Forward := Medium → ℝ → ℝ → ℝ → ℂ

def error (F : Forward) (n m : Medium) (k : ℝ) :=
  Real.sqrt (∫ z : ℝ × ℝ, ‖F n k z.1 z.2 - F m k z.1 z.2‖^2 ∂ν.prod ν)

def Delta (F : Forward) (n m : Medium) (k₀ K : ℝ) :=
  sSup ((error F n m) '' Icc k₀ K)

def SmoothMedium (n : Medium) : Prop :=
  ContDiff ℝ ∞ n ∧ (∀ x, 0 < n x) ∧ ∀ x, 1 ≤ ‖x‖ → n x=1

def inc (k α : ℝ) (z : Plane) := turn (k * projection α z)

def laplace (u : Plane → ℂ) (z : Plane) :=
  iteratedDeriv 2 (fun t : ℝ ↦ u (z + t • (!₂[(1:ℝ),0] : Plane))) 0 +
  iteratedDeriv 2 (fun t : ℝ ↦ u (z + t • (!₂[(0:ℝ),1] : Plane))) 0

def HelmholtzEquation (n : Medium) (k : ℝ) (u : Plane → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧ ∀ z, laplace u z + (k:ℂ)^2 * (n z:ℂ) * u z = 0

def Sommerfeld (k : ℝ) (v : Plane → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, R ≤ ρ → ∀ β : ℝ,
    ‖(Real.sqrt ρ:ℂ) * (deriv (fun r : ℝ ↦ v (r • axis β)) ρ -
      Complex.I * (k:ℂ) * v (ρ • axis β))‖ < ε

def OutgoingSolution (n : Medium) (k α : ℝ) (u : Plane → ℂ) : Prop :=
  HelmholtzEquation n k u ∧ Sommerfeld k (u-inc k α)

/-- The remainder inside the outgoing spherical wave is uniform
in observation direction. It is not merely pointwise little-o. -/
def Pattern (k : ℝ) (v : Plane → ℂ) (A : ℝ → ℂ) : Prop :=
  ∃ rem : ℝ → ℝ → ℂ, ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
    ∀ ρ : ℝ, R ≤ ρ → ∀ β : ℝ, ‖rem ρ β‖ ≤ C/ρ ∧
    v (ρ • axis β) = turn (k*ρ)/(Real.sqrt ρ:ℂ) * (A β + rem ρ β)

/-- Physical forward map tested on the smooth subfamily. This
does not restrict the rough media allowed in other statements. -/
def Realizes (F : Forward) : Prop :=
  ∀ n, SmoothMedium n → ∀ k : ℝ, 0 < k → ∀ α : ℝ,
    ∃ u, OutgoingSolution n k α u ∧ Pattern k (u-inc k α) (fun β ↦ F n k β α)

def Wellposed : Prop :=
  ∀ n, SmoothMedium n → ∀ k : ℝ, 0 < k → ∀ α : ℝ,
    (∃! u, OutgoingSolution n k α u) ∧
    ∀ u, OutgoingSolution n k α u → ∃ A, Pattern k (u-inc k α) A

/-- Classical outgoing Green representation. H₀ is the free outgoing
Hankel profile. The diagonal value of green is fixed to zero. -/
def SourceFormula (H : Profile) : Prop :=
  ∀ n, SmoothMedium n → ∀ k : ℝ, 0 < k → ∀ α : ℝ, ∀ u,
    OutgoingSolution n k α u → ∀ z : Plane,
    let integrand := fun y : Plane ↦ green H k ‖z-y‖ * (((n y-1:ℝ):ℂ)*u y)
    Integrable integrand ∧ (u-inc k α) z = ∫ y : Plane, integrand y

theorem forward_exists (h : Wellposed) : ∃ F, Realizes F := by
  classical
  have he (n : Medium) (k α : ℝ) :
      ∃ A : ℝ → ℂ, SmoothMedium n → 0 < k →
        ∃ u, OutgoingSolution n k α u ∧ Pattern k (u-inc k α) A := by
    by_cases hs : SmoothMedium n ∧ 0 < k
    · obtain ⟨hu,hv⟩ := h n hs.1 k hs.2 α
      obtain ⟨u,hu⟩ := hu.exists
      obtain ⟨A,hA⟩ := hv u hu
      exact ⟨A,fun _ _ ↦ ⟨u,hu,hA⟩⟩
    · exact ⟨0,fun hn hk ↦ False.elim (hs ⟨hn,hk⟩)⟩
  choose A hA using he
  exact ⟨fun n k β α ↦ A n k α β,fun n hn k hk α ↦ hA n k α hn hk⟩

theorem turn_inverse (x : ℝ) : turn (-x) * turn x = 1 := by
  rw [← turn_add,neg_add_cancel,turn_zero]

def normalizedScatter (k : ℝ) (v : Plane → ℂ) (β ρ : ℝ) :=
  (Real.sqrt ρ:ℂ) * turn (-(k*ρ)) * v (ρ • axis β)

theorem pattern_limit {k : ℝ} {v : Plane → ℂ} {A : ℝ → ℂ}
    (h : Pattern k v A) (β : ℝ) :
    Tendsto (normalizedScatter k v β) atTop (𝓝 (A β)) := by
  obtain ⟨f,C,R,hC,hR,hr⟩ := h
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max R ((C+1)/ε),?_⟩
  intro ρ hρ
  obtain ⟨hr₀,hr₁⟩ := max_le_iff.mp hρ
  have hρ' := hR.trans_le hr₀
  obtain ⟨hb,he⟩ := hr ρ hr₀ β
  have hroot : (Real.sqrt ρ:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hρ').ne'
  have hh : normalizedScatter k v β ρ = A β + f ρ β := by
    rw [normalizedScatter,he]
    calc
      _ = turn (-(k*ρ)) * turn (k*ρ) * (A β + f ρ β) := by field_simp
      _ = _ := by rw [turn_inverse,one_mul]
  rw [dist_eq_norm,hh,add_sub_cancel_left]
  exact hb.trans_lt ((div_lt_iff₀ hρ').mpr (by nlinarith [(div_le_iff₀ hε).mp hr₁]))

theorem forward_unique (hw : Wellposed) {F G : Forward} (hF : Realizes F) (hG : Realizes G)
    {n : Medium} (hn : SmoothMedium n) {k : ℝ} (hk : 0 < k) : F n k = G n k := by
  funext β α
  obtain ⟨u,hu,hA⟩ := hF n hn k hk α
  obtain ⟨v,hv,hB⟩ := hG n hn k hk α
  have he := (hw n hn k hk α).1.unique hu hv
  rw [← he] at hB
  exact tendsto_nhds_unique (pattern_limit hA β) (pattern_limit hB β)

#print axioms forward_exists
#print axioms turn_inverse
#print axioms pattern_limit
#print axioms forward_unique

end Helmholtz.Direct.Acoustic
end

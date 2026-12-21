import Helmholtz.P1S4GreenIff

/-! Lemma 4.2, C. The graph below is the physical operator
m^(-1/2) (-h²Δ) m^(-1/2), with the Laplacian specified by its
L² Fourier multiplier. The graph identity fixes the resolvent
uniquely, independently of the auxiliary constant C. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct Real
namespace Helmholtz.P1S4Resolvent

def Laplacian (h : ℝ) (u z : State) : Prop :=
  ∀ᵐ ξ ∂volume, (energy h ξ:ℂ) * (𝓕 u : State) ξ = (𝓕 z : State) ξ

def Graph (m : Plane → ℝ) (h : ℝ) (g v : State) : Prop :=
  ∃ w z : State, (∀ᵐ x ∂volume, g x = (Real.sqrt (m x):ℂ) * w x) ∧
    (∀ᵐ x ∂volume, z x = (Real.sqrt (m x):ℂ) * v x) ∧ Laplacian h w z

variable {m : Plane → ℝ} {h c C : ℝ}

theorem shift (w z : State) (C h : ℝ) : Laplacian h w z ↔ ∀ᵐ ξ ∂volume,
    ((C + energy h ξ:ℝ):ℂ) * (𝓕 w : State) ξ = (𝓕 ((C:ℂ) • w + z) : State) ξ := by
  have he : 𝓕 ((C:ℂ) • w + z) = (C:ℂ) • (𝓕 w : State) + 𝓕 z := by
    change Lp.fourierTransformₗᵢ Plane ℂ _ = _
    rw [map_add,map_smul]
    rfl
  rw [he]
  unfold Laplacian
  apply eventually_congr
  filter_upwards [Lp.coeFn_add ((C:ℂ) • (𝓕 w : State)) (𝓕 z),
    Lp.coeFn_smul (C:ℂ) (𝓕 w : State)] with ξ h₁ h₂
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,add_mul,add_right_inj]

namespace Model
variable (L : Model m h c C)

theorem laplace_iff (f w : State) :
    Laplacian h w (L.M (f - L.M w)) ↔ L.R (L.M f) = w := by
  have he : (C:ℂ) • w + L.M (f-L.M w) = L.M f + L.V w := by
    rw [map_sub,L.mass_sq]
    abel
  rw [shift w _ C h,he,L.green_iff,L.action.eq L.upper]

theorem graph_iff (f g : State) : Graph m h g (f-g) ↔ L.J f = g := by
  constructor
  · rintro ⟨w,z,hg,hz,hl⟩
    have hg' : g = L.M w := by
      apply Lp.ext
      filter_upwards [hg,L.mass w] with x hx hy using hx.trans hy.symm
    have hz' : z = L.M (f-g) := by
      apply Lp.ext
      filter_upwards [hz,L.mass (f-g)] with x hx hy using hx.trans hy.symm
    rw [hz',hg',L.laplace_iff] at hl
    change L.M (L.R (L.M f)) = _
    rw [hl,hg']
  · rintro rfl
    let w := L.R (L.M f)
    change Graph m h (L.M w) (f - L.M w)
    exact ⟨w,L.M (f-L.M w),L.mass _,L.mass _,(L.laplace_iff _ _).mpr rfl⟩

theorem unique {c' C' : ℝ} (L' : Model m h c' C') : L.J = L'.J := by
  ext f : 1
  exact (L.graph_iff _ _).mp ((L'.graph_iff _ _).mpr rfl)

#print axioms laplace_iff
#print axioms graph_iff
#print axioms unique
end Model
#print axioms shift
end Helmholtz.P1S4Resolvent
end

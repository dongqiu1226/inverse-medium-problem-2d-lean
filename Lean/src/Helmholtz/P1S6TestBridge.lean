import Helmholtz.P1S6HankelKernel
import Helmholtz.P1S6WeakDomain

/-! Lemma 6.3, lines 2513–2555. Class C. The volume inverse and the free jump imply the weak homogeneous equation on every total field column. No pointwise differentiability of an L²-valued field is required. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

open TestSpace P1Flow P1Flow.Model
open scoped Real
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {τ ι : Type} {j d : τ → Waves μ}
  {Q L : Act (Waves μ)} {G : ℝ → Act (Waves μ)}
  {u : ℝ} {B₀ : ℂ → ℂ} {x : Regime}
  {p : C(Ω,ℂ)} {M : Model ℂ}
  {W : Op ℂ (Act (Waves μ))} {P D : CompOp ℂ (Act (Waves μ))}

omit [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ] in
theorem self_perturbation (hl : L† = L) (hq : Q† = Q) (u : ℝ) :
    (L + u • Q)† = L + u • Q := by
  have hh : u • Q = (u:ℂ) • Q := by
    ext1 v
    exact (Complex.coe_smul u (Q v)).symm
  rw [hh,map_add,map_smulₛₗ,Complex.conj_ofReal,hl,hq]

theorem test_bridge (b : HilbertBasis ι ℂ (Waves arc))
    (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
    (bg : M.Background) (hd : DenseRange (embed μ))
    (hj : DenseRange j) (hf : Inverse j d F)
    (hB : Normalized B₀)
    (hi : Integrable (Function.uncurry (radial p x.h B₀)) (μ.prod μ))
    (hF : Represents μ F (radial p x.h B₀))
    {U : Columns ι (Waves μ)} (hu : includeHS b U = incident μ p x.h⁻¹)
    (hl : L† = L) (hq : Q† = Q)
    (hg : ∀ y, G u y = F (y + (L+u • Q) (G u y)))
    (hb : |u| ≤ (x.N^3)⁻¹)
    (ht : OnTests j d (L+u • Q) x.h (input M.p 0 (atParam x u hb)) W P D) (r : ℕ) :
    scalarDomain M lee e W P D (atParam x u hb) r (columnTotal b G Q L U u) := by
  have hr := hF
  rw [radial_eq p x.h B₀ x.hp hB] at hr
  have hh := free_jump μ p x.h⁻¹ hd (radial_integrable p x.h B₀ hi)
    (radial_symmetry p x.h B₀) hr
  have hc : (↑(x.h⁻¹) : ℂ)^2 * gamma ≠ 0 := by
    have hp : x.h ≠ 0 := x.hp.ne'
    have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold gamma
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hp)))
      (div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hπ))
  exact recover_domain lee e bg hj hf (self_perturbation hl hq u) ht
    (volume_columns b hf (self_perturbation hl hq u) hc hh hu hg) r

#print axioms self_perturbation
#print axioms test_bridge
end Helmholtz.Instability.P1HS


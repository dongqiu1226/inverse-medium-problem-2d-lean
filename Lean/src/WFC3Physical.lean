import WFC3Lens
import WFC3Jacobi
import WFC3Medium
import WFC3Ray

/-! TeX 2230–2249. Real media in Data.Medium with the same signed
amplitude as in P1Flow. Geometry holds simultaneously on |b| ≤ N⁻³. -/
noncomputable section
open Set Filter Helmholtz.Data
open Helmholtz.Instability.P1Flow
open scoped ContDiff Topology
namespace Helmholtz.Instability.Strip

/-- Canonical momenta for the unit speed metric n dx². -/
def UnitRay (n : Medium) (x : ℝ → Plane) : Prop :=
  ∃ p q : ℝ → Plane, Optical n.n x p q (fun t => (n.n (x t))⁻¹)

def EmbeddedRays (n : Medium) : Prop :=
  ∀ x, UnitRay n x → Topology.IsEmbedding x ∧
    (‖x 0‖ ≤ 1 → ∀ t : ℝ, 5 ≤ |t| → 1 < ‖x t‖)

def Conjugate (n : Medium) : Prop := AxisConjugate (fun x y => n.n !₂[x,y])

theorem rays_of_small {n : Medium} (h : Model.SmallProfile n.n) : EmbeddedRays n := by
  rintro x ⟨p,q,hp⟩
  exact hp.embedding_escape
    ⟨fun z => ⟨(h.range z).1.le,(h.range z).2⟩,h.radial,h.small,
      fun _ hz => h.outside hz.le⟩

theorem free_small : Model.SmallProfile (fun _ : Plane => 1) := by
  constructor
  · exact contDiff_const
  · simp
  · intro z; norm_num
  · intro z; norm_num
  · intro z; norm_num

namespace LensData
variable {R P : ℕ} (h : LensData R P)

theorem axis_zero : ∀ᶠ y : ℝ in 𝓝 0, ∀ x : ℝ, h.model.χ !₂[x,y] = 0 := by
  have h₀ : |(0:ℝ)| < h.W/16 := by rw [abs_zero];exact div_pos h.W_pos (by norm_num)
  filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds h₀)] with y hy
  intro x
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  exact (not_le_of_gt (show |y| < h.W/16 from hy)) (copies_region R h.W_pos hz).2.1

theorem conjugate (N b : ℝ) :
    AxisConjugate (fun x y => h.model.sampleCoefficient N b !₂[x,y]) := by
  apply conjugate_near_axis (a := 0) (frequency_pos R)
  intro t ht
  rw [half_length] at ht
  have hs : 0+t ∈ Ioo (-(1/4:ℝ)) (1/4) :=
    ⟨by linarith [ht.1],by linarith [ht.2,(spacing_bound R).2]⟩
  have h₀ : |(0:ℝ)| < h.W := by rw [abs_zero]; exact h.W_pos
  filter_upwards [h.axis_zero,continuous_abs.continuousAt.eventually (Iio_mem_nhds h₀)]
    with y hy hy'
  filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
  rw [Model.sampleCoefficient,medium,Model.Q,ripple,hy x,zero_mul,mul_zero,add_zero]
  exact h.profile_eq (z:=!₂[x,y]) hx (le_of_lt hy')

theorem profiles :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      Model.SmallProfile (h.model.sampleCoefficient N b) :=
  h.model.small_profiles h.background_ok h.lens_inside
    (fun z => (h.small z).2.trans (by norm_num))

theorem twins :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℝ, A ≤ N → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      ∃ plus minus : Medium,
        plus.n = h.model.sampleCoefficient N b ∧ minus.n = h.model.sampleCoefficient N (-b) ∧
        Model.SmallProfile plus.n ∧ Model.SmallProfile minus.n ∧
        EmbeddedRays plus ∧ EmbeddedRays minus ∧ Conjugate plus ∧ Conjugate minus ∧
        energyError plus minus = 2 * |b| * ‖h.model.rippleL2 N‖ := by
  obtain ⟨A,hA,hs⟩ := h.profiles
  refine ⟨A,hA,fun N hn b hb => ?_⟩
  have hp := hs N hn b hb
  have hm := hs N hn (-b) (by rw [abs_neg];exact hb)
  exact ⟨hp.realize,hm.realize,rfl,rfl,hp,hm,rays_of_small hp,rays_of_small hm,
    h.conjugate N b,h.conjugate N (-b),h.model.signed_gap N b hp hm⟩

#print axioms axis_zero
#print axioms conjugate
#print axioms profiles
#print axioms twins
end LensData
#print axioms rays_of_small
#print axioms free_small
end Helmholtz.Instability.Strip
end

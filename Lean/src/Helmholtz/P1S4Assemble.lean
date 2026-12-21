import Helmholtz.P1S4Config

/-! Lemma 4.7, C. Use a finite family of physical box kernels.
The volume and all row and mask constants are chosen before the
requested decay order. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.P1Path
open Helmholtz.P1S4Reference Helmholtz.P1S4Mask Helmholtz.P1S4Box
namespace Helmholtz.P1S4RawProp

variable {Z B : Set Phase} {Ω : Set Plane} {Φ : Flow} {T R l d r ρ : ℝ}

def restrict (S : Set Plane) (hs : S ⊆ Ω) {h U G : ℝ}
    (P : Piece Z B T Φ Ω r h ρ U G) : Piece Z B T Φ S r h ρ U G where
  z := P.z
  w := P.w
  t := P.t
  inside := P.inside
  L := P.L
  N := P.N
  K := P.K
  coefficient := P.coefficient
  size := P.size
  kernels := P.kernels
  spectral := P.spectral
  travel := fun a ha y hy => P.travel a (hs ha) y (hs hy)

theorem assemble {ι : Type} [Fintype ι] (K : ι → Config Z B Ω Φ T R l d r ρ)
    (hw : Window Φ R T l r d) (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r)
    (hk : IsCompact Ω) (S : Set Plane) (hs : S ⊆ Ω)
    {p : ℕ} (hp : 2 ≤ p) (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i x (t : Times), (∀ j, |t j| ≤ T) →
      ∀ α : ℂ, ‖α‖ ≤ C*(h^p)⁻¹ →
      ∃ F : Piece Z B T Φ S r h ρ (A*(h^(5*p))⁻¹) (D*h^N),
        ∀ q v, (K i).value h x t α q v = F.value q v := by
  obtain ⟨A,hA,h₁⟩ := finite (R:=fun i => (K i).Adapted)
    (fun i => (K i).localize hw hT hl hr hk)
  let B₀ := max (max 1 (volume.real Ω)) (max A C)
  have hB : 1 ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hb := zero_lt_one.trans_le hB
  refine ⟨B₀^5,by positivity,?_⟩
  intro N
  obtain ⟨D,hD,h₂⟩ := h₁ (N+4*p)
  refine ⟨B₀^4*D,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),h₂] with h hh h₀ h₃ i x t ht α hα
  have hh' : 0 < h := hh
  have hone := (show h < 1 from h₀).le
  let U := B₀*(h^p)⁻¹
  let G := D*h^(N+4*p)
  have hu : B₀ ≤ U := le_mul_of_one_le_right hb.le
    ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hh'.le hone))
  have hu' : A*(h^2)⁻¹ ≤ U := power hh' hone hp hA.le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hα' : ‖α‖ ≤ U := hα.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  have ho : volume.real Ω ≤ U := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  obtain ⟨F,hF⟩ := h₃ U G hu' le_rfl i x t ht α hα' (hB.trans hu) ho
    (by unfold G; positivity)
  obtain ⟨he₁,he₂⟩ := rescale (A:=B₀) (D:=D) hh' p N
  rw [← he₁,← he₂]
  exact ⟨restrict S hs F,hF⟩

#print axioms restrict
#print axioms assemble
end Helmholtz.P1S4RawProp
end

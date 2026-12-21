import WFC0Jets
import WFC0Samples
import WFC3Contrast
import WFC3Physical

/-! One realization for both diagonal arguments. HSpace is the L² space
of weighted Fourier transforms. Conjugacy is witnessed by a Jacobi field
of the optical metric along its unit speed equator. -/
noncomputable section
open Filter Set Helmholtz.Data Helmholtz.Instability
open Helmholtz.Instability.Strip
namespace Helmholtz.Critical.WFC0

def actual : Model HSpace where
  free := free_small.realize
  free_eq := fun _ => rfl
  contrast := Strip.contrast
  free_zero := contrast_free (fun _ => rfl)
  cj := cj
  cj_nonneg := cj_nonneg
  unitRay := UnitRay
  conjugate := Conjugate

variable {ε : ℝ}

theorem small_of_profile {n : Medium} (he : 0 < ε)
    (hp : P1Flow.Model.SmallProfile n.n) (h : ‖Strip.contrast n‖ < ε/4)
    (h₁ : ∀ z, |n.n z - 1| ≤ ε/4 ∧ ‖fderiv ℝ n.n z‖ ≤ ε/4) :
    small actual ε n := by
  refine ⟨hp.smooth,hp.compact,fun z => ⟨(hp.range z).1,(hp.range z).2,hp.radial z⟩,?_⟩
  have h₂ := cj_one actual.free_eq (fun z => (h₁ z).1) (fun z => (h₁ z).2)
  change ‖Strip.contrast n‖ + cj 1 n actual.free < ε
  linarith

theorem free_ready (he : 0 < ε) :
    small actual ε actual.free ∧ rays actual 5 actual.free := by
  refine ⟨small_of_profile he free_small ?_ ?_,rays_of_small free_small⟩
  · rw [contrast_free actual.free_eq,norm_zero]
    positivity
  · intro z
    change |(1:ℝ)-1| ≤ ε/4 ∧ ‖fderiv ℝ (fun _ : Plane => (1:ℝ)) z‖ ≤ ε/4
    simp only [sub_self,abs_zero,fderiv_const_apply,norm_zero]
    constructor <;> positivity

abbrev Pair (ε : ℝ) := Twins actual ε 5

variable {R P : ℕ} (h : LensData R P)

def Tiny (η : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
    ∀ n : Medium, n.n = h.model.sampleCoefficient N b →
    ‖Strip.contrast n‖ < η ∧ ∀ z, |n.n z - 1| ≤ η ∧ ‖fderiv ℝ n.n z‖ ≤ η

def Matches (N a : ℝ) (x : Pair ε) : Prop :=
  x.val.1.n = h.model.sampleCoefficient N a ∧
  x.val.2.n = h.model.sampleCoefficient N (-a)

theorem realized {η : ℝ} (he : 0 < ε) (hle : η ≤ ε/4) (ht : Tiny h η) :
    ∀ᶠ N : ℝ in atTop, ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      ∀ n : Medium, n.n = h.model.sampleCoefficient N b →
        admissible actual ε 5 n ∧ ‖actual.contrast n‖ < η := by
  obtain ⟨A,hA,hp⟩ := h.profiles
  filter_upwards [ht,eventually_ge_atTop A] with N hn hN
  intro b hb n heq
  obtain ⟨hc,h₁⟩ := hn b hb n heq
  have hs : P1Flow.Model.SmallProfile n.n := by rw [heq]; exact hp N hN b hb
  refine ⟨⟨small_of_profile he hs (hc.trans_le hle) (fun z =>
    ⟨(h₁ z).1.trans hle,(h₁ z).2.trans hle⟩),rays_of_small hs,?_⟩,hc⟩
  change Conjugate n
  rw [Conjugate,heq]
  exact h.conjugate N b

theorem background (he : 0 < ε) (ht : Tiny h (ε/4)) :
    ∃ n₀ : Medium, admissible actual ε 5 n₀ ∧
      ∀ z, n₀.n z = 1 + h.model.r z := by
  obtain ⟨A,hA,hp⟩ := h.profiles
  obtain ⟨N,hn,hN⟩ := ((realized h he le_rfl ht).and (eventually_ge_atTop A)).exists
  have hpos : 0 < N := lt_of_lt_of_le (by linarith : (0:ℝ) < A) hN
  have hb : |(0:ℝ)| ≤ (N^3)⁻¹ := by rw [abs_zero]; positivity
  let n₀ := (hp N hN 0 hb).realize
  refine ⟨n₀,(hn 0 hb n₀ rfl).1,fun z => ?_⟩
  change 1 + h.model.r z + 0 * h.model.Q N z = _
  ring

#print axioms small_of_profile
#print axioms free_ready
#print axioms realized
#print axioms background
end Helmholtz.Critical.WFC0
end


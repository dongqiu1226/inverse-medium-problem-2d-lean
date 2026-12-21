import WFC2Evolution
import WFC2Growth

/-! TeX 2490–2510, 2586–2604, C. Uniform threshold for the common
generator, scattering jets and physical endpoint inequality. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (F : ℝ → DiskOp)
    {B : ℂ → ℂ}

theorem disk_star : StarModule ℝ (Act (Waves arc)) :=
  ⟨fun r A => by
    rw [star_trivial r,← algebraMap_smul ℂ r,← algebraMap_smul ℂ r,star_smul]
    simp⟩

def JointJets (N k : ℝ) : Prop :=
  ∀ j : ℕ, ContDiffAt ℝ j (fun b => star (commonScatter M F N k b)) 0 ∧
    ContDiffAt ℝ j (deriv (commonScatter M F N k)) 0 ∧
    includeHS basis (iteratedDeriv j (commonGenerator basis M F N k) 0) =
      iteratedDeriv j ((fun b => star (commonScatter M F N k b)) *
        deriv (commonScatter M F N k)) 0

set_option maxHeartbeats 2400000 in
theorem joint_slab (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k)) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, 1 ≤ k →
      JointJets basis M F N k ∧ ∀ (A : Forward) (m n : Medium) (a : ℝ),
        0 < a → a ≤ (N^3)⁻¹ →
        PlaneReadout M N k (F k) a (A m k) → PlaneReadout M N k (F k) (-a) (A n k) →
        ∀ d : ℕ, Evolution (commonGenerator basis M F N k) d a k (Real.sqrt (2*π))
          (mismatch A m n k) := by
  obtain ⟨N₀,hN₀,hprofile⟩ := M.profile_margin bg hb
  refine ⟨N₀,hN₀,?_⟩
  intro N hn k hk
  have hN := hN₀.trans hn
  have hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u) :=
    fun u h => hprofile N hn u (le_of_lt h)
  obtain ⟨hr,hd⟩ := hf k hk
  obtain ⟨f,hs⟩ := canonical basis M N (inv_pos.mpr (zero_lt_one.trans_le hk))
    (inv_le_one_of_one_le₀ hk) hj hu hr hd hv
  let S := commonScatter M F N k
  let G := commonGenerator basis M F N k
  have heq (u : ℝ) (h : u ∈ opened N) : G =ᶠ[𝓝 u] f :=
    common_eq basis M F (N:=N) (k:=k) (f:=f) (fun v hv' => (hs v hv').2.2.2.1) h
  have gen (u : ℝ) (h : u ∈ opened N) :
      includeHS basis (G u) = star (S u) * deriv S u := by
    rw [(heq u h).self_of_nhds]
    exact (hs u h).2.2.2.1
  have smooth (u : ℝ) (h : u ∈ opened N) (j : ℕ) :
      DifferentiableAt ℝ (iteratedDeriv j G) u := by
    have e : iteratedDeriv j G =ᶠ[𝓝 u] iteratedDeriv j f := by
      filter_upwards [(opened_open N).mem_nhds h] with v hv'
      exact (heq v hv').iteratedDeriv_eq j
    exact (((hs u h).2.2.2.2 j).hasDerivAt.congr_of_eventuallyEq e).differentiableAt
  constructor
  · have hn' : 0 < N := zero_lt_one.trans_le hN
    have hz := (opened_open N).mem_nhds (opened_mem N 0 hN (by rw [abs_zero]; positivity))
    have hS (j : ℕ) : ContDiffAt ℝ j S 0 := by
      have hh : ContDiffOn ℝ j S (opened N) := by
        apply (contDiffOn_const (c:=(1 : Act (Waves arc))) |>.add
          ((includeHS basis).contDiff.comp_contDiffOn
            (matrixHS_smooth basis M N k (F k) hk hd hv j))).congr
        intro u _
        change S u = 1 + includeHS basis (matrixHS basis M N k (F k) u)
        rw [matrixHS_eq,add_comm,sub_add_cancel] <;> rfl
      exact hh.contDiffAt hz
    intro j
    let : StarModule ℝ (Act (Waves arc)) := disk_star
    let C := (starL' ℝ : Act (Waves arc) ≃L[ℝ] Act (Waves arc)).toContinuousLinearMap
    refine ⟨C.contDiff.contDiffAt.comp 0 (hS j),(hS (j+1)).derivWithin (by simp),?_⟩
    have h : (fun u => includeHS basis (G u)) =ᶠ[𝓝 (0:ℝ)]
        (fun u => star (S u)) * deriv S :=
      by filter_upwards [hz] with u hu' using gen u hu'
    exact (differentiate (includeHS basis)
      ((jets_smooth (opened_open N) smooth j).contDiffAt hz)).symm.trans (h.iteratedDeriv_eq j)
  · intro A m n a ha ha' hm hn' d
    apply disk_evolution basis M N k (F k) hN hk hd hv G _ A m n a ha ha' hm hn' d
    intro u hu'
    exact ⟨(hs u hu').1,(hs u hu').2.1,(hs u hu').2.2.1,gen u hu',smooth u hu'⟩

#print axioms disk_star
#print axioms JointJets
#print axioms joint_slab
end Cone
end Helmholtz.Instability.P1HS

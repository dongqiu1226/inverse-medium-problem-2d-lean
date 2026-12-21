import WFC1Edge
import WFC1Slab
import WFC1DiskChannel
import Helmholtz.P1Born

/-! Section 6.2. Use the same optical medium, field, kernel and slab
as in 6.3. The as yet unproved estimates on individual local waves and
the remaining cone are displayed separately. No variation or estimate
on a sum of axial words is an assumption. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Strip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)
    {B : ℂ → ℂ}

def diskTests (M : Model ℂ) (k : ℝ) (G : DiskOp) (x : Angle) :=
  testing k⁻¹ gamma (total M G k⁻¹ (x+az π))

def LocalWindow : Prop :=
  let M := diskModel h.model
  ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
    ∃ C E N₀ : ℝ, 1 ≤ C ∧ 0 < E ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j),
    (∀ i < 2^r, ‖(multipliers N (disk_pieces h) i).comp
      ((R M (F k)).restrictScalars ℝ)‖ ≤ C*N^(3*j)) ∧
    ∀ x y, ‖probeAt M k (F k) x‖ ≤ C*N^(3*j) ∧
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ‖readTerm M N k (F k) n x (offAxis M k (F k) A (q false) (q true) y)‖ ≤ E*N^(-a) ∧
      ∀ rev, LocalEstimates r k (fun i => waveOp area coordinates (disk_pieces h i) N)
        (R M (F k)) (diskTests M k (F k) x)
        (projected M A (q rev) (F k) k⁻¹ y) n rev (E*N^(-a))

set_option maxHeartbeats 2600000 in
theorem odd_on_disk (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (hw : LocalWindow h F A q) :
    OddVariationsGoal r (commonScatter (diskModel h.model) F)
      (includeHS (Y := Waves arc) basis) := by
  let M := diskModel h.model
  obtain ⟨bg,hb,_⟩ := disk_margin h
  obtain ⟨N₁,hN₁,hprof⟩ := M.profile_margin bg hb
  refine odd_of_steps (X:=Waves area) (Y:=GlobalWave) arc basis r (commonScatter M F)
    (fun N k => matrix M N k (F k)) ?_
  intro j hj a ha
  obtain ⟨C,E,N₀,hC,hE,hN₀,hdata⟩ := hw j hj a ha
  have hpow : (1:ℝ) ≤ ((2^r:ℕ):ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=r))
  refine ⟨C,((2^r:ℕ):ℝ)*E,max N₀ N₁,hC,by positivity,hN₀.trans (le_max_left _ _),?_⟩
  intro N hen k hkn
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hen
  have hn := hN₀.trans hn₀
  have hk : 1 ≤ k := (one_le_pow₀ hn).trans hkn.1
  obtain ⟨hr,hg⟩ := hf k hk
  have hv : ∀ b ∈ opened N, GPSProfile (M.profileV N b) :=
    fun b h => hprof N hn₁ b (le_of_lt h)
  obtain ⟨hop,hxy⟩ := hdata N hn₀ k hkn
  refine ⟨opened N,field M N (F k),multipliers N (disk_pieces h),pert M N,
    (baseOp area coordinates M).restrictScalars ℝ,beam k,
    ⟨probeAt M k (F k),probe_cont M k (F k)⟩,opened_open N,
    opened_mem N 0 hn (by rw [abs_zero];positivity),patch_sum M N (disk_sum h N),
    physical_resolvent M N k (F k) hk hg hv,
    response M N k (F k) bg hb hk hn hg hu hr hv,?_,?_,?_⟩
  · intro t ht g
    rw [commonScatter,scatter,inv_inv,stationary,add_sub_cancel_left,smul_apply]
    exact sandwich_ae k (sourceOp (physicalV M N t) (mediumGreen M N (F k) t))
      ((k:ℂ)^2 * gamma) g
  · rw [field_zero]
    exact hop
  intro x y
  obtain ⟨hB,hx⟩ := hxy x y
  refine ⟨hB,fun rev => projected M A (q rev) (F k) k⁻¹ y,
    offAxis M k (F k) A (q false) (q true) y,?_,?_⟩
  · rw [perturbed_field,totalBeam_zero,offAxis,add_comm _ (_ - _),sub_add_cancel]
  intro n ho hl
  obtain ⟨hoff,hlocal⟩ := hx n ho hl
  have he : 0 ≤ E*N^(-a) := by positivity
  rw [field_zero,mul_assoc]
  refine ⟨hoff.trans (le_mul_of_one_le_left he hpow),?_⟩
  intro rev
  exact ⟨_,_,_,_,_,edge_steps _ _ _ _ _ _ _ _ _ he (hlocal rev)⟩

#print axioms odd_on_disk
end Helmholtz.Instability.P1HS.Cone.WFC1


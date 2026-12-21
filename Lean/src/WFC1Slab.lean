import WFC1Born
import WFC1Split
import WFC2Growth

/-! Section 6.2. The same two physical cone kernels and the remaining
off-axis field control the positive derivatives of the stationary matrix
of 6.3, with unnormalized arc measure in both variables. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ENNReal Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable (M : Model ℂ) (N k : ℝ) (F : DiskOp) {B : ℂ → ℂ}

theorem probe_cont : Continuous (probeAt M k F) := by
  have ht : Continuous (total M F k⁻¹) :=
    (beam (k⁻¹)⁻¹).continuous.add ((R M F).continuous.comp
      ((baseOp area coordinates M).continuous.comp (beam (k⁻¹)⁻¹).continuous))
  have hs := star_cont.comp (ht.comp (continuous_id.add (continuous_const (y:=az π))))
  exact (ContinuousLinearMap.restrictScalarsL ℂ (Waves area) ℂ ℝ ℝ).continuous.comp
    ((continuous_const (y:=((k⁻¹)^2)⁻¹)).smul ((continuous_const (y:=gamma)).smul
      ((innerSL ℂ).continuous.comp hs)))

theorem angular_smooth (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hg : GPSDirect k⁻¹ F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates k⁻¹ B))
    (hv : ∀ b ∈ opened N, GPSProfile (M.profileV N b)) (n : ℕ) :
    ContDiffAt ℝ n (matrix M N k F) 0 := by
  have h₀ := opened_mem N 0 hN (by rw [abs_zero]; positivity)
  exact (kernel_smooth (field M N F) (pert M N)
    ((baseOp area coordinates M).restrictScalars ℝ) (beam k)
    ⟨probeAt M k F,probe_cont M k F⟩ (matrix M N k F) (opened_open N)
    (physical_resolvent M N k F hk hg hv)
    (response M N k F bg hb hk hN hg hu hf hv) n).contDiffAt ((opened_open N).mem_nhds h₀)

theorem patch_sum {r : ℕ} {P : ℕ → Model ℂ}
    (hq : ∀ z, M.Q N z = ∑ i ∈ Finset.range (2^r), (P i).Q N z) :
    pert M N = patchSum (2^r) (multipliers N P) := by
  have hh : waveValue coordinates M N =
      ∑ i ∈ Finset.range (2^r), waveValue coordinates (P i) N := by
    ext1 x
    rw [ContinuousMap.sum_apply]
    change ((M.Q N (coordinates x)) : ℂ) =
      ∑ i ∈ Finset.range (2^r), (((P i).Q N (coordinates x)) : ℂ)
    rw [hq,Complex.ofReal_sum]
  unfold pert patchSum multipliers waveOp pointwise
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range,hh,map_sum,map_sum]
  exact (map_sum (ContinuousLinearMap.restrictScalarsL ℂ (Waves area) (Waves area) ℝ ℝ)
    _ _)

def offAxis (A : Op ℂ LocalOp) (p q : Slice ℂ) (y : Angle) :=
  total M F k⁻¹ y - (projected M A p F k⁻¹ y + projected M A q F k⁻¹ y)

def coneKernel (A : Op ℂ LocalOp) (p : Slice ℂ) (P : ℕ → Model ℂ) (r n : ℕ) :=
  pathKernel M A F k⁻¹ N p P gamma (allVisits (2^r) (n+1)).toFinset

def readTerm (n : ℕ) (x : Angle) :=
  ((probeAt M k F x).comp (pert M N)).comp ((((R M F).restrictScalars ℝ).comp (pert M N))^n)

theorem read_projected (A : Op ℂ LocalOp) (p : Slice ℂ) {P : ℕ → Model ℂ} {r : ℕ}
    (hq : ∀ z, M.Q N z = ∑ i ∈ Finset.range (2^r), (P i).Q N z)
    (n : ℕ) (x y : Angle) :
    readTerm M N k F n x (projected M A p F k⁻¹ y) =
      coneKernel M N k F A p P r n (x + az π) y := by
  rw [coneKernel,full_kernel,readTerm,patch_sum M N hq]
  rfl

set_option maxHeartbeats 2000000 in
theorem physical_split {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (A : Op ℂ LocalOp) (p q : Slice ℂ) (P : ℕ → Model ℂ) (r n : ℕ)
    (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hk : 1 ≤ k) (hN : 1 ≤ N) (hg : GPSDirect k⁻¹ F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates k⁻¹ B))
    (hv : ∀ b ∈ opened N, GPSProfile (M.profileV N b))
    (hq : ∀ z, M.Q N z = ∑ i ∈ Finset.range (2^r), (P i).Q N z)
    {ε : ℝ} (he : 0 ≤ ε)
    (hoff : ∀ x y, ‖readTerm M N k F n x (offAxis M k F A p q y)‖ ≤ ε) :
    ∃ v : Columns ι (Waves arc), includeHS basis v =
      iteratedDeriv (n+1) (scatter M N k⁻¹ F) 0 ∧
      ‖v‖ ≤ ((n+1).factorial : ℝ) *
        (‖kernelMap arc basis (coneKernel M N k F A p P r n)‖ +
          ‖kernelMap arc basis (coneKernel M N k F A q P r n)‖ + 2*π*ε) := by
  have hs (t : ℝ) : includeHS basis (kernelMap arc basis (matrix M N k F t)) =
      scatter M N k⁻¹ F t - 1 := by
    simpa only [matrixHS,one_mul,matrix] using matrixHS_eq basis M N k F t
  refine split_jet basis (angular_smooth M N k F bg hb hk hN hg hu hf hv (n+1))
    hs _ _ he ?_
  intro x y
  rw [angular_born M N k F bg hb hk hN hg hu hf hv,
    ← read_projected M N k F A p hq,← read_projected M N k F A q hq]
  change ‖((n+1).factorial : ℝ) • readTerm M N k F n x (total M F k⁻¹ y) -
    ((n+1).factorial : ℝ) • _‖ ≤ _
  rw [← smul_sub,← map_add,← map_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hoff x y) (by positivity)

#print axioms probe_cont
#print axioms angular_smooth
#print axioms patch_sum
#print axioms read_projected
#print axioms physical_split
end Helmholtz.Instability.P1HS.Cone.WFC1


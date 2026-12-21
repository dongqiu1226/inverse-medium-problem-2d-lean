import P1S6GeneratorStatement

/-! TeX 2489–2513 and 2586–2604, C. One HS-valued logarithmic derivative
for all derivative orders. The inverse on the range of the inclusion is
only evaluated where an explicit lift is proved. No choice of frequency,
amplitude or order changes the scattering operator. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model P1Flow.Cutoff TestSpace
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {ι : Type} (basis : HilbertBasis ι ℂ (Waves arc)) (M : Model ℂ)
  (F : ℝ → DiskOp)

def commonScatter (N k : ℝ) := scatter M N k⁻¹ (F k)

def commonGenerator (N k u : ℝ) : Columns ι (Waves arc) :=
  Function.invFun (includeHS (Y:=Waves arc) basis)
    (star (commonScatter M F N k u) * deriv (commonScatter M F N k) u)

theorem common_eq {N k : ℝ} {f : ℝ → Columns ι (Waves arc)}
    (hs : ∀ u ∈ opened N, includeHS basis (f u) =
      star (commonScatter M F N k u) * deriv (commonScatter M F N k) u)
    {u : ℝ} (hu : u ∈ opened N) :
    commonGenerator basis M F N k =ᶠ[𝓝 u] f := by
  filter_upwards [(opened_open N).mem_nhds hu] with v hv
  rw [commonGenerator,← hs v hv]
  exact Function.leftInverse_invFun (faithful basis) (f v)

variable {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
  (A : Op ℂ (Act (Waves area))) (P D : CompOp ℂ (Act (Waves area)))

theorem free_family (hfree : DirectFamily B) :
    ∃ J : ℝ → DiskOp, ∀ k : ℝ, 1 ≤ k →
      Represents area (J k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (J k) := by
  have h (k : ℝ) : ∃ J : DiskOp, 1 ≤ k →
      Represents area J (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ J := by
    by_cases hk : 1 ≤ k
    · obtain ⟨J,hJ⟩ := hfree k⁻¹ (inv_pos.mpr (zero_lt_one.trans_le hk))
        (inv_le_one_of_one_le₀ hk)
      exact ⟨J,fun _ => hJ⟩
    · exact ⟨0,fun h' => (hk h').elim⟩
  exact Classical.axiomOfChoice h

include lee in
set_option maxHeartbeats 2000000 in
theorem common_growth (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (hw' : Position area coordinates A) (hd : WeylDefinitions A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (kMin : ℝ) : GeneratorGrowthGoal kMin (commonGenerator basis M F) := by
  intro m
  obtain ⟨K,hK,_⟩ := profile_mask nearDiagonal
  obtain ⟨N₀,C,hN,hC,L,h⟩ := generator_slab basis M lee e A P D bg hb hl hr hz hK
    radius_le (hw K hK) hw' hd hB hj hu m
  refine ⟨L,C,N₀,hC,hN,?_⟩
  intro N hn k hk u hub
  have hk' := (le_max_left _ _).trans hk
  obtain ⟨f,hs,he⟩ := h N k hn hk' (F k) (hf k hk').1 (hf k hk').2
  have hlocal := common_eq basis M F (k:=k) (f:=f)
    (fun v hv => (hs v hv).2.2.2.1) (opened_mem N u (hN.trans hn) hub)
  rw [hlocal.iteratedDeriv_eq m]
  exact he u hub

#print axioms commonScatter
#print axioms commonGenerator
#print axioms common_eq
#print axioms free_family
#print axioms common_growth
end Cone
end Helmholtz.Instability.P1HS
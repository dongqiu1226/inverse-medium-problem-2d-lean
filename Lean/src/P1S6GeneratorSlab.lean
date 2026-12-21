import P1S6Canonical

/-! Section 6, lines 2281–2295, 2490–2583, C. The uniform quantitative bound on a common smooth logarithmic derivative for every real k≥1 and every b in the entire closed slab. No relation between k and N is imposed. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Model P1Flow.Cutoff TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} (b : HilbertBasis ι ℂ (Waves arc))
  {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) (e : OrthonormalBasis (Fin 2) ℝ ℂ)
  (A : Op ℂ (Act (Waves area))) (P D : CompOp ℂ (Act (Waves area)))

include lee in
set_option maxHeartbeats 2600000 in
theorem generator_slab (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hk : Realizes volume (density χ) K) (hc' : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hw' : Position area coordinates A)
    (hd : WeylDefinitions A P D) (hB : Hankel.Outgoing B) (hj : Normalized B)
    (hu : Fundamental B) (m : ℕ) :
    ∃ N₀ C : ℝ, 1 ≤ N₀ ∧ 0 < C ∧ ∃ L : ℕ, ∀ N k : ℝ, N₀ ≤ N → 1 ≤ k →
    ∀ F : DiskOp, Represents area F (radial coordinates k⁻¹ B) → GPSDirect k⁻¹ F →
    ∃ f : ℝ → Columns ι (Waves arc),
      (∀ u ∈ opened N, DifferentiableAt ℝ (scatter M N k⁻¹ F) u ∧
        star (scatter M N k⁻¹ F u) * scatter M N k⁻¹ F u = 1 ∧
        scatter M N k⁻¹ F u * star (scatter M N k⁻¹ F u) = 1 ∧
        includeHS b (f u) = star (scatter M N k⁻¹ F u) * deriv (scatter M N k⁻¹ F) u ∧
        ∀ j : ℕ, DifferentiableAt ℝ (iteratedDeriv j f) u) ∧
      ∀ u : ℝ, |u| ≤ (N^3)⁻¹ → ‖iteratedDeriv m f u‖ ≤ C*k^(3/2:ℝ)*N^L := by
  obtain ⟨R,hR,hprofile⟩ := M.profile_margin bg hb
  obtain ⟨S₀,C,hS₀,hC,L,h⟩ := physical_disk b M lee e A P D bg hb hl hr hz
    hk hc' hw hw' hd hB hj hu (by norm_num : (1:ℝ) ≤ 93) m
  refine ⟨max R S₀,C,hR.trans (le_max_left _ _),hC,L,?_⟩
  intro N k hN hk' F hf hg
  have hn := hR.trans ((le_max_left _ _).trans hN)
  have ht := inv_pos.mpr (zero_lt_one.trans_le hk')
  have ht' := inv_le_one_of_one_le₀ hk'
  have hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u) :=
    fun u h' => hprofile N ((le_max_left _ _).trans hN) u (le_of_lt h')
  have he (u : ℝ) (hu : u ∈ opened N) := physical_volume M N u hg ht ht' (hv u hu)
  obtain ⟨f,hf₀⟩ := canonical b M N ht ht' hj hu hf hg hv
  refine ⟨f,hf₀,?_⟩
  intro u hub
  let x : Regime := ⟨N,u,k⁻¹,hn,hub,ht⟩
  obtain ⟨g,hg₀,hnorm⟩ := h x ((le_max_right _ _).trans hN) ht' (mediumGreen M N F) F
    (opened N) hf (hg.free ht ht') (opened_open N) (fun v => opened_mem N v hn)
    (fun v hv => (he v hv).1) (fun v hv => (he v hv).2.1)
    (fun v hv => (he v (opened_mem N v hn hv)).2.2)
  have heq : f =ᶠ[𝓝 u] g := by
    filter_upwards [(opened_open N).mem_nhds (opened_mem N u hn hub)] with v hv
    exact faithful b ((hf₀ v hv).2.2.2.1.trans (hg₀ v hv).2.2.2.symm)
  rw [heq.iteratedDeriv_eq m]
  simpa only [x,inv_inv] using hnorm

#print axioms generator_slab
end Helmholtz.Instability.P1HS

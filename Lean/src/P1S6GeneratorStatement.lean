import P1S6GeneratorSlab

/-! Section 6, lines 2281–2295, 2490–2583, C. Full physical quantifiers for the generator estimate. All spatial operators, profiles and the source class are on the Euclidean disk. -/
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

/-- The classical free volume operator and the single-source estimate of
Graham, Pembery and Spence, Theorem 2.5, with coefficients as in GPSProfile. -/
def DirectFamily (B : ℂ → ℂ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ F : DiskOp, Represents area F (radial coordinates t B) ∧ GPSDirect t F

def nearDiagonal : ContDiffBump (0:ℂ) :=
  ⟨(1/32)/(2*π)/2,(1/32)/(2*π),by positivity,half_lt_self (by positivity)⟩

theorem radius_le : 2*π*nearDiagonal.rOut ≤ 1/32 := by
  change 2*π*((1/32)/(2*π)) ≤ 1/32
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]

theorem free_unique {t : ℝ} {F F' : DiskOp}
    (hf : Represents area F (radial coordinates t B))
    (hg : Represents area F' (radial coordinates t B)) : F = F' := by
  apply ContinuousLinearMap.ext
  refine congrFun (disk_dense.equalizer F.continuous F'.continuous ?_)
  funext f
  exact Lp.ext ((hf f).trans (hg f).symm)

include lee in
set_option maxHeartbeats 3000000 in
theorem generator_63 (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hl : LeftEstimate e A P) (hr : RightEstimate e A D) (hz : ZeroEstimate A)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (hw' : Position area coordinates A) (hd : WeylDefinitions A P D)
    (hB : Hankel.Outgoing B) (hj : Normalized B) (hu : Fundamental B)
    (hfree : DirectFamily B) (m : ℕ) :
    ∃ N₀ C : ℝ, 1 ≤ N₀ ∧ 0 < C ∧ ∃ L : ℕ, ∀ k : ℝ, 1 ≤ k →
      ∃ F : DiskOp, Represents area F (radial coordinates k⁻¹ B) ∧
      ∀ N : ℝ, N₀ ≤ N → ∃ f : ℝ → Columns ι (Waves arc),
        (∀ u ∈ opened N, DifferentiableAt ℝ (scatter M N k⁻¹ F) u ∧
          star (scatter M N k⁻¹ F u) * scatter M N k⁻¹ F u = 1 ∧
          scatter M N k⁻¹ F u * star (scatter M N k⁻¹ F u) = 1 ∧
          includeHS b (f u) = star (scatter M N k⁻¹ F u) * deriv (scatter M N k⁻¹ F) u ∧
          ∀ j : ℕ, DifferentiableAt ℝ (iteratedDeriv j f) u) ∧
        (∀ u : ℝ, |u| ≤ (N^3)⁻¹ → ‖iteratedDeriv m f u‖ ≤ C*k^(3/2:ℝ)*N^L) ∧
        ∀ u ∈ opened N, ∀ g : Waves arc, (alpha k • ((scatter M N k⁻¹ F u - 1) g) : Waves arc) =ᵐ[arc]
          fun θ => amplitude k * ∫ z, conj (planePhase k (coordinates z) θ) *
            (physicalV M N u (incident area coordinates k g +
              mediumGreen M N F u (physicalV M N u (incident area coordinates k g)))) z ∂area := by
  obtain ⟨K,hK,_⟩ := profile_mask nearDiagonal
  obtain ⟨N₀,C,hN,hC,L,h⟩ := generator_slab b M lee e A P D bg hb hl hr hz hK radius_le
    (hw K hK) hw' hd hB hj hu m
  refine ⟨N₀,C,hN,hC,L,fun k hk => ?_⟩
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨F,hf,hg⟩ := hfree k⁻¹ (inv_pos.mpr hk') (inv_le_one_of_one_le₀ hk)
  refine ⟨F,hf,fun N hn => ?_⟩
  obtain ⟨f,hs,he⟩ := h N k hn hk F hf hg
  refine ⟨f,hs,he,fun u _ g => ?_⟩
  rw [scatter,inv_inv]
  exact stationary_ae area coordinates k (physicalV M N u) (mediumGreen M N F u) hk' g

#print axioms DirectFamily
#print axioms radius_le
#print axioms free_unique
#print axioms generator_63
end Helmholtz.Instability.P1HS

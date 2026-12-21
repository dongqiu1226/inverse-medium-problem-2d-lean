import WFC1FinishCapture

/-! Local energy bound with an L² forcing term. In the cutoff Green
identity the forcing costs one extra product. Absorb its solution
factor before taking square roots. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

theorem forced_absorb {h C A B D E : ℝ} (hh : 0 < h) (hC : 1 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (he : 4*((C*h)^2*A^2) ≤ 4*B^2 + (C*h)^2*(A^2 + A*E + h^2*D^2)) :
    h*A ≤ 2*B + h*E + h^2*D := by
  have hp : 0 < C := zero_lt_one.trans_le hC
  have hc : 1 ≤ C^2 := one_le_pow₀ hC
  have ha : C^2 * (h*A)^2 ≤ 4*B^2+C^2*((h*E)^2+(h^2*D)^2) := by
    nlinarith only [he,sq_nonneg (C*h*(A-E)),sq_nonneg (C*h*A)]
  have hb : 4*B^2 ≤ C^2*(2*B)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (2*B))]
  have hs : (2*B)^2+(h*E)^2+(h^2*D)^2 ≤ (2*B + h*E + h^2*D)^2 := by
    nlinarith only [show 0 ≤ B*h*E by positivity,show 0 ≤ B*h^2*D by positivity,
      show 0 ≤ h^3*E*D by positivity]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  nlinarith only [ha,hb,mul_le_mul_of_nonneg_left hs (sq_nonneg C)]

variable (M : Model ℂ) {h b : ℝ} {u g : Waves area} {D : Set ℂ} {φ : C(ℂ,ℝ)}

theorem forced_energy (bg : M.Background) (ht : 0 < h)
    (he : Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g)
    (hr : InteriorRegularity) (hg : GreenTesting) (hp : GradientPlancherel)
    (hd : IsOpen D) (hc : closure D ⊆ Metric.ball (0:ℂ) 4)
    (hs : ContDiff ℝ ∞ φ) (hf : tsupport φ ⊆ D)
    (hb : 0 ≤ b) (hfreq : ∀ ξ ∈ freqBall, ‖sample φ h ξ u‖ ≤ b) :
    h * ‖spatial φ u‖ ≤ 2 * (√(volume.real freqBall) * b) + h * ‖spatial φ g‖ + h^2 * errorSize φ hs u := by
  obtain ⟨a,c,ha,hc'⟩ := hr M h ht u g he D hd hc
  have hG := hg M h ht u g he D hd hc a c ha hc' φ hs hf
  rw [inner_add_right,Complex.add_re] at hG
  have hU := hG.le.trans (add_le_add (index_bound M bg _)
    ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp h ht D hd hc u a c ha hc' φ hs hf
  have hi (z : Waves area) (e : ℂ) :
      ‖gradTerm φ hs u z e‖^2 = energyTerm φ hs u z e + ‖spatial (derivCut φ hs e) u‖^2 :=
    ims (spatial_self φ) _ _
  have hm : h^2 * (‖gradTerm φ hs u a 1‖^2 + ‖gradTerm φ hs u c Complex.I‖^2) ≤
      ‖spatial φ u‖^2 + ‖spatial φ u‖ * ‖spatial φ g‖ + h^2 * (errorSize φ hs u)^2 := by
    rw [hi,hi,errorSize]
    linarith [show 0 ≤ h^2 * ‖spatial (derivCut φ hs 1) u‖ *
      ‖spatial (derivCut φ hs Complex.I) u‖ by positivity]
  have hK : IsCompact freqBall := isCompact_closedBall _ _
  have hh := split_fourier (b:=b) h₁ h₂ hK.measurableSet hK.measure_lt_top.ne
    (fun ξ => sq_nonneg _) (fun ξ hξ => by
      rw [freqBall,Metric.mem_closedBall,dist_zero_right] at hξ
      exact le_of_not_ge hξ)
    (fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hfreq ξ hξ) 2)
  rw [h₃,h₄] at hh
  apply forced_absorb ht (by linarith [Real.pi_gt_three] : 1 ≤ 2*π) (norm_nonneg _)
    (by positivity) (by unfold errorSize; positivity) (norm_nonneg _)
  rw [mul_pow (√(volume.real freqBall)),Real.sq_sqrt (by positivity : 0 ≤ volume.real freqBall),← mul_assoc (4:ℝ) (volume.real freqBall)]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))


#print axioms forced_energy
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end

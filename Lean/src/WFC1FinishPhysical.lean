import WFC1FinishOutside

/-! Fibre-infinity tightness of a physical weak solution. The low
frequency part is the output of a compact symbol. Its complement has
small L² mass by the forced IMS iteration, so no derivative bound on
the forcing is used. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {t : ℕ → ℝ} {z : ℂ} {u v : ℕ → Waves area} {A : Op ℂ LocalOp}
    {M : Model ℂ} {G : Set ℂ}

theorem tight_quiet (ht : ∀ n, 0 < t n) (hz : Tendsto t atTop (𝓝 0))
    (h : Quiet t u z) : TightAt t u z := by
  obtain ⟨r,hr,H⟩ := h
  refine ⟨r,hr,0,?_⟩
  intro T _ φ hφ hc hs j
  obtain ⟨C,hC⟩ := H φ hφ hc hs j
  refine ⟨(2*π)^2*C^2,?_⟩
  filter_upwards [hC,hz.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have hp := ht n
  have h₁ : t n ≤ 1 := hh.le
  have hi := local_power φ hp (u n)
  have hn' : 0 ≤ outside φ T (t n) (u n) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hn',outside]
  refine (setIntegral_le_integral hi.1 (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
  rw [hi.2]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right
    (show 0 ≤ 2*π by positivity) h₁) 2)
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg _) (sq_nonneg _)).trans ?_
  rw [mul_pow C,← pow_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h₁ (by omega)) (by positivity)

theorem physical_tight (zero : ZeroEstimate A) (loc : Localization A) (ps : Pseudolocal A)
    (reg : InteriorRegularity) (green : GreenTesting) (W : WeylLocal A)
    (inf : OffWindow.InfinityPrinciple A)
    (bg : M.Background) (ht : ∀ n, 0 < t n) (ha : StrictAnti t) (hz : Tendsto t atTop (𝓝 0))
    (ho : IsOpen G) (hd : G ⊆ Metric.ball (0:ℂ) 4) (hu : Quasimode M G t u)
    (h : z ∈ G) : TightAt t u z := by
  let v := applySymbol A t broadBand u
  have hv : Moderate t v := cutoff_growth zero ht hz hu.1 broad_smooth broad_compact
  have htail : OffWindow.Tail t v := inf.compact t ht ha hz u hu.1 _
    broad_smooth broad_compact
  have hgap : ∀ x ∈ WF A t v, ‖x.1‖ < 4 → ‖x.2‖ ≤ 5 :=
    fun x hx h4 => broad_support (ps t ht ha hz u hu.1 _ broad_smooth broad_compact x hx h4).2
  have h₁ := tight_of_compact ht ha hz loc hv htail hgap
    (show ‖z‖ < 4 by simpa [Metric.mem_ball] using hd h)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h)
  have hs' : closure (Metric.ball z r) ⊆ Metric.ball (0:ℂ) 4 :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans (hs.trans hd)
  have H := discard_high bg zero loc reg green W ht ha hz Metric.isOpen_ball hs'
    (hu.restrict (Metric.ball_subset_closedBall.trans hs)) (Metric.mem_ball_self hr)
  have H' : Quiet t (fun n => v n-u n) z := by
    obtain ⟨s,hs,Hs⟩ := H
    refine ⟨s,hs,?_⟩
    intro φ hφ hc hφs
    apply rapid_dom (Hs φ hφ hc hφs)
    intro n
    rw [map_sub,map_sub,norm_sub_rev] <;> exact le_rfl
  simpa only [sub_sub_cancel] using TightAt.sub ht h₁ (tight_quiet ht hz H')

#print axioms physical_tight
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end

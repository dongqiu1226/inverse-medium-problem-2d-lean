import Helmholtz.P1S4Reference

/-! Lemma 4.7, C. Quantifiers for enlarged boxes. Choose the
box radius and the separation tolerance before the propagation
order, the box centers, the time and h. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.P1Path Helmholtz.Interfaces
namespace Helmholtz.P1S4Reference

variable {Ψ : ℝ → Flow} {Φ : Flow} {R T l r d : ℝ}

private theorem norm_le_norm_add_dist {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x‖ ≤ ‖y‖ + dist x y := by
  simpa only [dist_zero_right,add_comm (dist x y)] using dist_triangle x y 0

def Window (Φ : Flow) (R T l r d : ℝ) : Prop :=
  0 < d ∧ 2*d ≤ 1 ∧ 2*d ≤ l/2 ∧ 8*d ≤ r ∧
  ∀ p : Phase, ‖p‖ ≤ R → ∀ z, dist z p ≤ 2*d → ∀ t, |t| ≤ T →
    dist (Φ t z) (Φ t p) ≤ r/4

theorem window (hΦ : Continuous (Function.uncurry Φ)) (R T : ℝ)
    (hl : 0 < l) (hr : 0 < r) : ∃ d, Window Φ R T l r d := by
  let K : Set (ℝ × Phase) := Icc (-T) T ×ˢ Metric.closedBall 0 (R+1)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,h₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hΦ.continuousOn) (r/4) (by positivity)
  let d := min (min 1 l) (min r δ)/8
  have hd : 0 < d := by unfold d; positivity
  have h₂ : 8*d ≤ 1 := by
    unfold d
    have h := (min_le_left (min 1 l) (min r δ)).trans (min_le_left _ _)
    linarith
  have h₃ : 8*d ≤ l := by
    unfold d
    have h := (min_le_left (min 1 l) (min r δ)).trans (min_le_right _ _)
    linarith
  have h₄ : 8*d ≤ r := by
    unfold d
    have h := (min_le_right (min 1 l) (min r δ)).trans (min_le_left _ _)
    linarith
  have h₅ : 8*d ≤ δ := by
    unfold d
    have h := (min_le_right (min 1 l) (min r δ)).trans (min_le_right _ _)
    linarith
  refine ⟨d,hd,by linarith,by linarith,h₄,?_⟩
  intro p hp z hz t ht
  have hp' : (t,p) ∈ K := ⟨abs_le.mp ht,by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith⟩
  have hz' : (t,z) ∈ K := ⟨abs_le.mp ht,by
    rw [Metric.mem_closedBall,dist_zero_right]
    have h := norm_le_norm_add_dist z p
    linarith⟩
  exact (h₁ _ hz' _ hp' (by rw [Prod.dist_eq,dist_self]; exact max_lt hδ (by linarith))).le

theorem Window.follows (hw : Window Φ R T l r d) (hc : Close Ψ Φ)
    (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Phase, ‖p‖ ≤ R → l ≤ ‖p.2‖ →
      ∀ z, dist z p ≤ 2*d → ∀ t, |t| ≤ T → dist (Ψ h t z) (Φ t p) ≤ r/2 := by
  filter_upwards [hc (R+1) T (l/2) (r/2) hT (by positivity) (by positivity)]
    with h h₁ p hp hp' z hz t ht
  have h₂ : ‖z‖ ≤ R+1 := by
    linarith only [norm_le_norm_add_dist z p,hp,hz,hw.2.1]
  have h₃ : l/2 ≤ ‖z.2‖ := by
    rw [Prod.dist_eq] at hz
    have h₄ := (le_max_right _ _).trans hz
    rw [dist_comm] at h₄
    linarith only [norm_le_norm_add_dist p.2 z.2,hp',h₄,hw.2.2.1]
  exact (dist_triangle _ (Φ t z) _).trans (by
    linarith only [h₁ z h₂ h₃ t ht,hw.2.2.2.2 p hp z hz t ht])

def Local (b : Kernel) (p : Phase) (d h : ℝ) : Prop :=
  ∀ x ∈ tsupport (b h), dist x p ≤ d

theorem Window.separates (hw : Window Φ R T l r d) (hc : Close Ψ Φ)
    (hT : 0 ≤ T) (hl : 0 < l) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (p q : Phase), ‖p‖ ≤ R → l ≤ ‖p.2‖ →
      ∀ t, |t| ≤ T → r < dist (Φ t p) q →
      ∀ (m : ℝ → Plane → ℝ) (b c : Kernel) (χ : ℝ → ℝ),
        Local c p d h → Local b q d h → separatedAt m Ψ b c χ d h t := by
  filter_upwards [hw.follows hc hT hl hr] with h h₁ p q hp hp' t ht ht' m b c χ hc' hb
  rintro z w ⟨u,hu,hzu⟩ ⟨v,hv,hwv⟩ _
  have hz : dist z p ≤ 2*d := by
    linarith only [dist_triangle z u p,hzu,hc' u hu]
  have hw' : dist w q ≤ 2*d := by
    linarith only [dist_triangle w v q,hwv,hb v hv]
  have h₂ := h₁ p hp hp' z hz t ht
  rw [dist_comm] at h₂
  linarith only [ht',h₂,hw',hw.1,hw.2.2.2.1,dist_triangle (Φ t p) (Ψ h t z) q,
    dist_triangle (Ψ h t z) w q]

#print axioms window
#print axioms Window.follows
#print axioms Window.separates
end Helmholtz.P1S4Reference
end

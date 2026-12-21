import NextB1Clock

/-! The cylinder is built in endpoint coordinates. On every ray
entering the support, its clock is exactly optical time. At coincident
endpoints even a constant path is an admissible segment. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Convexity (solution components)
open Helmholtz.Simple.OpticalComparison (Allowed Minimizing travel speed Joint)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2100000

variable {b t T : ℝ} {n : Medium} {γ : OpticalComparison.Rays}
  {z : ArcPair}

def position (hb : 1 < b) (γ : OpticalComparison.Rays) (p : ArcPair × ℝ) :=
  tube γ (p.1,p.2 / clock hb γ p.1)

theorem Tube.regular (h : Tube b n γ) :
    ContDiff ℝ 1 (Helmholtz.Simple.Upper.Incoming.Boundary.position h.radius γ) :=
  h.position.comp (contDiff_fst.prodMk
    (contDiff_snd.div ((clock_c1 h.radius h.initial).comp contDiff_fst)
      (fun p => (clock_pos h.radius γ p.1).ne')))

def Tube.cylinder (h : Tube b n γ) : Cylinder where
  P := Helmholtz.Simple.Upper.Incoming.Boundary.position h.radius γ
  W := fun p => (n.n (Helmholtz.Simple.Upper.Incoming.Boundary.position h.radius γ p))⁻¹
  position := h.regular
  density := (((h.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
    h.regular).inv (fun _ => (n.pos _).ne'))

theorem Tube.quiet (h : Tube b n γ) (hz : L γ z < b-1) (ht : 0 ≤ t) :
    h.cylinder.silent (z,t) :=
  Or.inl (h.short hz (div_nonneg ht (clock_pos h.radius γ z).le))

theorem Tube.near (h : Tube b n γ) (hz : L γ z < b-1) (T : ℝ) :
    ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc 0 T, h.cylinder.silent (y,t) := by
  have hc : Continuous (L γ) := h.initial.continuous.norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with y hy t ht
  exact h.quiet hy ht.1

theorem Tube.after (h : Tube b n γ) (ht : L γ z < t) :
    h.cylinder.silent (z,t) := by
  rcases lt_or_ge (L γ z) (b-1) with hz|hz
  · exact h.quiet hz ((norm_nonneg _).trans ht.le)
  left
  apply h.past
  exact (one_lt_div (clock_pos _ _ _)).mpr ((clock_exact h.radius hz).trans_lt ht)

theorem Tube.on_length (h : Tube b n γ) (hz : b-1 ≤ L γ z) (v : ℝ) :
    h.cylinder.P (z,L γ z * v) = γ z.1 z.2 v := by
  change γ z.1 z.2 (L γ z * v / clock h.radius γ z) = _
  rw [clock_exact h.radius hz,mul_comm,mul_div_cancel_right₀ _
    ((sub_pos.mpr h.radius).trans_le hz).ne']

theorem Tube.affine (h : Tube b n γ) (hT : ∀ y, L γ y ≤ T) :
    AffineParameter h.cylinder T n γ := by
  intro y
  refine ⟨L γ y,⟨norm_nonneg _,hT y⟩,fun t _ ht => h.after ht,?_⟩
  intro v hv
  dsimp only
  rcases lt_or_ge (L γ y) (b-1) with hy|hy
  · exact ⟨fun hx => (hx.not_ge (h.short hy hv.1)).elim,
      fun _ => h.quiet hy (mul_nonneg (norm_nonneg _) hv.1)⟩
  have he := h.on_length hy v
  refine ⟨fun _ => ⟨he,?_,?_⟩,fun hx => Or.inl (he.symm ▸ hx)⟩
  · change (n.n (h.cylinder.P (y,L γ y*v)))⁻¹ = _
    rw [he]
  · apply (eq_div_iff (Real.sqrt_pos.mpr (n.pos _)).ne').mpr
    rw [mul_comm]
    exact h.fixed _ _ _ hv

theorem Tube.bound (h : Tube b n γ) (hT : 0 < T)
    (hn : ∀ Z, ¬ resides n b T Z) (y : ArcPair) : L γ y ≤ T := by
  obtain ⟨w,Z,hz,he⟩ := h.orbit y.1 y.2
  have hc := (h.minimizer y.1 y.2).1.2.2.2
  rw [he] at hc
  have h₀ := unit_segment_speed (h.smooth.differentiable (by norm_num)) hT hn hz
    (fun t ht => mem_closedBall_zero_iff.mp (hc t ht))
  rw [initialSpeed,n.exterior _ (by rw [boundary_radius h.radius]; exact h.radius.le),
    Real.sqrt_one,one_mul] at h₀
  rw [L,V,he,(components hz 0).1.deriv,hz.1]
  exact h₀.le

theorem match_orbits {x v w : Plane} {X Y : ℝ → Plane × Plane} (hs : SimpleDisc n b)
    (hx : ‖x‖ ≤ b) (hy : ‖(X 1).1‖ ≤ b) (he : (X 1).1 = (Y 1).1)
    (h₁ : solution n x v X) (h₂ : solution n x w Y) : X = Y := by
  obtain ⟨F,E,hf,_,hu,_⟩ := hs.2.2 x (mem_closedBall_zero_iff.mpr hx)
  have hx' := (hf v).2.1 X h₁
  have hy' := (hf w).2.1 Y h₂
  have hv : E v = (X 1).1 := by rw [(hf v).2.2,hx']
  have hw : E w = (X 1).1 := by rw [(hf w).2.2,he,hy']
  have hvw := (hu (X 1).1 (mem_closedBall_zero_iff.mpr hy)).unique
    (show E v = (X 1).1 ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖(F v t).1‖ ≤ b from
      ⟨hv,geodesic_chord_inside hs.2.1 hs.1 (hf v).1 hx
        (by rw [← (hf v).2.2,hv]; exact hy)⟩)
    (show E w = (X 1).1 ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖(F w t).1‖ ≤ b from
      ⟨hw,geodesic_chord_inside hs.2.1 hs.1 (hf w).1 hx
        (by rw [← (hf w).2.2,hw]; exact hy)⟩)
  rw [hx',hy',hvw]

#print axioms Tube.affine
#print axioms Tube.bound
#print axioms match_orbits
end Helmholtz.Simple.Upper.Incoming.Boundary
end

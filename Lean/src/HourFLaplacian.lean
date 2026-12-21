import HourFAtlas

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! In two dimensions the conformal Laplace–Beltrami operator is
n⁻¹Δ. This file derives rapid decay of the physical Helmholtz defect
inside the uncut region from the *original* weak equation. -/

variable {N k t : ℕ → ℝ} {M : Model ℂ} {D G : Set ℂ} {φ : C(ℂ,ℝ)}
    {u v w g : ℕ → Waves area}

theorem confined_cut (hh : D ⊆ Metric.closedBall (0:ℂ) 2)
    (hφ : tsupport φ ⊆ D) (u : Waves area) : Confined D (spatial φ u) := by
  refine ⟨tsupport φ,(isCompact_closedBall (0:ℂ) 2).of_isClosed_subset
    (isClosed_tsupport _) (hφ.trans hh),hφ,?_⟩
  filter_upwards [pointwise_ae area (value φ) u] with x hx
  intro hn
  have hz : φ (coordinates x) = 0 := by
    by_contra he
    exact hn (subset_tsupport _ he)
  rw [spatial,hx]
  simp [value,hz]

theorem Confined.add {v w : Waves area} (hv : Confined D v) (hw : Confined D w) :
    Confined D (v+w) := by
  obtain ⟨K,hK,h₁,hv⟩ := hv
  obtain ⟨L,hL,h₂,hw⟩ := hw
  refine ⟨K ∪ L,hK.union hL,union_subset h₁ h₂,?_⟩
  filter_upwards [hv,hw,Lp.coeFn_add v w] with x hv hw hx
  intro hz
  rw [hx,Pi.add_apply,hv (fun h => hz (Or.inl h)),hw (fun h => hz (Or.inr h)),zero_add]

theorem Confined.smul {v : Waves area} (hv : Confined D v) (c : ℂ) : Confined D (c • v) := by
  obtain ⟨K,hK,h₁,hv⟩ := hv
  refine ⟨K,hK,h₁,?_⟩
  filter_upwards [hv,Lp.coeFn_smul c v] with x hv hx
  intro hz
  rw [hx,Pi.smul_apply,hv hz,smul_zero]

theorem Confined.sub {v w : Waves area} (hv : Confined D v) (hw : Confined D w) :
    Confined D (v-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hv.add (hw.smul (-1))

theorem confined_forcing (hc : D ⊆ Metric.closedBall (0:ℂ) 2) (hh : tsupport φ ⊆ D)
    (hs : ContDiff ℝ ∞ φ) (M : Model ℂ) (s : ℝ) (u g a b : Waves area) :
    Confined D (forcing M s hs u g a b) := by
  have hd (e : ℂ) : tsupport (derivCut φ hs e) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ e).trans hh
  have hd' (e : ℂ) : tsupport (derivCut (derivCut φ hs e) (dcut_smooth hs e) e) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ e).trans (hd e)
  have hl : tsupport (lapCut φ hs) ⊆ D := by
    apply Subset.trans _ (union_subset (hd' 1) (hd' Complex.I))
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro z hz
    by_contra hn
    have h₁ : derivCut (derivCut φ hs 1) (dcut_smooth hs 1) 1 z = 0 := by
      by_contra he
      exact hn (Or.inl (subset_tsupport _ he))
    have h₂ : derivCut (derivCut φ hs Complex.I) (dcut_smooth hs Complex.I) Complex.I z = 0 := by
      by_contra he
      exact hn (Or.inr (subset_tsupport _ he))
    exact hz (by rw [lapCut,ContinuousMap.add_apply,h₁,h₂,zero_add])
  exact (confined_cut hc hh _).sub (((confined_cut hc hl u).add
    (((confined_cut hc (hd 1) a).add (confined_cut hc (hd Complex.I) b)).smul (2:ℂ))).smul
      ((s^2:ℝ):ℂ))

theorem spatial_exchange (φ ψ : C(ℂ,ℝ)) (v : Waves area) :
    spatial φ (spatial ψ v) = spatial ψ (spatial φ v) := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (value φ) (spatial ψ v),
    pointwise_ae area (value ψ) (spatial φ v),pointwise_ae area (value ψ) v,
    pointwise_ae area (value φ) v] with x hx hy hx' hy'
  change spatial φ (spatial ψ v) x = spatial ψ (spatial φ v) x
  unfold spatial at *
  rw [hx,hy,hx',hy',mul_left_comm]

theorem spatial_eq (hh : tsupport φ ⊆ G) {u v : Waves area}
    (he : ∀ᵐ x ∂area, coordinates x ∈ G → u x = v x) : spatial φ u = spatial φ v := by
  rw [← sub_eq_zero,← map_sub]
  apply spatial_zero hh
  filter_upwards [he,Lp.coeFn_sub u v] with x he hx
  intro hz
  rw [hx,Pi.sub_apply,he hz,sub_self]

theorem index_identity (bg : M.Background) {v w u g : Waves area}
    (he : ∀ᵐ x ∂area, coordinates x ∈ G →
      v x = u x ∧ w x = g x + (M.r (coordinates x):ℂ)*u x) :
    ∀ᵐ x ∂area, coordinates x ∈ G →
      (spatial (inverseIndex M bg) (w+v) - v) x = spatial (inverseIndex M bg) g x := by
  let I := inverseIndex M bg
  filter_upwards [he,Lp.coeFn_add w v,Lp.coeFn_sub (spatial I (w+v)) v,
    pointwise_ae area (value I) (w+v),pointwise_ae area (value I) g] with x he ha hs h₁ h₂
  intro hz
  obtain ⟨hv,hw⟩ := he hz
  have hi : value I x = (1 + (M.r (coordinates x):ℂ))⁻¹ := by
    simp [value,I,inverseIndex]
  have hp : (1 + (M.r (coordinates x):ℂ)) ≠ 0 := by
    exact_mod_cast (show 1 + M.r (coordinates x) ≠ 0 from
      ne_of_gt (by linarith [(bg.range (coordinates x)).1]))
  change (spatial I (w+v) - v) x = spatial I g x
  rw [hs,Pi.sub_apply,spatial,h₁,h₂,ha,Pi.add_apply,hv,hw,hi]
  field_simp <;> ring

theorem mod_scaled {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {z : ℕ → X}
    (d : Mesh N k) (hz : Moderate (scale k) z) :
    Moderate (scale k) (fun n => (k n:ℂ)^2 • z n) := by
  apply mod_product d.pos (mod_k_sq d) hz
  intro n
  rw [norm_smul,norm_pow,Complex.norm_real,norm_pow]

theorem rapid_scaled {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {z : ℕ → X}
    (d : Mesh N k) (hz : Negligible (scale k) z) :
    Negligible (scale k) (fun n => (k n:ℂ)^2 • z n) := by
  apply rapid_product d.pos (mod_k_sq d) hz
  intro n
  rw [norm_smul,norm_pow,Complex.norm_real,norm_pow]

theorem rapid_residual (bg : M.Background) (d : Mesh N k) (hg : RapidOn G (scale k) g)
    (he : ∀ m, ∀ᵐ x ∂area, coordinates x ∈ G →
      v m x = u m x ∧ w m x = g m x + (M.r (coordinates x):ℂ)*u m x) :
    RapidOn G (scale k) (fun m => helmholtz (k m) (v m)
      (physicalLap M bg (k m) (v m) (w m))) := by
  intro φ hs hc hh
  let I := inverseIndex M bg
  have h₀ : Negligible (scale k) (fun m => spatial I (spatial φ (g m))) :=
    rapid_product d.pos (mod_const _ (spatial I)) (hg _ hs hc hh)
      (fun m => (spatial I).le_opNorm _)
  have h₁ (m : ℕ) : spatial φ (helmholtz (k m) (v m)
      (physicalLap M bg (k m) (v m) (w m))) =
      (k m:ℂ)^2 • spatial I (spatial φ (g m)) := by
    rw [helmholtz,physicalLap,← smul_sub,map_smul,spatial_eq hh (index_identity bg (he m)),
      spatial_exchange]
  simp_rw [h₁]
  exact rapid_scaled d h₀

/-- Obtain two global disk families by exact cutoff. Their difference
from the incident quasimode and its zero residual is controlled in G. -/
theorem cut_quasimode (bg : M.Background) (d : Mesh N k)
    (hr : InteriorRegularity) (green : GreenTesting) (hu : Quasimode M G (scale k) u)
    (ho : IsOpen G) (hc : D ⊆ Metric.closedBall (0:ℂ) 2)
    (hs : ContDiff ℝ ∞ φ) (hh : tsupport φ ⊆ D) (he : ∀ z ∈ G, φ z = 1) :
    ∃ v w : ℕ → Waves area, Moderate (scale k) v ∧ Moderate (scale k) w ∧
      (∀ m, Confined D (v m) ∧ Confined D (w m)) ∧
      (∀ m, ∀ f : SmoothPlane, inner ℂ (freeTrace (scale k m) f) (v m) =
        inner ℂ (projectSmooth f) (w m)) ∧
      (∀ m, ∀ᵐ x ∂area, coordinates x ∈ G → v m x = u m x) ∧
      RapidOn G (scale k) (fun m => helmholtz (k m) (v m)
        (physicalLap M bg (k m) (v m) (w m))) := by
  obtain ⟨hm,g,hg,hg',hw⟩ := hu
  choose a b ha hb using fun m => hr M (scale k m) (d.pos m) (u m) (g m)
    (hw m) interior Metric.isOpen_ball interior_small
  have hi : tsupport φ ⊆ interior := (hh.trans hc).trans
    (Metric.closedBall_subset_ball (by norm_num : (2:ℝ)<3))
  have hx (m : ℕ) := forcing_on ho M (scale k m) hs he (u m) (g m) (a m) (b m)
  exact ⟨fun m => spatial φ (u m),
    fun m => forcing M (scale k m) hs (u m) (g m) (a m) (b m),mod_op d.pos hm _,
    forcing_growth M bg green d hm hg hw ha hb hs (hh.trans hc),
    fun _ => ⟨confined_cut hc hh _,confined_forcing hc hh hs _ _ _ _ _ _⟩,
    fun m => weak_cut M (hw m) (ha m) (hb m) hs hi,
    fun m => (hx m).mono fun _ h' hz => (h' hz).1,rapid_residual bg d hg' hx⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end

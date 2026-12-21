import WFC1Reciprocity
import WFC2AngularMatrix

/-! Section 6, lines 2305–2311. The exact affine source identity yields
the bilinear response for the same two plane waves as the angular kernel.
The observation direction alone is reversed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem opposite_phase (k : ℝ) (z : ℂ) (θ : Angle) :
    planePhase k z (θ+az π) = conj (planePhase k z θ) := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change planePhase k z (az (s+π)) = conj (planePhase k z (az s))
  rw [phase_polar,phase_polar,show s+π-z.arg=s-z.arg+π by ring,Real.cos_add_pi,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem opposite_beam (k : ℝ) (θ : Angle) :
    beam k (θ+az π) = star (beam k θ) := by
  apply Lp.ext
  filter_upwards [beam_value k (θ+az π),beam_value k θ,Lp.coeFn_star (beam k θ)] with x hx hy hz
  rw [hx,hz,opposite_phase]
  change _ = conj ((beam k θ) x)
  rw [hy]

theorem source_change (L Q G H : LocalOp) (b : ℝ)
    (h : ∀ y, H y - G y = b • G (Q (H y))) (u : Waves area) :
    sourceOp (L+b • Q) H u - sourceOp L G u =
      b • ((1 + L ∘L G : LocalOp) (Q (u + H ((L+b • Q) u)))) := by
  let V := L + b • Q
  have hu : u + H (V u) = u + G (L u) + b • G (Q (u + H (V u))) := by
    have he := sub_eq_iff_eq_add.mp (h (V u))
    have hG : G (V u) = G (L u) + b • G (Q u) := by
      change G (L u + b • Q u) = _
      rw [map_add,map_smul_of_tower]
    rw [hG] at he
    rw [map_add Q u,map_add G (Q u),smul_add]
    exact (congrArg (fun y => u+y) he).trans (by abel)
  change L (u + H (V u)) + b • Q (u + H (V u)) - L (u + G (L u)) =
    b • (Q (u + H (V u)) + L (G (Q (u + H (V u)))))
  have hL := congrArg L hu
  rw [map_add L (u + G (L u)),map_smul_of_tower] at hL
  rw [hL,smul_add b (Q _)]
  abel

theorem pair_change (M : Model ℂ) {F : LocalOp} {t : ℝ} {B : ℂ → ℂ}
    (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates t B)) (θ : Angle) (v : Waves area) :
    inner ℂ (beam t⁻¹ θ) ((1 + baseOp area coordinates M ∘L R M F : LocalOp) v) =
      bilinear (total M F t (θ+az π)) v := by
  change inner ℂ (beam t⁻¹ θ) (v + baseOp area coordinates M (R M F v)) = _
  rw [total,pair_add_left,← disk_reciprocity M bg hb ht ht' hg hu hf,
    pair_base,← pair_add,opposite_beam,pair_inner,star_star]

theorem angular_change (M : Model ℂ) {F : LocalOp} {t : ℝ} {B : ℂ → ℂ}
    (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates t B))
    (Q H : LocalOp) (b : ℝ) (c : ℂ)
    (h : ∀ y, H y - R M F y = b • R M F (Q (H y))) (x y : Angle) :
    angularMatrix t⁻¹ (sourceOp (baseOp area coordinates M + b • Q) H) c x y -
    angularMatrix t⁻¹ (sourceOp (baseOp area coordinates M) (R M F)) c x y =
      b • (c * bilinear (total M F t (x+az π))
        (Q (beam t⁻¹ y + H ((baseOp area coordinates M + b • Q) (beam t⁻¹ y))))) := by
  let L := baseOp area coordinates M
  change c * inner ℂ (beam t⁻¹ x) (sourceOp (L+b • Q) H (beam t⁻¹ y)) -
    c * inner ℂ (beam t⁻¹ x) (sourceOp L (R M F) (beam t⁻¹ y)) = _
  have hinner (u v : Waves area) : inner ℂ u (b • v) = (b:ℂ) * inner ℂ u v := by
    change innerSL ℂ u (b • v) = (b:ℂ) * innerSL ℂ u v
    rw [map_smul_of_tower,Complex.real_smul]
  rw [← mul_sub,← inner_sub_right,source_change L Q _ H b h,
    hinner]
  unfold L
  rw [pair_change M bg hb ht ht' hg hu hf,Complex.real_smul]
  ring

#print axioms angular_change
#print axioms opposite_phase
#print axioms opposite_beam
#print axioms source_change
#print axioms pair_change
end Helmholtz.Instability.P1HS.Cone.WFC1




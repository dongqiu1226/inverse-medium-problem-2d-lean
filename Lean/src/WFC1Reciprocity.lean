import Helmholtz.P1S6OrderKernel

/-! Lemma 6.1 to 6.2. Reciprocity of the actual disk resolvent. The
pairing is bilinear. Symmetry of the radial complex kernel is sufficient,
without a false self-adjointness assertion for the outgoing resolvent. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace

theorem pair_inner (u v : Waves area) : bilinear u v = inner ℂ (star u) v := by
  rw [bilinear,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u] with z hz
  rw [hz,RCLike.inner_apply]
  simp [mul_comm]

theorem pair_symm (u v : Waves area) : bilinear u v = bilinear v u := by
  unfold bilinear
  exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))

theorem pair_add (u v w : Waves area) :
    bilinear u (v+w) = bilinear u v + bilinear u w := by
  rw [pair_inner,inner_add_right,← pair_inner,← pair_inner]

theorem pair_add_left (u v w : Waves area) :
    bilinear (u+v) w = bilinear u w + bilinear v w := by
  rw [pair_symm,pair_add,pair_symm w u,pair_symm w v]

theorem pair_base (M : Model ℂ) (u v : Waves area) :
    bilinear (baseOp area coordinates M u) v = bilinear u (baseOp area coordinates M v) := by
  unfold bilinear baseOp
  apply integral_congr_ae
  filter_upwards [pointwise_ae area (baseValue coordinates M) u,
    pointwise_ae area (baseValue coordinates M) v] with z hu hv
  rw [hu,hv]
  ring

theorem pair_kernel {F : LocalOp} {K : Disk → Disk → ℂ}
    (hf : Represents area F K) (f g : C(Disk,ℂ)) :
    bilinear (embed area f) (F (embed area g)) =
      ∫ x, ∫ y, f x * (K x y * g y) ∂area ∂area := by
  unfold bilinear
  apply integral_congr_ae
  filter_upwards [embed_ae area f,hf g] with x hx hy
  rw [hx,hy,integral_const_mul]

theorem kernel_reciprocity {F : LocalOp} {K : Disk → Disk → ℂ}
    (hf : Represents area F K) (hi : Integrable (Function.uncurry K) (area.prod area))
    (hs : ∀ x y, K x y = K y x) (u v : Waves area) :
    bilinear u (F v) = bilinear (F u) v := by
  have hd : DenseRange (fun p : C(Disk,ℂ) × C(Disk,ℂ) =>
      (embed area p.1,embed area p.2)) := disk_dense.prodMap disk_dense
  have h₁ : Continuous (fun p : Waves area × Waves area => bilinear p.1 (F p.2)) :=
    bilinear_cont.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))
  have h₂ : Continuous (fun p : Waves area × Waves area => bilinear (F p.1) p.2) :=
    bilinear_cont.comp ((F.continuous.comp continuous_fst).prodMk continuous_snd)
  refine congrFun (hd.equalizer h₁ h₂ ?_) (u,v)
  funext p
  rcases p with ⟨f,g⟩
  change bilinear (embed area f) (F (embed area g)) = bilinear (F (embed area f)) (embed area g)
  have hb : Integrable (Function.uncurry (fun x y => f x * (K x y * g y))) (area.prod area) := by
    simpa only [ContinuousMap.star_apply,starRingEnd_apply,star_star] using bounded_tests hi (star f) g
  rw [pair_symm (F _),pair_kernel hf,pair_kernel hf,integral_integral_swap hb]
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [hs x y]
  ring

theorem disk_reciprocity (M : Model ℂ) {F : LocalOp} {t : ℝ} {B : ℂ → ℂ}
    (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F) (hu : Fundamental B)
    (hf : Represents area F (radial coordinates t B)) (u v : Waves area) :
    bilinear u (R M F v) = bilinear (R M F u) v := by
  have hs (x y : Disk) : radial coordinates t B x y = radial coordinates t B y x := by
    unfold radial scaledFree Hankel.free
    rw [norm_sub_rev]
  have eq := (background_eq M bg hb ht ht' hg).1
  let L := baseOp area coordinates M
  have h := kernel_reciprocity hf (radial_integrable_full hu ht) hs
    (u + L (R M F u)) (v + L (R M F v))
  unfold L at h
  rw [← eq v,← eq u,pair_add_left,pair_add,pair_base] at h
  exact add_right_cancel h

#print axioms pair_inner
#print axioms pair_symm
#print axioms pair_add
#print axioms pair_add_left
#print axioms pair_base
#print axioms pair_kernel
#print axioms kernel_reciprocity
#print axioms disk_reciprocity
end Helmholtz.Instability.P1HS.Cone.WFC1

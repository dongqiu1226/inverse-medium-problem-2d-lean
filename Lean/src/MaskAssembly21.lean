import SingleMask21

/-! Local representatives need not agree away from a given patch.
A finite splitting of the intervening real cutoff suffices. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000


theorem patch_right (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0))
    (h : MaskProducts A p S k) (ideal : ResidualIdeal A p S k)
    {ψ : C(ℂ,ℝ)} {q : Slice ℂ} (hq : Mask M D ψ q)
    (inc : tsupport q ⊆ (calculus A p S k).core B) :
    SmoothingError S k (restricted (packed A p k ψ (plain q)) B) := by
  let T := fun b => packed A p k ψ (plain b)
  let P := fun b => SmoothingError S k (restricted (T b) B)
  apply test_induction hq.1 P
  · have he : restricted (T 0) B = 0 := by
      funext n
      apply ContinuousLinearMap.ext
      intro x
      simp [T,restricted,packed,plain]
    unfold P
    rw [he]
    exact ⟨fun r => ⟨0,Eventually.of_forall fun n => by simp⟩,
      fun l r => ⟨0,fun n i j v _ w _ => by simp⟩⟩
  · intro b c hb hc
    have he : restricted (T (b+c)) B = restricted (T b) B + restricted (T c) B := by
      funext n
      apply ContinuousLinearMap.ext
      intro x
      simp [T,restricted,packed,plain,map_add]
      abel
    unfold P
    rw [he]
    exact smoothing_add hb hc
  intro x hx
  obtain ⟨s,⟨φ,K,hs,hr⟩,W,ho,hx',he⟩ := inc hx
  refine ⟨W,ho,hx',?_⟩
  intro b hb ht
  have hm := submask hq hb (ht.trans inter_subset_left)
  have hT : (calculus A p S k).admissible (T b) :=
    packed_test hA (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz hm.2
  let U := packed A p k φ s
  have r := (h φ s K hs ψ b hm).2 W ho (ht.trans inter_subset_right) he
  have eq : restricted (T b) B = restricted (T b) U - after (T b) (B-U) := by
    funext n
    apply ContinuousLinearMap.ext
    intro v
    simp only [restricted,after,Pi.sub_apply,sub_apply,comp_apply,id_apply,map_sub]
    abel
  unfold P
  rw [eq]
  exact smoothing_sub (residual_to_smoothing d hk r) (ideal _ _ hT hr).1

theorem test_of_mask (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0))
    (h : MaskProducts A p S k) (ideal : ResidualIdeal A p S k) :
    TestComposition A p S k := by
  intro φ s K hs ψ t L ht hcov
  let U := packed A p k φ s
  let V := packed A p k ψ t
  let Ψ := calculus A p S k
  have hp (n) : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have hu : Ψ.admissible U := packed_test hA hp hz hs
  have hv : Ψ.admissible V := packed_test hA hp hz ht
  have ho : IsOpen (Ψ.core V ∩ phaseOpen M D) :=
    (germ_open A p S k V 1).inter (phase_open p)
  obtain ⟨q,hsm,hc,hd,he⟩ := plateau (live_compact hu) ho
    (subset_inter (cover_core hcov) (confined A p S k U hu))
  have hD : tsupport q ⊆ phaseOpen M D := hd.trans inter_subset_right
  obtain ⟨ρ,hρ,hcρ,hdρ,h1⟩ := base_plateau (hc.isCompact.image continuous_fst)
    p.round.region (by rintro _ ⟨x,hx,rfl⟩; exact (hD hx).1)
  have hm : Mask M D ρ q :=
    make_mask ⟨hsm,hc⟩ hD hρ hcρ hdρ (fun x hx => h1 _ ⟨x,hx,rfl⟩)
  let T := packed A p k ρ (plain q)
  have hUT := residual_to_smoothing d hk ((h φ s K hs ρ q hm).1 he)
  have hTV : SmoothingError S k (restricted T V) :=
    patch_right hA d hk hz h ideal hm (hd.trans inter_subset_left)
  have eq : restricted U V =
      restricted U T - after (restricted U T) V + after U (restricted T V) := by
    funext n
    apply ContinuousLinearMap.ext
    intro v
    simp only [restricted,after,Pi.sub_apply,Pi.add_apply,sub_apply,add_apply,comp_apply,id_apply,map_sub]
    abel
  change SemiclassicalResidual S k (restricted U V)
  rw [eq]
  exact smoothing_to_residual d hk (smoothing_add
    (smoothing_sub hUT (ideal _ _ hv hUT).2) (ideal _ _ hu hTV).1)

theorem mask_criterion (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0)) :
    OrdinaryComposition A p S k ↔ MaskProducts A p S k ∧ ResidualIdeal A p S k :=
  ⟨fun hh => ⟨mask_of_ordinary hA hk hz hh,ideal_of_ordinary hA d hk hz hh⟩,
    fun hh => compose_on_tests hA d hk hz (test_of_mask hA d hk hz hh.1 hh.2) hh.2⟩

#print axioms mask_criterion
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

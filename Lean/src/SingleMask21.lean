import LocalPartition21

/-! Two elementary products, each with one fixed real cutoff.
All symbols and remainders are evaluated in one chart. -/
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


def plain (q : Slice ℂ) : Sym := fun _ => (q,0)
def Mask (M : Model ℂ) (D : Set ℂ) (φ : C(ℂ,ℝ)) (q : Slice ℂ) :=
  SmoothTest q ∧ Supported M D φ (plain q) (tsupport q)

theorem make_mask {q : Slice ℂ} (hs : SmoothTest q) (hd : tsupport q ⊆ phaseOpen M D)
    {φ : C(ℂ,ℝ)} (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hh : tsupport φ ⊆ D)
    (he : ∀ x ∈ tsupport q, ∀ᶠ z in 𝓝 x.1, φ z = 1) : Mask M D φ q := by
  refine ⟨hs,hf,hc,hh,hs.2.isCompact,hd,he,smooth_sequence hs.1 hs.2,
    smooth_sequence (a:=(0 : Slice ℂ)) contDiff_const
      (HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)),?_⟩
  intro n x hx
  simp [plain,valueAt,image_eq_zero_of_notMem_tsupport hx]

theorem submask {q b : Slice ℂ} {φ : C(ℂ,ℝ)} (h : Mask M D φ q)
    (hb : SmoothTest b) (ht : tsupport b ⊆ tsupport q) : Mask M D φ b := by
  obtain ⟨_,hf,hc,hh,_,hd,he,_⟩ := h
  exact make_mask hb (ht.trans hd) hf hc hh (fun x hx => he x (ht hx))

def MaskProducts (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ φ s K, Supported M D φ s K → ∀ ψ q, Mask M D ψ q →
    let U := packed A p k φ s
    let T := packed A p k ψ (plain q)
    ((∀ x ∈ (calculus A p S k).support U, ∀ᶠ y in 𝓝 x, q y = 1) →
      SemiclassicalResidual S k (restricted U T)) ∧
    (∀ W : Set PhasePt, IsOpen W → tsupport q ⊆ W →
      (∀ᶠ n in atTop, ∀ y ∈ W, valueAt s n y = 1) →
      SemiclassicalResidual S k (restricted T U))

theorem mask_of_ordinary (hA : ZeroEstimate A) (hk : ∀ n, 1 ≤ k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (h : OrdinaryComposition A p S k) :
    MaskProducts A p S k := by
  intro φ s K hs ψ q hq
  let U := packed A p k φ s
  let T := packed A p k ψ (plain q)
  let Ψ := calculus A p S k
  have hp (n) : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have hu : Ψ.admissible U := packed_test hA hp hz hs
  have ht : Ψ.admissible T := packed_test hA hp hz hq.2
  constructor
  · intro he
    apply h U T hu ht (live_compact hu)
    apply finite_core hu
    intro x _
    apply or_iff_not_imp_left.mpr
    intro hx
    obtain ⟨V,hv,ho,hx'⟩ := mem_nhds_iff.mp (he x hx)
    refine ⟨plain q,exact_rep hq.2,V,ho,hx',Eventually.of_forall ?_⟩
    intro n y hy
    simp [plain,valueAt,show q y = 1 from hv hy]
  intro W ho hw he
  apply h T U ht hu (live_compact ht)
  apply finite_core ht
  intro x _
  apply or_iff_not_imp_left.mpr
  intro hx
  have hr : SmoothingError S k (T-T) := by
    rw [sub_self]
    exact ⟨fun r => ⟨0,Eventually.of_forall fun n => by simp⟩,
      fun l r => ⟨0,fun n i j v _ w _ => by simp⟩⟩
  exact ⟨s,exact_rep hs,W,ho,hw (carrier A p S k hq.2 hr hx),he⟩

#print axioms mask_of_ordinary
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

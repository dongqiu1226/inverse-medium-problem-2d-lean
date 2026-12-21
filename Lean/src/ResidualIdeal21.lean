import WaveTests21

/-! The residual ideal follows from the local product rule itself.
The zero input deals with products on the right. For the other order
we subtract two cutoffs with the same local identity germ. -/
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


def after (Q B : Family (Waves ν)) : Family (Waves ν) := fun n => (Q n).comp (B n)

def ResidualIdeal (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ Q R, (calculus A p S k).admissible Q → SmoothingError S k R →
    SmoothingError S k (after Q R) ∧ SmoothingError S k (after R Q)

theorem small_moderate (h : SmoothingError S k Q) : Moderate (scale k) Q := by
  obtain ⟨C,hC⟩ := h.1 0
  refine ⟨0,|C|,abs_nonneg _,?_⟩
  filter_upwards [hC] with n hn
  simp only [pow_zero,inv_one,mul_one] at *
  exact hn.trans (le_abs_self C)

theorem add_small (hq : Moderate (scale k) Q) (hb : SmoothingError S k B)
    (hk : ∀ n, 1 ≤ k n) : Moderate (scale k) (Q+B) := by
  obtain ⟨m,C,hc,hC⟩ := hq
  obtain ⟨L,hL⟩ := hb.1 0
  refine ⟨m,C+|L|,by positivity,?_⟩
  filter_upwards [hC,hL] with n hn hl
  rw [Pi.add_apply,add_mul]
  rw [pow_zero,mul_one] at hl
  refine (norm_add_le _ _).trans (add_le_add hn ?_)
  have hone : 1 ≤ (scale k n ^ m)⁻¹ := by
    rw [← inv_pow]
    exact one_le_pow₀ (by simpa [scale] using hk n)
  exact (hl.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hone)

theorem empty_support (p : Transfer ν M a D f) (A : Op ℂ LocalOp)
    (h : SmoothingError S k Q) : (calculus A p S k).admissible Q ∧
    (calculus A p S k).support Q = ∅ := by
  obtain ⟨φ,hφ,hcφ,hdφ,_⟩ := base_plateau (isCompact_empty (X:=ℂ))
    p.round.region (empty_subset _)
  let s : Sym := fun _ => (0,0)
  have seq := smooth_sequence (a:=(0 : Slice ℂ)) contDiff_const
    (HasCompactSupport.intro isCompact_empty (fun _ _ => rfl))
  have hs : Supported M D φ s ∅ := by
    refine ⟨hφ,hcφ,hdφ,isCompact_empty,empty_subset _,by simp,seq,seq,?_⟩
    simp [s,valueAt]
  have eq : packed A p k φ s = 0 := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp [packed,s]
  have he : SmoothingError S k (Q - packed A p k φ s) := by simpa [eq]
  exact ⟨⟨small_moderate h,s,φ,∅,hs,he⟩,subset_empty_iff.mp (carrier A p S k hs he)⟩

theorem ideal_of_ordinary (hA : ZeroEstimate A) (d : Resolution S)
    (hk : ∀ n, 1 ≤ k n) (hz : Tendsto (scale k) atTop (𝓝 0))
    (prod : OrdinaryComposition A p S k) : ResidualIdeal A p S k := by
  intro Q R hq hr
  let Ψ := calculus A p S k
  have err (U V) (hu : Ψ.admissible U) (hv : Ψ.admissible V)
      (he : Ψ.support U ⊆ Ψ.core V) : SmoothingError S k (restricted U V) :=
    local_error d hk prod U V hu hv (fun _ _ => or_iff_not_imp_left.mpr (fun hn => he hn))
  constructor
  · obtain ⟨q,hsm,hc,hd,he⟩ := plateau (live_compact hq) (phase_open p) (confined A p S k Q hq)
    obtain ⟨T,ht,_,ht1⟩ := exact_symbol A p S k hA
      (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz hsm hc hd
    have hcore : Ψ.support Q ⊆ Ψ.core T := fun x hx => ht1 x (he x hx)
    have hs : SmoothingError S k (T-(T+R)) := by
      simpa using smoothing_sub (smoothing_sub hr hr) hr
    obtain ⟨ht',_,hi⟩ := transfer_admissible hs ht (add_small ht.1 hr hk)
    have eq : after Q R = restricted Q T - restricted Q (T+R) := by
      funext n
      apply ContinuousLinearMap.ext
      intro x
      simp only [after,restricted,Pi.sub_apply,Pi.add_apply,comp_apply,sub_apply,add_apply,
        id_apply,map_sub,map_add]
      abel
    rw [eq]
    exact smoothing_sub (err Q T hq ht hcore) (err Q _ hq ht' (hcore.trans hi))
  obtain ⟨ha,hem⟩ := empty_support p A hr
  have eq : after R Q = R - restricted R Q := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp only [after,restricted,Pi.sub_apply,comp_apply,sub_apply,id_apply,map_sub]
    abel
  rw [eq]
  exact smoothing_sub hr (err R Q ha hq (by rw [hem]; exact empty_subset _))

#print axioms ideal_of_ordinary
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

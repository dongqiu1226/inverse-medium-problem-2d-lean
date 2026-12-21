import EnergyCut21
/-! A fixed compact spectral cutoff and the compact-profile calculus
suffice for functions which have no uniform estimates at zero or
infinity, provided only their sampled values are uniformly bounded. -/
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


/-- Ordinary compactly supported spectral profiles with two compact
parameters. Only their common compact support and local jets enter. -/
def CompactAction (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  let Ψ := calculus A p S k
  ∀ g : ℝ × ℝ × ℝ → ℝ, (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    ∀ z : ℝ, ContDiffAt ℝ ∞ g (u,v,z)) →
  ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 →
  (∀ u v z, z ∉ K → g (u,v,z) = 0) →
  (∀ j : ℕ, ∃ L : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    ∀ z ∈ K, ‖iteratedFDeriv ℝ j g (u,v,z)‖ ≤ L) →
  ∀ u v : ℕ → ℝ, (∀ n, u n ∈ Icc (0:ℝ) 1) → (∀ n, v n ∈ Icc (0:ℝ) 1) →
  ∀ C : Family (Waves ν), (∀ n j : ℕ, ∀ w ∈ S.D j,
    C n w = (g (u n,v n,((j:ℝ)+1/2)/k n):ℂ) • w) →
  ∀ Q, Ψ.admissible Q →
    let P := fun n => (Q n).comp (C n)
    Ψ.admissible P ∧ Ψ.support P ⊆ Ψ.support Q ∧
      ∀ x ∈ Ψ.core Q, (∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U,
        g (u n,v n,chartEnergy f y) = 1) → x ∈ Ψ.core P

/-- Fixed smooth cutoff equal to the identity near the compact
microsupport. There is no shifting parameter in this estimate. -/
def CutoffError (A : Op ℂ LocalOp) (p : Transfer ν M a D f)
    (S : SphereChart (Waves ν)) (k : ℕ → ℝ) :=
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ioi 0 →
    ∀ L, SpectralAction S k χ L →
    ∀ Q, (calculus A p S k).admissible Q →
    (∀ x ∈ (calculus A p S k).support Q, ∀ᶠ y in 𝓝 x, χ (chartEnergy f y) = 1) →
    SemiclassicalResidual S k (fun n => (Q n).comp (L n) - Q n)

theorem compact_jets {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ∀ z : ℝ, ContDiffAt ℝ ∞ g (u,v,z))
    {K : Set ℝ} (hk : IsCompact K) (j : ℕ) :
    ∃ L : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∀ z ∈ K, ‖iteratedFDeriv ℝ j g (u,v,z)‖ ≤ L := by
  have h := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod hk)
  have hc : ContinuousOn (iteratedFDeriv ℝ j g) (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ K)) := by
    rintro ⟨u,v,z⟩ h'
    exact ((hg u h'.1 v h'.2.1 z).continuousAt_iteratedFDeriv (k:=j)
      (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
  obtain ⟨L,hL⟩ := h.exists_bound_of_continuousOn hc
  exact ⟨L,fun u hu v hv z hz => hL (u,v,z) ⟨hu,hv,hz⟩⟩

theorem all_multipliers (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (test : EuclideanPackets A)
    (action : CompactAction A p S k) (cut : CutoffError A p S k) :
    ParametricMultiplier S k (chartEnergy f) (calculus A p S k) := by
  intro g hg u v hu hv bound C hC Q hq
  obtain ⟨L,hL⟩ := bound
  let c := fun n j : ℕ => (g (u n,v n,((j:ℝ)+1/2)/k n):ℂ)
  have hc (n j) : ‖c n j‖ ≤ L := by
    simpa only [c,Complex.norm_real,Real.norm_eq_abs] using hL n j
  obtain ⟨b,B,hb,hB,hwin⟩ := energy_window hq
  obtain ⟨χ,hm⟩ := exists_mask hb hB
  have ha (z) : |χ z| ≤ 1 := by
    rw [abs_of_nonneg (hm.2.2.2.1 z).1]
    exact (hm.2.2.2.1 z).2
  obtain ⟨D,hD,_⟩ := d.multipliers k hk χ hm.1 hm.2.1 ha
  have hne (x) (hx : x ∈ (calculus A p S k).support Q) :
      ∀ᶠ y in 𝓝 x, χ (chartEnergy f y) = 1 :=
    (energy_neighborhood hq hx (hwin x hx)).mono
      (fun y hy => hm.2.2.2.2 _ (Ioo_subset_Icc_self hy))
  have hr := cut χ hm.1 hm.2.1 hm.2.2.1 D hD Q hq hne
  let U := fun n => (Q n).comp ((D n).comp (C n))
  let V := fun n => (Q n).comp (C n)
  have eq : U - V = (fun n => ((Q n).comp (D n) - Q n).comp (C n)) := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp only [U,V,Pi.sub_apply,sub_apply,comp_apply]
  have he : SmoothingError S k (U-V) := by
    rw [eq]
    exact residual_to_smoothing d hk (residual_right d hc hC hr)
  have hsm := localized_smooth hm hg
  have hs (u v z : ℝ) (hz' : z ∉ tsupport χ) : localized χ g (u,v,z) = 0 :=
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz') _
  have hdiag (n j) (w) (hw : w ∈ S.D j) :
      ((D n).comp (C n)) w = (localized χ g (u n,v n,((j:ℝ)+1/2)/k n):ℂ) • w := by
    rw [comp_apply,hC n j w hw,map_smul,hD n j w hw,smul_smul]
    simp only [localized,Complex.ofReal_mul]
    rw [mul_comm]
  obtain ⟨hU,hsub,hcore⟩ := action _ hsm _ hm.2.1 hm.2.2.1 hs
    (compact_jets hsm hm.2.1) u v hu hv _ hdiag Q hq
  obtain ⟨hV,hsub',hcore'⟩ := transfer_admissible he hU
    (moderate_right hk hq.1 (sampled_norm d hc hC))
  refine ⟨hV,hsub'.trans hsub,?_⟩
  intro x hx help
  obtain ⟨W,hW,hw⟩ := help
  have low := packet_transfer p (fun n => inv_pos.mpr (zero_lt_one.trans_le (hk n))) hz test
  have hh := hne x (disjoint_germs A p S k hz low Q hx)
  apply hcore'
  refine hcore x hx ⟨W ∩ {y | χ (chartEnergy f y) = 1},inter_mem hW hh,?_⟩
  filter_upwards [hw] with n hn
  intro y hy
  exact (congrArg₂ (· * ·) hy.2 (hn y hy.1)).trans (one_mul _)

#print axioms all_multipliers
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

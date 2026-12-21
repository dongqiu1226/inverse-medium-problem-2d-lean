import FiniteCore21

/-! A bounded multiplier at the sampled frequencies need not have
a globally bounded symbol. It preserves the off-band residual. -/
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

theorem sampled_norm (d : Resolution S) {c : ℕ → ℕ → ℂ} {L : ℝ}
    (hc : ∀ n i, ‖c n i‖ ≤ L)
    (h : ∀ n i, ∀ x ∈ S.D i, B n x = c n i • x) : ∀ n, ‖B n‖ ≤ L := by
  intro n
  obtain ⟨T,ht,he,_⟩ := d.diagonal (c n) L ((norm_nonneg _).trans (hc n 0)) (hc n)
  have eq : B n = T := d.extend (fun j x hx => (h n j x hx).trans (he j x hx).symm)
  rwa [eq]

theorem residual_right {c : ℕ → ℕ → ℂ} {L : ℝ} (d : Resolution S)
    (hc : ∀ n i, ‖c n i‖ ≤ L) (h : ∀ n i, ∀ x ∈ S.D i, B n x = c n i • x)
    (hq : SemiclassicalResidual S k Q) :
    SemiclassicalResidual S k (fun n => (Q n).comp (B n)) := by
  intro l r
  obtain ⟨C,hC⟩ := hq l r
  refine ⟨C*L,?_⟩
  intro n
  obtain ⟨T,ht,he⟩ := hC n
  refine ⟨T.comp (B n),?_,?_⟩
  · exact (opNorm_comp_le _ _).trans ((mul_le_mul ht (sampled_norm d hc h n)
      (norm_nonneg _) ((norm_nonneg _).trans ht)).trans_eq (by ring))
  intro i j x hx y hy
  simp only [comp_apply,h n i x hx,map_smul,inner_smul_left,he i j x hx y hy]
  ring

theorem smoothing_sub {U V : Family (Waves ν)} (hu : SmoothingError S k U)
    (hv : SmoothingError S k V) : SmoothingError S k (U - V) := by
  constructor
  · intro r
    obtain ⟨C,hC⟩ := hu.1 r
    obtain ⟨D,hD⟩ := hv.1 r
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with i hi hj
    rw [Pi.sub_apply,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hi hj)
  intro l r
  obtain ⟨C,hC⟩ := hu.2 l r
  obtain ⟨D,hD⟩ := hv.2 l r
  refine ⟨C+D,?_⟩
  intro n i j x hx y hy
  rw [Pi.sub_apply,sub_apply,inner_sub_left]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add (hC n i j x hx y hy) (hD n i j x hx y hy)).trans_eq (by ring)

theorem transfer_germ {U V : Family (Waves ν)} (hr : SmoothingError S k (U-V))
    (b : ℂ) : Germ A p S k U b ⊆ Germ A p S k V b := by
  rintro x ⟨s,⟨φ,K,hs,h⟩,W,ho,hx,hv⟩
  refine ⟨s,⟨φ,K,hs,?_⟩,W,ho,hx,hv⟩
  have he := smoothing_sub h hr
  rwa [show U - packed A p k φ s - (U - V) = V - packed A p k φ s by abel] at he

theorem transfer_admissible {U V : Family (Waves ν)} (hr : SmoothingError S k (U-V))
    (hu : (calculus A p S k).admissible U) (hv : Moderate (scale k) V) :
    (calculus A p S k).admissible V ∧
    (calculus A p S k).support V ⊆ (calculus A p S k).support U ∧
    (calculus A p S k).core U ⊆ (calculus A p S k).core V := by
  obtain ⟨_,s,φ,K,hs,h⟩ := hu
  refine ⟨⟨hv,s,φ,K,hs,?_⟩,compl_subset_compl.mpr (transfer_germ hr 0),transfer_germ hr 1⟩
  have he := smoothing_sub h hr
  rwa [show U - packed A p k φ s - (U - V) = V - packed A p k φ s by abel] at he

theorem moderate_right (hk : ∀ n, 1 ≤ k n) (hq : Moderate (scale k) Q)
    {L : ℝ} (hb : ∀ n, ‖B n‖ ≤ L) : Moderate (scale k) (fun n => (Q n).comp (B n)) := by
  obtain ⟨m,C,hc,hC⟩ := hq
  have hl := (norm_nonneg _).trans (hb 0)
  refine ⟨m,C*L,mul_nonneg hc hl,?_⟩
  filter_upwards [hC] with n hn
  exact (opNorm_comp_le _ _).trans ((mul_le_mul hn (hb n) (norm_nonneg _)
    ((norm_nonneg _).trans hn)).trans_eq (by ring))

#print axioms transfer_admissible
#print axioms residual_right
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

import ChartReduction21

/-! The smoothing ideal for the chart is stable under bounded spectral
multipliers. In particular products of test operators descend to the
same class for every choice of representative. -/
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


theorem smoothing_add {U V : Family (Waves ν)}
    (hu : SmoothingError S k U) (hv : SmoothingError S k V) :
    SmoothingError S k (U + V) := by
  have h := smoothing_sub hu (smoothing_sub (smoothing_sub hu hu) hv)
  simpa using h

theorem spectral_right {c : ℕ → ℕ → ℂ} {L : ℝ} (d : Resolution S)
    (hc : ∀ n i, ‖c n i‖ ≤ L) (h : ∀ n i, ∀ x ∈ S.D i, B n x = c n i • x)
    (hq : SmoothingError S k Q) :
    SmoothingError S k (fun n => (Q n).comp (B n)) := by
  have hl := (norm_nonneg _).trans (hc 0 0)
  constructor
  · intro r
    obtain ⟨C,hC⟩ := hq.1 r
    refine ⟨C*L,?_⟩
    filter_upwards [hC] with n hn
    exact (opNorm_comp_le _ _).trans ((mul_le_mul hn (sampled_norm d hc h n)
      (norm_nonneg _) ((norm_nonneg _).trans hn)).trans_eq (by ring))
  intro l r
  obtain ⟨C,hC⟩ := hq.2 l r
  refine ⟨C*L,?_⟩
  intro n i j x hx y hy
  rw [comp_apply,h n i x hx,map_smul,inner_smul_left,norm_mul,RCLike.norm_conj,
    mul_left_comm]
  exact (mul_le_mul (hc n i) (hC n i j x hx y hy) (by positivity) hl).trans_eq (by ring)

theorem product_rep {c : ℕ → ℕ → ℂ} {L : ℝ} (d : Resolution S)
    (hc : ∀ n i, ‖c n i‖ ≤ L) (h : ∀ n i, ∀ x ∈ S.D i, B n x = c n i • x)
    {φ : C(ℂ,ℝ)} {s t : Sym}
    (he : SmoothingError S k (Q - packed A p k φ s))
    (hp : Represents A p S k (fun n => (packed A p k φ s n).comp (B n)) t) :
    Represents A p S k (fun n => (Q n).comp (B n)) t := by
  obtain ⟨ψ,K,ht,hr⟩ := hp
  refine ⟨ψ,K,ht,?_⟩
  have eq : (fun n => ((Q - packed A p k φ s) n).comp (B n)) =
      (fun n => (Q n).comp (B n)) - (fun n => (packed A p k φ s n).comp (B n)) := by
    funext n
    apply ContinuousLinearMap.ext
    intro x
    simp only [Pi.sub_apply,comp_apply,sub_apply]
  have hn := spectral_right d hc h he
  rw [eq] at hn
  simpa only [sub_add_sub_cancel] using smoothing_add hn hr

#print axioms product_rep
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end

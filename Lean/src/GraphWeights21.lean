import ChartBounds21

/-! A semiclassical Sobolev smoothing bound implies the ordinary
two-sided estimates required by the chart. The loss in passing from
semiclassical weights to ordinary degrees is paid before summing. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {k : ℕ → ℝ} {S : SphereChart (Waves ν)}
set_option maxHeartbeats 1500000

def graphWeight (h : ℝ) (i j l : ℕ) :=
  ((1+h*((i:ℝ)+1/2)) * (1+h*((j:ℝ)+1/2)))^l

def SemiclassicalResidual (S : SphereChart (Waves ν)) (k : ℕ → ℝ)
    (R : Family (Waves ν)) :=
  ∀ l d : ℕ, ∃ C : ℝ, ∀ n, ∃ T : Waves ν →L[ℂ] Waves ν,
    ‖T‖ ≤ C * scale k n ^ d ∧
    ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j,
      inner ℂ (T x) y = (graphWeight (scale k n) i j l : ℂ) * inner ℂ (R n x) y

theorem graph_weight_cost {h : ℝ} (hp : 0 < h) (hu : h ≤ 1) (i j l : ℕ) :
    h^(2*l) * ((1+(i:ℝ))*(1+(j:ℝ)))^l ≤ graphWeight h i j l := by
  rw [pow_mul,← mul_pow,graphWeight]
  apply pow_le_pow_left₀ (by positivity)
  rw [show h^2*((1+(i:ℝ))*(1+(j:ℝ))) = h*(1+(i:ℝ))*(h*(1+(j:ℝ))) by ring]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem graph_zero (d : Resolution S) (T U : Waves ν →L[ℂ] Waves ν)
    (h : ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j, inner ℂ (T x) y = inner ℂ (U x) y) :
    T = U := by
  apply d.extend
  intro i x hx
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  let v := T x - U x
  have sum := (innerSL ℂ v).hasSum (d.synthesis v)
  have z : (fun j => innerSL ℂ v (d.mode j v)) = fun _ : ℕ => (0:ℂ) := by
    funext j
    change inner ℂ (T x - U x) (d.mode j v) = 0
    rw [inner_sub_left,h i j x hx _ (d.degree j v),sub_self]
  exact sum.unique (by rw [z]; exact hasSum_zero)

theorem residual_to_smoothing (d : Resolution S) (hk : ∀ n, 1 ≤ k n)
    {R : Family (Waves ν)} (hg : SemiclassicalResidual S k R) :
    SmoothingError S k R := by
  apply smoothing_from_graphs
  · intro r
    obtain ⟨C,hC⟩ := hg 0 r
    refine ⟨C,Eventually.of_forall fun n => ?_⟩
    obtain ⟨T,hT,he⟩ := hC n
    have eq : T = R n := graph_zero d T (R n) (by simpa [graphWeight] using he)
    exact eq ▸ hT
  intro l r
  obtain ⟨C,hC⟩ := hg l (r+2*l)
  refine ⟨C,?_⟩
  intro n i j x hx y hy
  obtain ⟨T,hT,he⟩ := hC n
  have hp : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  have hu : scale k n ≤ 1 := inv_le_one_of_one_le₀ (hk n)
  have hn : 0 ≤ graphWeight (scale k n) i j l := by unfold graphWeight; positivity
  have ht := norm_inner_le_norm (T x) y (𝕜:=ℂ)
  rw [he i j x hx y hy,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hp (2*l))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (graph_weight_cost hp hu i j l)
    (norm_nonneg _)).trans (ht.trans ?_)
  have hb := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg y)).trans_eq ?_
  rw [pow_add]
  ring

#print axioms residual_to_smoothing
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end


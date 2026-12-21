import MidpointMollifier

/-!
Lemma 2.1. Finite families of smooth potentials on the whole plane.
Both the smoothing radius and the support ball are fixed before the
medium is selected. The rough coefficient is never differentiated
twice. A geometric motion hypothesis is still required for the prior
existence of a positive potential on a larger disk.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

open Mollify

def mask (L : ℝ) (hL : 0 ≤ L) : ContDiffBump (0:Plane) where
  rIn := L+1
  rOut := L+2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

def trim (L : ℝ) (hL : 0 ≤ L) (f : Fn) (x : Plane) := mask L hL x * f x

theorem trim_local {L : ℝ} (hL : 0 ≤ L) (f : Fn) {x : Plane} (hx : ‖x‖ ≤ L) :
    trim L hL f =ᶠ[𝓝 x] f := by
  have ha : ‖x‖ < L+1 := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds ha)] with y hy
  have hb : y ∈ Metric.closedBall (0:Plane) (mask L hL).rIn := by
    change y ∈ Metric.closedBall (0:Plane) (L+1)
    simpa [Metric.mem_closedBall] using (show ‖y‖ < L+1 from hy).le
  rw [trim,(mask L hL).one_of_mem_closedBall hb,one_mul]

theorem trim_smooth {L : ℝ} (hL : 0 ≤ L) {f : Fn} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (trim L hL f) :=
  (mask L hL).contDiff.mul hf

theorem trim_exterior {L : ℝ} (hL : 0 ≤ L) (f : Fn) {x : Plane} (hx : L+2 ≤ ‖x‖) :
    trim L hL f x = 0 := by
  have he : (mask L hL).rOut ≤ dist x 0 := by
    change L+2 ≤ dist x 0
    rwa [dist_zero_right]
  rw [trim,(mask L hL).zero_of_le_dist he,zero_mul]

theorem disk_nontrivial {B : ℝ} (hB : 0 < B) :
    (Metric.closedBall (0:Plane) B).Nontrivial := by
  have hn : ‖B • basis 0‖ = B := by
    rw [norm_smul,basis_norm,Real.norm_eq_abs,abs_of_pos hB,mul_one]
  have he : B • basis 0 ≠ (0:Plane) := norm_pos_iff.mp (by rw [hn]; exact hB)
  refine ⟨B • basis 0,?_,0,Metric.mem_closedBall_self hB.le,he⟩
  simp [Metric.mem_closedBall,hn]

theorem small_mollifier {L B C G d : ℝ} (hl : L < B) (hC : 0 < C)
    (hG : 0 < G) (hd : 0 < d) :
    ∃ (w : Fn) (r : ℝ), LocalWeight w r ∧ ContDiff ℝ ∞ w ∧
      L+r < B ∧ 3*G*((C^2+C^4)*r) ≤ d := by
  let M := 3*G*(C^2+C^4)
  have hM : 0 < M := by unfold M; positivity
  let r := min ((B-L)/2) (d/M)
  have hr : 0 < r := lt_min (half_pos (sub_pos.mpr hl)) (div_pos hd hM)
  obtain ⟨w,h₀,h₁⟩ := weight_exists hr
  refine ⟨w,r,h₀,h₁,?_,?_⟩
  · have h : r ≤ (B-L)/2 := min_le_left _ _
    linarith
  · have h : r*M ≤ d := (le_div_iff₀ hM).mp (min_le_right _ _)
    unfold M at h
    linarith

/-- The nonempty input is explicit. The selected family consists
of smooth compactly supported potentials, and a single margin works
on the entire prescribed closed ball for all rough metrics. -/
theorem uniform_smooth {A : Set Fn} {C R L ρ : ℝ}
    (ha : compactC1 A) (hne : A.Nonempty)
    (hm : ∀ m ∈ A, Coefficient m C) (hf : ∀ m ∈ A, flatOutside m R)
    (hl : ∀ m ∈ A, leaves m R) (hL : 0 ≤ L) (hLρ : L < ρ) (hr : R < ρ)
    (hi : LocalInverse) (hg : CircleExistence C ρ) :
    ∃ (d : ℝ) (K : Finset Fn), 0 < d ∧
      (∀ g ∈ K, ContDiff ℝ ∞ g ∧ ∀ x : Plane, L+2 ≤ ‖x‖ → g x = 0) ∧
      ∀ m ∈ A, ∃ g ∈ K, ∀ x : Plane, ‖x‖ ≤ L → Positive m g d x := by
  classical
  let B := (L+ρ)/2
  have hLB : L < B := by unfold B; linarith
  have hB := hL.trans_lt hLB
  have hρ := hL.trans_lt hLρ
  let S := Metric.closedBall (0:Plane) B
  have hs : S ⊆ Metric.ball (0:Plane) ρ := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by unfold B; linarith))
  obtain ⟨d,G,J,hd,hG,hJ,hJ',_⟩ := uniform_layers ha hm hf hl
    (isCompact_closedBall _ _) (disk_nontrivial hB) hs hr hρ hi hg
  obtain ⟨n,hn⟩ := hne
  obtain ⟨w,r,hw,hw',hB',hr'⟩ := small_mollifier hLB (hm n hn).cp hG hd
  let J' := J.filter (fun f => ∃ m ∈ A, ∀ x ∈ S, Positive m f d x)
  let g := fun f => trim L hL (regularize w B f)
  refine ⟨d/4,J'.image g,by positivity,?_,?_⟩
  · intro u hu
    obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_,m,_,hp⟩ := Finset.mem_filter.mp hf'
    exact ⟨trim_smooth hL (smoothed_smooth hw hw' (extension_cont hB hp)),
      fun x hx => trim_exterior hL _ hx⟩
  · intro m h
    obtain ⟨f,he,hp⟩ := hJ m h
    have he' : f ∈ J' := Finset.mem_filter.mpr ⟨he,m,h,hp⟩
    refine ⟨g f,Finset.mem_image_of_mem _ he',?_⟩
    intro x hx
    have ht : ‖x‖+r < B := by linarith
    exact (regularized_positive (hm m h) hB hd hw hw' hr' hp (hJ' f he) ht).transfer
      (trim_local hL _ hx)

#print axioms trim_local
#print axioms trim_smooth
#print axioms trim_exterior
#print axioms disk_nontrivial
#print axioms small_mollifier
#print axioms uniform_smooth

end Helmholtz.Concentration.Shortening.Rounding
end

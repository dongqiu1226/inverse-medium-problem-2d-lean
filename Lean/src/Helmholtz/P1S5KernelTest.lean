import Helmholtz.P1S5PolarFamily

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
For a fixed smooth test, bound the full inverse Jacobi profile in
polar coordinates. The radius singularity is kept out of the profile.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1300000

variable {s r c B : ℝ} {f : Plane → ℝ} {g : Coeffs} {p : Joint}

def amplitude (hs : 1 < s) (f : Plane → ℝ) (p : Polar) :=
  2 * f p.1 * disk hs (endpoint p)

def inverseTest (hs : 1 < s) (f : Plane → ℝ) (g : Coeffs) (p : Polar) :=
  amplitude hs f p / g.D p / g.J p

theorem amplitude_smooth (hs : 1 < s) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 2 (amplitude hs f) :=
  (contDiff_const.mul ((hf.of_le (show (2:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).comp contDiff_fst)).mul
    ((disk hs).contDiff.comp endpoint_smooth)

theorem bounded_inverse (hs : 1 < s) (B : ℝ) (hc : 0 < c)
    (hf : ContDiff ℝ ∞ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Coeffs) (p : Polar), p ∈ domain (2*s) →
      g.Good c B p → Bounded M (inverseTest hs f g) p := by
  let I := {i : Coeffs × Polar // i.2 ∈ domain (2*s) ∧ i.1.Good c B i.2}
  let X (i : I) := i.val.2
  let G (i : I) := i.val.1
  have hs' (i : I) : X i ∈ domain (2*s) := i.property.1
  have h (i : I) : (G i).Good c B (X i) := i.property.2
  have hr : Uniform X (fun _ p => p.2.1) :=
    uniform_fixed (domain_compact (2*s)) hs' (by fun_prop)
  have h₁ : Uniform X (fun _ _ => 1) :=
    uniform_fixed (domain_compact (2*s)) hs' contDiff_const
  have ha : Uniform X (fun i => (G i).a) := ⟨B,fun i => (h i).a⟩
  have hl : Uniform X (fun i => (G i).l) := ⟨B,fun i => (h i).l⟩
  have hb : Uniform X (fun i => (G i).b₀) := ⟨B,fun i => (h i).b₀⟩
  have hu : Uniform X (fun i => (G i).b₁) := ⟨B,fun i => (h i).b₁⟩
  have hd : Uniform X (fun i => (G i).D) := (ha.add (hr.mul hl)).add ((hr.mul hr).mul hb)
  have hj : Uniform X (fun i => (G i).J) := h₁.add ((hr.mul hr).mul hu)

  have hn : Uniform X (fun _ => amplitude hs f) :=
    uniform_fixed (domain_compact (2*s)) hs' (amplitude_smooth hs hf)
  have hz : Uniform X (fun i => inverseTest hs f (G i)) :=
    (hn.div hd hc (fun i => (h i).hd)).div hj hc (fun i => (h i).hj)
  obtain ⟨M,hM⟩ := hz
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro g p hp hg
  have he : Bounded M (inverseTest hs f g) p := hM ⟨(g,p),hp,hg⟩
  rwa [abs_of_nonneg he.pos]

theorem inverseTest_off (hs : 1 < s) (hr : r < s) (ht : tsupport f ⊆ ball (0:Plane) r)
    (g : Coeffs) (hp : p.1 ≠ p.2) (h : s < ‖p.1‖ ∨ s < ‖p.2‖) :
    inverseTest hs f g =ᶠ[𝓝 (coords p)] fun _ => 0 := by
  rcases h with h|h
  · have hx : s < ‖(coords p).1‖ := h
    filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hx)] with a ha
    have he : f a.1 = 0 := by
      by_contra h'
      exact (not_lt.mpr (hr.trans ha).le) (mem_ball_zero_iff.mp (ht (subset_tsupport f h')))
    simp [inverseTest,amplitude,he]
  have hy : s < ‖endpoint (coords p)‖ := by rwa [endpoint_coords p hp]
  filter_upwards [endpoint_smooth.continuous.norm.continuousAt.eventually (lt_mem_nhds hy)] with a ha
  have he : disk hs (endpoint a) = 0 :=
    (disk hs).zero_of_le_dist (by simpa [disk] using ha.le)
  simp [inverseTest,amplitude,he]

theorem inverseTest_bound (hs : 1 < s) (hr : r < s) (B : ℝ) (hc : 0 < c)
    (hf : ContDiff ℝ ∞ f) (ht : tsupport f ⊆ ball (0:Plane) r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : Coeffs, g.OnDisk s c B → ∀ p : Joint, p.1 ≠ p.2 →
      Bounded M (inverseTest hs f g) (coords p) := by
  obtain ⟨M,hM,hu⟩ := bounded_inverse hs B hc hf
  refine ⟨M,hM,?_⟩
  intro g hg p hp
  by_cases h : s < ‖p.1‖ ∨ s < ‖p.2‖
  · have h₀ : Bounded M (fun _ : Polar => (0:ℝ)) (coords p) := by
      refine ⟨contDiffAt_const,?_⟩
      intro i hi
      cases i with
      | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero] using hM
      | succ i => simpa using hM
    exact h₀.congr (inverseTest_off hs hr ht g hp h)
  push Not at h
  apply hu _ _ _ (hg p hp h.1 h.2)
  apply coords_mem hp (by linarith [h.1])
  unfold radius
  linarith [norm_sub_le p.2 p.1,h.1,h.2]

#print axioms amplitude_smooth
#print axioms bounded_inverse
#print axioms inverseTest_off
#print axioms inverseTest_bound
end Helmholtz.P1S5Polar
end

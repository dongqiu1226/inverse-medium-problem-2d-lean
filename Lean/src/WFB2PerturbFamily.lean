import Helmholtz.P1S5Closure

/-! Lemma 5.5, lines 1665–1684. A single two-sided interval works
for a fixed test source over the entire C⁴ compactification.
This constructs actual L²/L∞ representatives. It does not assume
or assert simplicity of the perturbed media. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
variable {S : Set Medium} {f : Plane → ℝ}

theorem test_outside (hs : tsupport f ⊆ ball (0:Plane) 1) (x : Plane) (hx : 1 ≤ ‖x‖) :
    f x = 0 := by
  by_contra h
  exact (not_lt.mpr hx) (by simpa [mem_ball] using hs (subset_tsupport _ h))

theorem uniform_test_positive (hs : SimpleFamily S) (hf : Continuous f)
    (hk : tsupport f ⊆ ball (0:Plane) 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a : Param S, ∀ x, 0 < (media hs a).n x + t * f x := by
  let : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  let K := (univ : Set (Param S)) ×ˢ closedBall (0:Plane) 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  let F := fun p : ℝ × Param S × Plane =>
    (media hs p.2.1).n p.2.2 + p.1 * f p.2.2
  have hF : Continuous F := ((evaluation hs).comp continuous_snd).add
    (continuous_fst.mul (hf.comp continuous_snd.snd))
  have hm : ({0} : Set ℝ) ×ˢ K ⊆ F ⁻¹' Ioi 0 := by
    rintro ⟨t,a,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    change 0 < (media hs a).n x + t * f x
    simpa only [ht,zero_mul,add_zero] using (media hs a).pos x
  obtain ⟨V,U,hV,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_Ioi.preimage hF) hm
  filter_upwards [hV.mem_nhds (h₁ (mem_singleton (0:ℝ)))] with t ht
  intro a x
  rcases le_total ‖x‖ 1 with hx|hx
  · exact h₃ (show (t,a,x) ∈ V ×ˢ U from ⟨ht,h₂ ⟨mem_univ _,by simpa using hx⟩⟩)
  rw [test_outside hk x hx,mul_zero,add_zero]
  exact (media hs a).pos x

theorem package_medium {g : Plane → ℝ} (hc : Continuous g) (hp : ∀ x, 0 < g x)
    (he : ∀ x, 1 ≤ ‖x‖ → g x = 1) : ∃ u : Medium, u.n = g := by
  let w := fun x => g x - 1
  have hk : HasCompactSupport w := by
    apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (sub_eq_zero.mpr (he x h.le))
  have hw : Continuous w := hc.sub continuous_const
  have h₂ : MemLp w 2 volume := hw.memLp_of_hasCompactSupport hk
  have hInf : MemLp w ⊤ volume := hw.memLp_of_hasCompactSupport hk
  exact ⟨⟨g,hc,hp,he,h₂.toLp _,hInf.toLp _,h₂.coeFn_toLp,hInf.coeFn_toLp⟩,rfl⟩

theorem uniform_test_media (hs : SimpleFamily S) (hf : ContDiff ℝ ∞ f)
    (hk : tsupport f ⊆ ball (0:Plane) 1) :
    ∃ d : Param S → ℝ → Medium, (∀ a, d a 0 = media hs a) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ a : Param S,
        (∀ x, (d a t).n x = (media hs a).n x + t * f x) ∧
        ContDiff ℝ 4 (d a t).n := by
  have hp := uniform_test_positive hs hf.continuous hk
  have h : ∀ a : Param S, ∀ t : ℝ, ∃ u : Medium,
      (∀ x, 0 < (media hs a).n x + t * f x) →
      u.n = fun x => (media hs a).n x + t * f x := by
    intro a t
    by_cases ht : ∀ x, 0 < (media hs a).n x + t * f x
    · obtain ⟨u,hu⟩ := package_medium (g:=fun x => (media hs a).n x + t * f x)
        ((media hs a).cont.add (continuous_const.mul hf.continuous)) ht
        (fun x hx => by simp only [(media hs a).exterior x hx,test_outside hk x hx,mul_zero,add_zero])
      exact ⟨u,fun _ => hu⟩
    exact ⟨media hs a,fun hh => (ht hh).elim⟩
  choose d hd using h
  refine ⟨d,?_,?_⟩
  · intro a
    apply medium_eq
    rw [hd a 0 (hp.self_of_nhds a)]
    simp
  · filter_upwards [hp] with t ht
    intro a
    refine ⟨congrFun (hd a t (ht a)),?_⟩
    rw [hd a t (ht a)]
    exact (media_spec hs a).2.2.1.add
      (contDiff_const.mul (hf.of_le (by norm_cast)))

#print axioms test_outside
#print axioms uniform_test_positive
#print axioms package_medium
#print axioms uniform_test_media
end Helmholtz.Interfaces.RayForms
end

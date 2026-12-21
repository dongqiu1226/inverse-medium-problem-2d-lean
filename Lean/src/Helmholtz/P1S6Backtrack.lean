import Helmholtz.P1Symbol

/-! Lemma 6.2, lines 2310–2332. Class C. Any backward trajectory starting in the source disk meets the strict incoming zone inside the observation disk. Strict convexity of the squared radius excludes a prior departure from this disk. -/
noncomputable section
open Set
namespace Helmholtz.Instability.P1Transport.Rays

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Rays P E)

theorem stay (x : P) {s t r D : ℝ} (hs : ‖R.pos (R.Φ s x)‖ ≤ D)
    (ht : ‖R.pos (R.Φ t x)‖ ≤ D) (hr : r ∈ Icc s t) :
    ‖R.pos (R.Φ r x)‖ ≤ D := by
  let z := fun u => R.pos (R.Φ u x)
  let p := fun u => R.mom (R.Φ u x)
  have hder (u : ℝ) : HasDerivAt (fun a => ‖z a‖^2) (4 * radial z p u) u := by
    convert (R.dz x u).norm_sq using 1
    unfold radial z p
    rw [real_inner_smul_right]
    ring
  by_contra! hbad
  have h₁ : s < r := lt_of_le_of_ne hr.1 (by rintro rfl;exact hbad.not_ge hs)
  have h₂ : r < t := lt_of_le_of_ne hr.2 (by rintro rfl;exact hbad.not_ge ht)
  have step {a b : ℝ} (hab : a < b) :
      ∃ c ∈ Ioo a b, 4 * radial z p c * (b-a) = ‖z b‖^2 - ‖z a‖^2 := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun s => ‖z s‖^2)
      (fun r => 4*radial z p r) hab
      (fun r _ => (hder r).continuousAt.continuousWithinAt) (fun r _ => hder r)
    exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩
  obtain ⟨a,ha,he⟩ := step h₁
  obtain ⟨b,hb,hf⟩ := step h₂
  have h₃ : 0 < 4 * radial z p a := by
    apply pos_of_mul_pos_left _ (sub_pos.mpr h₁).le
    rw [he]
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hs.trans_lt hbad))
  have hg : radial z p a + (b-a)/2 ≤ radial z p b :=
    radial_growth (R.dz x) (R.dp x) (fun u => R.escape (R.Φ u x)) (ha.2.trans hb.1).le
  have hp : 0 < 4*radial z p b := by linarith [ha.2,hb.1]
  have hn := mul_pos hp (sub_pos.mpr h₂)
  rw [hf] at hn
  exact (not_lt_of_ge (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (ht.trans hbad.le)))
    (sub_pos.mp hn)

theorem cross_annulus (x : P) (hx : ‖R.pos x‖ ≤ 1/2) :
    ∃ s ∈ Icc (-19:ℝ) 0, ‖R.pos (R.Φ s x)‖ = 5/2 ∧
      inner ℝ (R.pos (R.Φ s x)) (R.mom (R.Φ s x)) < -(1/20) ∧
      ∀ r ∈ Icc s 0, ‖R.pos (R.Φ r x)‖ ≤ 5/2 := by
  have hit {s : ℝ} : ‖R.pos (R.Φ (-s) (R.Φ s x))‖ ≤ 1/2 := by simpa [R.group,R.id] using hx
  have he : 4 < ‖R.pos (R.Φ (-19) x)‖ := by
    have h := R.time_bound (R.Φ (-19) x) (by norm_num : (0:ℝ) ≤ -(-19)) hit
    linarith
  have hc : Continuous (fun s => ‖R.pos (R.Φ s x)‖) :=
    continuous_iff_continuousAt.mpr fun s => (R.dz x s).continuousAt.norm
  have h₀ : ‖R.pos (R.Φ 0 x)‖ ≤ 5/2 := by rw [R.id]; linarith
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' (by norm_num : (-19:ℝ) ≤ 0)
    hc.continuousOn (show (5/2:ℝ) ∈ Icc _ _ from ⟨h₀,by linarith⟩)
  change ‖R.pos (R.Φ s x)‖ = 5/2 at hz
  refine ⟨s,hs,hz,?_,fun r hr => R.stay x hz.le h₀ hr⟩
  let y := R.Φ s x
  have hy : ‖R.pos (R.Φ 0 y)‖ = 5/2 := by rw [R.id];exact hz
  have hh := incoming (R.dz y) (R.dp y) (fun t => R.escape (R.Φ t y))
    (fun t => R.speed (R.Φ t y)) (by linarith) (by linarith) (neg_nonneg.mpr hs.2) hit
  rwa [R.id] at hh

#print axioms stay
#print axioms cross_annulus
end Helmholtz.Instability.P1Transport.Rays


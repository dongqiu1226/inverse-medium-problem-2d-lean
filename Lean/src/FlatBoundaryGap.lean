import ShortChordEquality

/- Lemma 5.9. One fixed interval of short chords misses both samples
for all sufficiently large real N, regardless of the physical frequency.
The two arcs are measured with the same circle parameterization. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

open BTwo Virial

def chordSize (uv : ℝ × ℝ) :=
  ‖circlePoint (1/3) uv.2 - circlePoint (1/3) uv.1‖

theorem chordSize_continuous : Continuous chordSize :=
  (((point_continuous _).comp continuous_snd).sub
    ((point_continuous _).comp continuous_fst)).norm

theorem short_gap {f : Plane → ℝ} {a : ℝ} {uv : ℝ × ℝ}
    (hc : cap (fun z => a*f z) (1/2000) (1/2000))
    (hn : cap (fun z => -(a*f z)) (1/2000) (1/2000))
    (hg : ∀ z : Plane, 1/8 < ‖z‖ → f z = 0)
    (hs : chordSize uv ≤ 1/8) :
    (circularDistance (medium f a) uv = circularDistance (medium f (-a)) uv) ∧
      ∀ k : ℝ, phaseGap f a k uv = 0 := by
  have he := short_equality hc hn le_rfl le_rfl (fun z hz => by rw [hg z hz,mul_zero])
    (endpoints_in_disk uv.1) (endpoints_in_disk uv.2)
    (circlePoint_norm (by norm_num) _) hs
  have hi : circularDistance (medium f a) uv = circularDistance (medium f (-a)) uv := by
    unfold circularDistance medium
    simp only [neg_mul]
    exact he
  refine ⟨hi,?_⟩
  rw [circular_transit,circular_transit] at hi
  intro k
  simp only [phaseGap,hi,sub_self]

theorem cap_threshold {r : ℕ} {q : Plane → ℝ}
    (hr : 2 ≤ r) (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 1 ≤ N → tsupport (profile q N 1) ⊆ K →
      ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B →
        cap (profile q N (amplitude N m b)) (1/2000) (1/2000) := by
  obtain ⟨J,hJ,hh⟩ := power_profile_jets hq hk
  refine ⟨(1/2000)/J,by positivity,?_⟩
  intro N hN hs m hm b hb
  have h : ∀ i : ℝ, i ≤ 2 → |b| * J*N^(i-m) ≤ 1/2000 := by
    intro i hi
    have hx : N^(i-m) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN
        (show i-m ≤ 0 by linarith)
    exact (mul_le_of_le_one_right (by positivity) hx).trans ((le_div_iff₀ hJ).mp hb)
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := signed_profile_cap hr hq hN hJ hs (hh N hN m b)
  exact ⟨h₀,h₁,fun z => (h₂ z).trans (h 1 (by norm_num)),
    fun z => (h₃ z).trans (h 1 (by norm_num)),fun z => (h₄ z).trans (h 2 le_rfl)⟩

theorem short_profile_threshold {c : ℝ} {r D : ℕ} {q : Plane → ℝ} {G : Plane → ℂ}
    (hc : 0 < c) (hc' : c < 1/32) (hr : 2 ≤ r) (hw : AreaWitness c r D q G) :
    ∃ B T : ℝ, 0 < B ∧ 1 ≤ T ∧ ∀ N : ℝ, T ≤ N → ∀ m : ℝ, 2 ≤ m →
      ∀ b : ℝ, |b| ≤ B →
        let f := profile q N 1
        let a := amplitude N m b
        ∀ uv : ℝ × ℝ, chordSize uv ≤ 1/8 →
        circularDistance (medium f a) uv = circularDistance (medium f (-a)) uv ∧
          ∀ k : ℝ, phaseGap f a k uv = 0 := by
  obtain ⟨R,hR,hs⟩ := profile_in_disk hc hc' hw
  obtain ⟨S,_,ho⟩ := profile_interior hc hc' hw
  obtain ⟨B,hB,h⟩ := cap_threshold hr hw.2.1 hw.2.2.1
  refine ⟨B,max R S,hB,hR.trans (le_max_left _ _),?_⟩
  intro N hN m hm b hb
  dsimp only
  intro uv hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  have h₃ := h N (hR.trans h₁) (hs N h₁) m hm
  have h₄ := h₃ b hb
  have h₅ := h₃ (-b) (by rwa [abs_neg])
  have eqp : profile q N (amplitude N m b) =
      fun z => amplitude N m b * profile q N 1 z := by funext z; simp [profile]
  have eqm : profile q N (amplitude N m (-b)) =
      fun z => -(amplitude N m b * profile q N 1 z) := by funext z; simp [profile,amplitude,neg_div]
  rw [eqp] at h₄
  rw [eqm] at h₅
  exact short_gap h₄ h₅ (ho N h₂ 1) hu

#print axioms chordSize_continuous
#print axioms short_gap
#print axioms cap_threshold
#print axioms short_profile_threshold
end Helmholtz.Concentration.Lines.Endpoint
end

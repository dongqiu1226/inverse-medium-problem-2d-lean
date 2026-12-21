import NextA2Range

/-! Apply the finite-dimensional estimates directly to the Hausdorff
principal integral, using its joint parameter regularity. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter Metric Helmholtz.P1S4Joint Helmholtz.P1S4Regular Helmholtz.ShortSymbol
open scoped Topology ContDiff

variable {ρ : ℝ → ℝ} {l u L r R c : ℝ} {m n : Plane → ℝ}
  {b d : Symbol} {χ : ℝ → ℝ}

theorem LeftControl.kernel {a : Plane → Plane → ℂ} {h B : ℝ} (ha : LeftControl a h B) :
    Continuous (Function.uncurry (fun x y => a x (x-y))) :=
  ha.1.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd))

def amp (ρ : ℝ → ℝ) (b d : Symbol) (χ : ℝ → ℝ) (p : Space) :=
  pairCut ρ p.1.1 * atValues b d χ p

def regroup (q : (ℝ × ℝ) × (Plane × Plane)) : Space := ((q.1,q.2.1),q.2.2)
theorem regroup_cont : Continuous regroup := by unfold regroup; fun_prop

theorem compact_split {Y : Type*} [Zero Y] {f : Space → Y}
    {K : Set (ℝ × ℝ)} {T : Set (Plane × Plane)} (hk : IsCompact K) (ht : IsCompact T)
    (hf : ∀ p, f p ≠ 0 → p.1.1 ∈ K ∧ (p.1.2,p.2) ∈ T) : HasCompactSupport f := by
  apply HasCompactSupport.intro ((hk.prod ht).image regroup_cont)
  intro p hp
  by_contra hn
  exact hp ⟨(p.1.1,p.1.2,p.2),hf p hn,rfl⟩

theorem amp_smooth (hr : RangeCut ρ l u) (hw : Cutoffs b d χ r R c) :
    ContDiff ℝ ∞ (amp ρ b d χ) := by
  obtain ⟨A,ha⟩ := hw.window
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1.1 ∈ tsupport (pairCut ρ)
  · have he : p ∈ positive := hr.pair_pos hp
    exact (hr.pair_smooth.comp (contDiff_fst.comp contDiff_fst)).contDiffAt.mul
      (smooth_values ha hw.radius hw.bSmooth hw.dSmooth hw.χSmooth he)
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  have hq : ∀ᶠ q : Space in 𝓝 p, pairCut ρ q.1.1 = 0 :=
    (continuous_fst.fst.continuousAt : ContinuousAt (fun q : Space => q.1.1) p)
      (notMem_tsupport_iff_eventuallyEq.mp hp)
  filter_upwards [hq] with q h
  simp [amp,h]

theorem amp_compact (hr : RangeCut ρ l u) (hw : Cutoffs b d χ r R c) :
    HasCompactSupport (amp ρ b d χ) := by
  obtain ⟨T,ht,hk⟩ := hw.compact
  apply compact_split hr.pair_compact.isCompact ht
  intro p hp
  unfold amp at hp
  refine ⟨subset_tsupport _ (left_ne_zero_of_mul hp),?_⟩
  by_contra hn
  exact right_ne_zero_of_mul hp
    (hk (fun _ => p.1.1.1) (fun _ => p.1.1.2) p.1.2 p.2 hn)

theorem amp_template (hr : RangeCut ρ l u) (hw : Cutoffs b d χ r R c) :
    Template (fun p => (amp ρ b d χ p : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp (amp_smooth hr hw),
    (amp_compact hr hw).comp_left Complex.ofReal_zero⟩

theorem amp_at (hr : RangeCut ρ l u) (hv : Values m n l u) (b d : Symbol) (χ : ℝ → ℝ)
    (x z : Plane) : amp ρ b d χ (sampleAt m n x,z) = principal m n b d χ x z := by
  change pairCut ρ (samplePair m n x) * principal m n b d χ x z = _
  rw [hr.pair_one hv,one_mul]

theorem principal_control (hl : 0 < l) (hu : l ≤ u) (hL : 1 ≤ L)
    (hw : Cutoffs b d χ r R c) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m n : Plane → ℝ}, Media m n l u L → ∀ {h : ℝ}, 0 < h →
      LeftControl (quantize (fun x z => (principal m n b d χ x z : ℂ)) h) h B := by
  obtain ⟨ρ,hr⟩ := range_cut hl hu
  obtain ⟨B,hb,h⟩ := (amp_template hr hw).sampled (zero_le_one.trans hL)
  refine ⟨B,hb,?_⟩
  intro m n hm h₀ hh
  have he : Template.fiber (fun p => (amp ρ b d χ p : ℂ)) ∘ sampleAt m n =
      fun x z => (principal m n b d χ x z : ℂ) := by
    funext x z
    exact congrArg Complex.ofReal (amp_at hr hm.toValues b d χ x z)
  rw [← he]
  exact h (hm.sample hL) hh

theorem principal_slice (hl : 0 < l) (hu : l ≤ u) (hw : Cutoffs b d χ r R c)
    (hv : Values m n l u) (x : Plane) :
    ContDiff ℝ ∞ (principal m n b d χ x) ∧ HasCompactSupport (principal m n b d χ x) := by
  obtain ⟨ρ,hr⟩ := range_cut hl hu
  rw [show principal m n b d χ x = fun z => amp ρ b d χ (sampleAt m n x,z) from
    funext fun z => (amp_at hr hv b d χ x z).symm]
  refine ⟨(amp_smooth hr hw).comp (contDiff_const.prodMk contDiff_id),?_⟩
  apply HasCompactSupport.intro ((amp_compact hr hw).isCompact.image continuous_snd)
  intro z hz
  by_contra hn
  exact hz ⟨(sampleAt m n x,z),subset_tsupport _ hn,rfl⟩

theorem principal_regular (hl : 0 < l) (hw : Cutoffs b d χ r R c)
    (hv : Values m n l u) : RegularLevel m n b d χ := by
  obtain ⟨A,ha⟩ := hw.window
  exact ha.regular (D:=u) (fun x => ⟨hl.trans_le (hv.left x).1,(hv.left x).2⟩)
    (fun x => ⟨hl.trans_le (hv.right x).1,(hv.right x).2⟩)

end Helmholtz.Nontrapping.ShellGain.Arc
end

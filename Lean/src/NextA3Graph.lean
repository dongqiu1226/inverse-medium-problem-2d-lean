import NextA3Diagonal

/-! Finite sets of gauges have a single compact graph. Divide by
the local gap before truncating, so a positive global jump does not
require all the individual radii to coincide. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory
open scoped Topology
open LongChain (Op)
open EscapeGraph (Triple gain integralRep)

variable {I κ : Type*} [PseudoMetricSpace κ] {N : ℕ} {ρ h₀ : ℝ}
    {F : κ → Plane → ℝ} {γ : κ → ℝ} {code : I → κ}

structure Graph (F : κ → Plane → ℝ) (γ : κ → ℝ) (ρ : ℝ) where
  space : Set (Triple κ)
  w : κ → Plane → ℝ
  bound : ℝ
  compact : IsCompact space
  continuous : Continuous (Function.uncurry w)
  bounds : ∀ i x, w i x ∈ Icc (-bound) bound
  rise : ∀ p ∈ space, 4*(1/2:ℝ) ≤ gain w p
  incl : ∀ i x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → F i x + 2*γ i ≤ F i y → (i,x,y) ∈ space

theorem finite_cont [DiscreteTopology κ] (hf : ∀ i, Continuous (F i)) :
    Continuous (Function.uncurry F) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ha : ContinuousAt (fun q : κ × Plane => F p.1 q.2) p :=
    ((hf p.1).comp continuous_snd).continuousAt
  have hmem : ∀ᶠ q : κ × Plane in 𝓝 p, q.1 ∈ ({p.1} : Set κ) :=
    (continuous_fst.tendsto p).eventually
      ((isOpen_discrete ({p.1} : Set κ)).mem_nhds (mem_singleton _))
  apply ha.congr_of_eventuallyEq
  filter_upwards [hmem] with q hq
  simp [Function.uncurry,show q.1 = p.1 from hq]

theorem make_graph [CompactSpace κ] [DiscreteTopology κ]
    (hf : ∀ i, Continuous (F i)) (hg : ∀ i, 0 < γ i) (ρ : ℝ) :
    Nonempty (Graph F γ ρ) := by
  let v : κ → Plane → ℝ := fun i x => F i x / γ i
  have hv : Continuous (Function.uncurry v) :=
    finite_cont (fun i => (hf i).div_const _)
  let S := Metric.closedBall (0:Plane) ρ
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨A,hA⟩ := (isCompact_univ.prod hs).exists_bound_of_continuousOn hv.continuousOn
  let w : κ → Plane → ℝ := fun i x => max (-|A|) (min |A| (v i x))
  have hc : Continuous (Function.uncurry w) := continuous_const.max (continuous_const.min hv)
  have he (i x) (hx : ‖x‖ ≤ ρ) : w i x = v i x := by
    have hv' : |v i x| ≤ |A| := by
      rw [← Real.norm_eq_abs]
      exact (hA (i,x) ⟨mem_univ _,by simpa [S,Metric.mem_closedBall] using hx⟩).trans (le_abs_self A)
    obtain ⟨h1,h2⟩ := abs_le.mp hv'
    exact (congrArg (max (-|A|)) (min_eq_right h2)).trans (max_eq_right h1)
  have hgain : Continuous (gain w) := by
    have h1 : Continuous (fun p : Triple κ => (p.1,p.2.2)) := by fun_prop
    have h2 : Continuous (fun p : Triple κ => (p.1,p.2.1)) := by fun_prop
    exact (hc.comp h1).sub (hc.comp h2)
  let G : Set (Triple κ) := (univ ×ˢ S ×ˢ S) ∩ {p | 4*(1/2:ℝ) ≤ gain w p}
  have hk : IsCompact G :=
    (isCompact_univ.prod (hs.prod hs)).inter_right (isClosed_le continuous_const hgain)
  refine ⟨⟨G,w,|A|,hk,hc,?_,fun p hp => hp.2,?_⟩⟩
  · intro i x
    exact ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg A)) (min_le_left _ _)⟩
  intro i x y hx hy hxy
  refine ⟨⟨mem_univ _,by simpa [S,Metric.mem_closedBall] using hx,
    by simpa [S,Metric.mem_closedBall] using hy⟩,?_⟩
  change 4*(1/2:ℝ) ≤ w i y - w i x
  rw [he _ _ hy,he _ _ hx]
  unfold v
  rw [← sub_div,le_div_iff₀ (hg i)]
  linarith

theorem Graph.tail (G : Graph F γ ρ) {L : I → ℝ → Fin N → Op} {r : ℝ → ℕ}
    (hh₀ : 0 < h₀) (h₁ : h₀ ≤ 1) (hr : Tendsto r (𝓝[>] 0) atTop)
    (H : ∀ i h, 0 < h → h < h₀ → ∀ j,
      RapidAt (F (code i)) ρ (γ (code i)) (r h:ℝ) h (L i h j)) :
    LongTail code G.space L ρ := by
  intro δ hδ M _
  obtain ⟨n,hn⟩ := exists_nat_gt M
  obtain ⟨D,hD,hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hr.eventually (eventually_ge_atTop n))
  refine ⟨1,min h₀ D,zero_lt_one,lt_min hh₀ hD,?_⟩
  intro i h hh hs j
  have hh' := hs.trans_le (min_le_left _ _)
  have he : n ≤ r h := hR ⟨hh,hs.trans_le (min_le_right _ _)⟩
  obtain ⟨K,hK,hm,hz,ht⟩ := H i h hh hh' j
  refine ⟨K,hK,hm,hz,?_⟩
  intro x y hsep
  rw [one_mul]
  by_cases hb : ρ < ‖x‖ ∨ ρ < ‖y‖
  · rw [hz x y hb,norm_zero]
    exact Real.rpow_nonneg hh.le _
  push_neg at hb
  have hxy : F (code i) y < F (code i) x + 2*γ (code i) := by
    by_contra! hu
    have h0 := hsep _ (G.incl (code i) x y hb.1 hb.2 hu)
    rw [dist_self] at h0
    exact hδ.not_ge h0
  exact (ht x y hxy).trans (Real.rpow_le_rpow_of_exponent_ge hh (hh'.le.trans h₁)
    (hn.le.trans (by exact_mod_cast he)))

end Helmholtz.Nontrapping.ShellGain.Late
end

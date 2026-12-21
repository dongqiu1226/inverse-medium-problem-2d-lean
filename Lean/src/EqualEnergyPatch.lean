import EqualEnergyResidue

/-!
Lemma 4.4 and the local ellipticity step in Proposition 4.1. Class C.
Integrate the balanced chart, use the finite angular cover at the
midpoint and extract a uniform lower bound for nearby pairs of masses.
The chart is a part of the full symbol. No global symbol is postulated.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EqualEnergy

open Set MeasureTheory Filter WindowCommutators.Stone
open scoped Topology

def chartSymbol (A : Plane → Plane → ℝ) (a b : ℝ) (z : Plane) (d : ℝ) : ℝ :=
  ∫ t in Ioc (-d) d, residue A a b z t (balanceRoot a b t)

def regularizedSymbol (A : Plane → Plane → ℝ) (a b : ℝ) (z : Plane) (d ε : ℝ) : ℝ :=
  ∫ t in Ioc (-d) d, slice A a b z t ε

theorem branch_continuous {a b m d : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (hd₁ : d ≤ 1)
    {A : Plane → Plane → ℝ} (hA : Continuous (Function.uncurry A)) (z : Plane) :
    ContinuousOn (fun t => residue A a b z t (balanceRoot a b t)) (Icc (-d) d) := by
  have hs : Icc (-d) d ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (neg_le_neg hd₁) hd₁
  have hr := (root_continuous hm ha hb hd).mono hs
  have ht : ContinuousOn (fun t => tested A z t (balanceRoot a b t)) (Icc (-d) d) :=
    (test_continuous hA z).comp_continuousOn (continuousOn_id.prodMk hr)
  have hw : ContinuousOn (fun t => coareaWeight a b (balanceRoot a b t))
      (Icc (-d) d) := by
    unfold coareaWeight affine
    refine continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.sub hr)).add
        (continuousOn_const.mul hr))) ?_
    intro t hts
    have htr := root_spec hm ha hb hd (abs_le.mpr (hs hts))
    have hp := positive_affine (hm.trans_le ha) (hm.trans_le hb) htr.1
    exact (mul_pos (by norm_num : (0:ℝ) < 2) hp).ne'
  exact hw.mul ht

/-- The regularized density is measurable in the transverse variable.
The distinction between the inner and outer integrals matters here. -/
theorem slice_measurable {a b ε : ℝ} (he : 0 < ε)
    {A : Plane → Plane → ℝ} (hA : Continuous (Function.uncurry A)) (z : Plane) :
    StronglyMeasurable (fun t => slice A a b z t ε) := by
  have hp : Continuous (poisson ε) := by
    unfold poisson
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hg : Continuous (Function.uncurry (energyGap a b z)) := by
    unfold Function.uncurry energyGap p momentum
    fun_prop
  have hc := (hp.comp hg).mul (continuous_const.mul (test_continuous hA z) :
    Continuous (fun q : ℝ × ℝ => ‖z‖^2 * tested A z q.1 q.2))
  exact hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))

theorem slice_abs {a b m M t ε B : ℝ} (hm : 0 < m)
    (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) (he : 0 < ε)
    (hB : 0 ≤ B) {A : Plane → Plane → ℝ} (z : Plane)
    (hA : Continuous (Function.uncurry A))
    (bd : ∀ s ∈ Icc (0:ℝ) 1, |tested A z t s| ≤ B) :
    |slice A a b z t ε| ≤ (M/2)*B := by
  have ha' := hm.trans_le ha.1
  have hb' := hm.trans_le hb.1
  have hM := ha'.trans_le ha.2
  have hk := kernel_continuous ha' hb' he z t
  have hr := residue_continuous ha' hb' hA z t
  have hi := unit_integrable (hk.continuousOn.mul hr)
  have hki := (hk.intervalIntegrable (μ := volume) 0 1).1
  have heq : slice A a b z t ε =
      ∫ s in Ioc (0:ℝ) 1, bandKernel a b z t ε s * residue A a b z t s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold bandKernel residue
    rw [← jacobian_cancel ha' hb' (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le, hs.2⟩) z]
    ring
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hi.norm (hki.mul_const (M/2*B)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have hw := weight_bounds hm ha hb hs'
    have hk₀ : 0 ≤ bandKernel a b z t ε s :=
      mul_nonneg (poisson_nonneg he _) (slope_nonneg ha' hb' hs' z)
    have hw₀ := (by positivity : 0 ≤ m/2).trans hw.1
    change ‖bandKernel a b z t ε s * residue A a b z t s‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hk₀, residue, norm_mul, Real.norm_of_nonneg hw₀,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hw.2 (bd s hs') (abs_nonneg _) (by positivity)) hk₀
  · rw [integral_mul_const, kernel_integral ha' hb' he]
    exact mul_le_of_le_one_left (by positivity) ((le_abs_self _).trans (mass_abs _ _ _ _))

/-- Passage to the limit for the two-dimensional chart. The majorant
is the maximum of the actual amplitude on a compact square times M/2. -/
theorem chart_limit {a b m M d : ℝ} (hm : 0 < m)
    (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) (hd : |a-b| ≤ m/2) (hd₁ : d ≤ 1)
    {A : Plane → Plane → ℝ} (hA : Continuous (Function.uncurry A))
    {z : Plane} (hz : z ≠ 0) :
    Tendsto (regularizedSymbol A a b z d) (𝓝[>] 0) (𝓝 (chartSymbol A a b z d)) := by
  let S := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hn : S.Nonempty := ⟨(0,0), ⟨by norm_num,by norm_num⟩, ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨p,_,hmax⟩ := hs.exists_isMaxOn hn (test_continuous hA z).abs.continuousOn
  let B := |tested A z p.1 p.2|
  have hB : 0 ≤ B := abs_nonneg _
  have hsub {t : ℝ} (ht : t ∈ Ioc (-d) d) : t ∈ Icc (-1 : ℝ) 1 :=
    ⟨(neg_le_neg hd₁).trans ht.1.le, ht.2.trans hd₁⟩
  unfold regularizedSymbol chartSymbol
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => M/2*B) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (slice_measurable (a := a) (b := b) he hA z).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε he
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    refine slice_abs hm ha hb he hB z hA ?_
    intro s hs
    exact hmax (show (t,s) ∈ S from ⟨hsub ht,hs⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact slice_limit hm ha.1 hb.1 hd (abs_le.mpr (hsub ht)) hz hA


theorem chart_lower {a b m M d R c : ℝ}
    (hm : 0 < m) (ha : a ∈ Icc m M) (hb : b ∈ Icc m M)
    (hd : |a-b| ≤ m/2) (hd' : |a-b| ≤ m*d)
    (hd₀ : 0 < d) (hd₁ : d ≤ 1) (hc : 0 ≤ c)
    {z : Plane} (hz : ‖z‖ ≤ R)
    {A : Plane → Plane → ℝ} (hA : Continuous (Function.uncurry A))
    (pos : ∀ x y : Plane, ‖x-midpoint z‖ ≤ 2*d*R → ‖y-midpoint z‖ ≤ 2*d*R → c ≤ A x y) :
    d*m*c ≤ chartSymbol A a b z d := by
  have hle : -d ≤ d := by linarith
  have hcont := branch_continuous hm ha.1 hb.1 hd hd₁ hA z
  rw [← uIcc_of_le hle] at hcont
  have hi : IntervalIntegrable (fun t => residue A a b z t (balanceRoot a b t))
      volume (-d) d := hcont.intervalIntegrable
  have hconst : (∫ _ : ℝ in Ioc (-d) d, m/2*c) = d*m*c := by
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hconst]
  unfold chartSymbol
  refine integral_mono_ae (integrable_const _) hi.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : |t| ≤ d := abs_le.mpr ⟨ht.1.le, ht.2⟩
  have hs := (root_spec hm ha.1 hb.1 hd (ht'.trans hd₁)).1
  have hw := (weight_bounds hm ha hb hs).1
  obtain ⟨hx,hy⟩ := near_mid hm ha.1 hb.1 hd hd' hd₀.le hd₁ ht' hz
  exact mul_le_mul hw (pos _ _ hx hy) hc ((by positivity : 0 ≤ m/2).trans hw)

section Uniform

variable {X : Type*} [PseudoMetricSpace X]

/-- Turn strict positivity on a compact set of midpoints into a
uniform tube, simultaneously in both angular arguments. -/
theorem midpoint_tube {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    (z : X → Plane) (hz : Continuous z) (A : X → Plane → Plane → ℝ)
    (hA : Continuous (fun u : X × (Plane × Plane) => A u.1 u.2.1 u.2.2))
    (hpos : ∀ x ∈ K, 0 < A x (midpoint (z x)) (midpoint (z x))) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧
      ∀ x ∈ K, ∀ y v : Plane, ‖y-midpoint (z x)‖ ≤ ρ →
        ‖v-midpoint (z x)‖ ≤ ρ → c ≤ A x y v := by
  let G := fun p : X × (Plane × Plane) =>
    A p.1 (midpoint (z p.1) + p.2.1) (midpoint (z p.1) + p.2.2)
  have hc : Continuous G := by
    let H := fun p : X × (Plane × Plane) =>
      (p.1, midpoint (z p.1) + p.2.1, midpoint (z p.1) + p.2.2)
    have hh : Continuous H := by unfold H midpoint; fun_prop
    exact hA.comp hh
  have hd : Continuous (fun x => G (x,0)) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hne hd.continuousOn
  let c := G (p,0)/2
  have hc₀ : 0 < c := by
    have : 0 < G (p,0) := by simpa [G] using hpos p hp
    unfold c
    positivity
  let S := K ×ˢ Metric.closedBall (0 : Plane × Plane) 1
  have hs : IsCompact S := hk.prod (isCompact_closedBall _ _)
  have hu := hs.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu c hc₀
  let ρ := min 1 (δ/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨c,ρ,hc₀,hρ,?_⟩
  intro x hx y v hy hv
  let u : Plane × Plane := (y-midpoint (z x), v-midpoint (z x))
  have hn : ‖u‖ ≤ ρ := by
    rw [Prod.norm_def]
    exact max_le hy hv
  have hu₁ : (x,u) ∈ S :=
    ⟨hx, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hn.trans (min_le_left _ _))⟩
  have hu₀ : (x,(0:Plane × Plane)) ∈ S := ⟨hx,Metric.mem_closedBall_self zero_le_one⟩
  have hdist : dist (x,u) (x,(0:Plane × Plane)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hδ ((hn.trans (min_le_right _ _)).trans_lt (by linarith))
  have hcl := hclose (x,u) hu₁ (x,0) hu₀ hdist
  rw [Real.dist_eq] at hcl
  have hm : 2*c ≤ G (x,0) := by
    have hpx : G (p,0) ≤ G (x,0) := hmin hx
    unfold c
    linarith only [hpx]
  have hh : G (x,u) = A x y v := by simp [G,u,add_comm]
  rw [← hh]
  linarith only [(abs_lt.mp hcl).1, hm]

/-- Uniform local ellipticity on a nonempty compact phase set. The
positive chart width, mass tolerance and lower bound are all chosen
before the phase point and the two media. -/
theorem uniform_patch {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    {m M R : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hR : 0 < R)
    (z : X → Plane) (hz : Continuous z) (hzR : ∀ x ∈ K, 0 < ‖z x‖ ∧ ‖z x‖ ≤ R)
    (A : X → Plane → Plane → ℝ)
    (hA : Continuous (fun u : X × (Plane × Plane) => A u.1 u.2.1 u.2.2))
    (hpos : ∀ x ∈ K, 0 < A x (midpoint (z x)) (midpoint (z x))) :
    ∃ d η c : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < η ∧ 0 < c ∧
      ∀ x ∈ K, ∀ a ∈ Icc m M, ∀ b ∈ Icc m M, |a-b| ≤ η →
        c ≤ chartSymbol (A x) a b (z x) d ∧
        Tendsto (regularizedSymbol (A x) a b (z x) d) (𝓝[>] 0)
          (𝓝 (chartSymbol (A x) a b (z x) d)) := by
  obtain ⟨w,ρ,hw,hρ,tube⟩ := midpoint_tube hk hne z hz A hA hpos
  let d := min 1 (ρ/(2*R))
  have hd₀ : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hs : 2*d*R ≤ ρ := by
    rw [show 2*d*R = d*(2*R) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*R)).mp (min_le_right _ _)
  refine ⟨d,min (m/2) (m*d),d*m*w,hd₀,hd₁,by positivity,by positivity,?_⟩
  intro x hx a ha b hb hdiff
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hdiff
  have hc : Continuous (Function.uncurry (A x)) :=
    hA.comp (continuous_const.prodMk continuous_id)
  refine ⟨chart_lower hm ha hb h₁ h₂ hd₀ hd₁ hw.le (hzR x hx).2 hc ?_,
    chart_limit hm ha hb h₁ hd₁ hc (norm_pos_iff.mp (hzR x hx).1)⟩
  intro y v hy hv
  exact tube x hx y v (hy.trans hs) (hv.trans hs)

end Uniform


def pairedAmplitude {q : ℕ} (B D : Fin q → Plane → Plane → ℝ)
    (x : Plane × Plane) (ξ η : Plane) : ℝ :=
  ∑ j, B j x.1 ξ * D j x.1 η

/-- Paper, Proposition 4.1, finite angular cover at lines 1207–1212
and the local ellipticity comparison around line 1277. This version
starts with the two families of nonnegative angular cutoffs. -/
theorem finite_angular_cover {q : ℕ} {K : Set (Plane × Plane)}
    (hk : IsCompact K) (hne : K.Nonempty)
    {m M R : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hR : 0 < R)
    (hzR : ∀ x ∈ K, 0 < ‖x.2‖ ∧ ‖x.2‖ ≤ R)
    (B D : Fin q → Plane → Plane → ℝ)
    (hB : ∀ j, Continuous (Function.uncurry (B j)))
    (hD : ∀ j, Continuous (Function.uncurry (D j)))
    (nnB : ∀ j x ξ, 0 ≤ B j x ξ) (nnD : ∀ j x ξ, 0 ≤ D j x ξ)
    (cover : ∀ x ∈ K, ∃ j, 0 < B j x.1 (midpoint x.2) ∧
      0 < D j x.1 (midpoint x.2)) :
    ∃ d η c : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < η ∧ 0 < c ∧
      ∀ x ∈ K, ∀ a ∈ Icc m M, ∀ b ∈ Icc m M, |a-b| ≤ η →
        c ≤ chartSymbol (pairedAmplitude B D x) a b x.2 d ∧
        Tendsto (regularizedSymbol (pairedAmplitude B D x) a b x.2 d) (𝓝[>] 0)
          (𝓝 (chartSymbol (pairedAmplitude B D x) a b x.2 d)) := by
  refine uniform_patch hk hne hm hmM hR Prod.snd continuous_snd hzR
    (pairedAmplitude B D) ?_ ?_
  · have hc (s : Finset (Fin q)) :
        Continuous (fun u : (Plane × Plane) × (Plane × Plane) =>
          ∑ j ∈ s, B j u.1.1 u.2.1 * D j u.1.1 u.2.2) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (continuous_const : Continuous (fun _ : (Plane × Plane) × (Plane × Plane) => (0:ℝ)))
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (((hB j).comp (continuous_fst.fst.prodMk continuous_snd.fst)).mul
          ((hD j).comp (continuous_fst.fst.prodMk continuous_snd.snd))).add ih
    exact hc Finset.univ
  · intro x hx
    obtain ⟨j,hb,hd⟩ := cover x hx
    exact (mul_pos hb hd).trans_le (Finset.single_le_sum
      (f := fun i => B i x.1 (midpoint x.2) * D i x.1 (midpoint x.2))
      (fun i _ => mul_nonneg (nnB i _ _) (nnD i _ _)) (Finset.mem_univ j))

#print axioms branch_continuous
#print axioms slice_measurable
#print axioms slice_abs
#print axioms chart_limit
#print axioms chart_lower
#print axioms midpoint_tube
#print axioms uniform_patch
#print axioms finite_angular_cover

end Helmholtz.Nontrapping.EqualEnergy
end

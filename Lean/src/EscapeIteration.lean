import EscapeMasks

/-!
Section 4, off-graph kernels and ordered iteration. Class C.
The general theorem uses only testing on separated spatial rectangles.
The measurable kernel route proves the testing estimates from pointwise
tails, with no prescribed near-graph size.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory Helmholtz2D.FiniteIteration

abbrev L2Op := Signal →L[ℂ] Signal

def integralRep (A : L2Op) (K : Plane → Plane → ℂ) : Prop :=
  ∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane),
    Integrable (fun y => K x y * f y) ∧ A f x = ∫ y, K x y * f y

def restrictKernel (K : Plane → Plane → ℂ) (X Y : Set Plane) (x y : Plane) : ℂ := by
  classical
  exact if x ∈ X ∧ y ∈ Y then K x y else 0

theorem restrict_measurable {K : Plane → Plane → ℂ}
    (hk : Measurable (Function.uncurry K)) {X Y : Set Plane}
    (hx : MeasurableSet X) (hy : MeasurableSet Y) :
    Measurable (Function.uncurry (restrictKernel K X Y)) := by
  classical
  exact Measurable.ite (hx.prod hy) hk measurable_const

theorem restrict_formula {A : L2Op} {K : Plane → Plane → ℂ}
    (rep : integralRep A K) {X Y : Set Plane} (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (f : Signal) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y => restrictKernel K X Y x y * f y) ∧
      mask X hx (A (mask Y hy f)) x = ∫ y, restrictKernel K X Y x y * f y := by
  classical
  filter_upwards [rep (mask Y hy f), mask_ae X hx (A (mask Y hy f))]
    with x hr hmask
  by_cases h : x ∈ X
  · have heq : (fun y => K x y * mask Y hy f y) =ᵐ[volume]
        fun y => restrictKernel K X Y x y * f y := by
      filter_upwards [mask_ae Y hy f] with y he
      rw [he]
      by_cases hy' : y ∈ Y <;> simp [restrictKernel, Set.indicator, h, hy']
    rw [hmask, Set.indicator_of_mem h]
    exact ⟨hr.1.congr heq, hr.2.trans (integral_congr_ae heq)⟩
  · simp [hmask,Set.indicator,restrictKernel,h]

theorem rectangle_bound {A : L2Op} {K : Plane → Plane → ℂ}
    (rep : integralRep A K) (hk : Measurable (Function.uncurry K))
    {X Y : Set Plane} (hx : MeasurableSet X) (hy : MeasurableSet Y)
    {w : Plane → ℝ} (hw : Integrable w) (hn : ∀ x, 0 ≤ w x)
    {E : ℝ} (he : 0 < E)
    (decay : ∀ x ∈ X, ∀ y ∈ Y, ‖K x y‖ ≤ E*w x ∧ ‖K x y‖ ≤ E*w y)
    (f : Signal) :
    ‖mask X hx (A (mask Y hy f))‖ ≤ (E * ((∫ y, w y) + 1)) * ‖f‖ := by
  classical
  let H := restrictKernel K X Y
  let B := E*((∫ y, w y) + 1)
  have hi : 0 ≤ ∫ y, w y := integral_nonneg hn
  have hb : 0 < B := by unfold B; positivity
  have hm : Measurable (Function.uncurry H) := restrict_measurable hk hx hy
  have h (x y : Plane) : ‖H x y‖ ≤ E*w x ∧ ‖H x y‖ ≤ E*w y := by
    by_cases hs : x ∈ X ∧ y ∈ Y
    · simpa only [H, restrictKernel, if_pos hs] using decay x hs.1 y hs.2
    · simp only [H, restrictKernel, if_neg hs, norm_zero]
      exact ⟨mul_nonneg he.le (hn _), mul_nonneg he.le (hn _)⟩
  have mass (p : Plane → ℂ) (hp : Measurable p) (hbd : ∀ x, ‖p x‖ ≤ E*w x) :
      Integrable (fun x => ‖p x‖) ∧ (∫ x, ‖p x‖) ≤ B := by
    have hint := (hw.const_mul E).mono_nonneg hp.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hbd)
    refine ⟨hint, (integral_mono hint (hw.const_mul E) hbd).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le
  have hrow (x : Plane) := mass (H x)
    (hm.comp (measurable_const.prodMk measurable_id)) (fun y => (h x y).2)
  have hcol (y : Plane) := mass (fun x => H x y)
    (hm.comp (measurable_id.prodMk measurable_const)) (fun x => (h x y).1)
  have hs := schur H f (mask X hx (A (mask Y hy f))) hb hb.le hm
    (Filter.Eventually.of_forall hrow) (Filter.Eventually.of_forall hcol)
    (restrict_formula rep hx hy f)
  rw [← sq, Real.sqrt_sq hb.le] at hs
  exact hs

variable {ι : Type*} [PseudoMetricSpace ι] {q L : ℕ}

def Separated (G : Set (Triple ι)) (δ : ℝ) (i : ι) (X Y : Set Plane) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ p ∈ G, δ ≤ dist (i,x,y) p

/-- The testing statement refers only to pairs away from the geometric
relation. The escape weight and the iteration length are absent.
The parameter i labels the physical operator. Several parameters
can use the same escape function without identifying their operators. -/
def IndexedOffGraph {I : Type*} {κ : Type*} [PseudoMetricSpace κ]
    (code : I → κ) (G : Set (Triple κ)) (A : I → ℝ → Fin q → L2Op) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 0 < M → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ i, ∀ h : ℝ, 0 < h → h < d → ∀ j,
    ∀ X Y : Set Plane, ∀ hx : MeasurableSet X, ∀ hy : MeasurableSet Y,
      Separated G δ (code i) X Y → ∀ f : Signal,
      ‖mask X hx (A i h j (mask Y hy f))‖ ≤ c*h^M*‖f‖

abbrev OffGraph (G : Set (Triple ι)) (A : ι → ℝ → Fin q → L2Op) : Prop :=
  IndexedOffGraph id G A

/-- A uniform majorant for each variable suffices. A compact spatial
support is handled by taking w to be its indicator. -/
theorem off_graph_of_decay (G : Set (Triple ι)) (A : ι → ℝ → Fin q → L2Op)
    (K : ι → ℝ → Fin q → Plane → Plane → ℂ)
    {w : Plane → ℝ} (hw : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (decay : ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 0 < M → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < d → ∀ j,
        integralRep (A i h j) (K i h j) ∧ Measurable (Function.uncurry (K i h j)) ∧
        ∀ x y : Plane, (∀ p ∈ G, δ ≤ dist (i,x,y) p) →
          ‖K i h j x y‖ ≤ c*h^M*w x ∧ ‖K i h j x y‖ ≤ c*h^M*w y) :
    OffGraph G A := by
  intro δ hδ M hM
  obtain ⟨c,d,hc,hd,hk⟩ := decay δ hδ M hM
  have hi : 0 ≤ ∫ y, w y := integral_nonneg hn
  refine ⟨c*((∫ y, w y)+1), d, by positivity, hd, ?_⟩
  intro i h hh hs j X Y hx hy sep f
  obtain ⟨rep,hm,hdec⟩ := hk i h hh hs j
  refine (rectangle_bound rep hm hx hy hw hn (by positivity : 0 < c*h^M)
    (fun x hxx y hyy => hdec x y (sep x hxx y hyy)) f).trans_eq ?_
  ring


/-- Combination with Lemma 4.9. The leading constant is selected before
the real order M, the remainder constant before the parameter and scale.
Only the original signed recurrence is used. -/
theorem from_indexed_graph {I : Type*} {κ : Type*} [PseudoMetricSpace κ] (code : I → κ)
    (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A : I → ℝ → Fin q → L2Op) (u g : I → ℝ → Signal)
    (G : Set (Triple κ)) (hk : IsCompact G)
    (v : κ → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {a b γ B d : ℝ} (hγ : 0 < γ) (hb : 0 ≤ B) (hd : 0 < d)
    (bounds : ∀ i x, v i x ∈ Icc a b) (gap : b-a < (L:ℝ)*γ)
    (rise : ∀ p ∈ G, 4*γ ≤ gain v p)
    (eqn : ∀ i, ∀ k : ℝ, 0 < k → k < d →
      u i k = g i k - ∑ j : Fin q, A i k j (u i (σ j*k)))
    (bd : ∀ i, ∀ k : ℝ, 0 < k → k < d → ∀ j, ‖A i k j‖ ≤ B)
    (off : IndexedOffGraph code G A) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ∃ r ∈ scales σ L, (∀ t ∈ scales σ L, ‖u i (t*h)‖ ≤ ‖u i (r*h)‖) ∧
          ‖u i h‖ ≤ C * (∑ t ∈ scales σ L, ‖g i (t*h)‖) +
            C' * h^M * ‖u i (r*h)‖ := by
  obtain ⟨δ,hδ,hbuf⟩ := graph_buffer hk hv hγ rise
  obtain ⟨s,hs⟩ := bins a b hγ
  let F := factor ((q:ℝ)*(B+1)) L
  have hf : 0 ≤ F := factor_nonneg (by positivity) _
  refine ⟨F+1, by positivity, ?_⟩
  intro M hM
  let p := max M 1
  have hp : 0 < p := hM.trans_le (le_max_left _ _)
  obtain ⟨c,r,hc,hr,test⟩ := off δ hδ p hp
  let E := (s.card:ℝ)*c
  have he : 0 ≤ E := by unfold E; positivity
  let r₀ := min d (min r (min 1 (1/(E+1))))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  obtain ⟨D,hD,shrink⟩ := shrink_scales σ hσ L hr₀
  refine ⟨F*q*(E*D^M)+1,r₀/D,by positivity,by positivity,?_⟩
  intro i h hh hsmall
  have hD₀ : D*h < r₀ := by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hsmall
  obtain ⟨_,hrest⟩ := lt_min_iff.mp hD₀
  obtain ⟨_,hrest'⟩ := lt_min_iff.mp hrest
  obtain ⟨h₁,hcut⟩ := lt_min_iff.mp hrest'
  let ε := c*(D*h)^p
  have hε : 0 ≤ ε := by unfold ε; positivity
  have small : (s.card:ℝ)*ε ≤ 1 := by
    have hpow : (D*h)^p ≤ D*h := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (mul_pos hD hh) h₁.le (show 1 ≤ p from le_max_right _ _)
    unfold ε
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hpow he).trans ?_
    have ht := (lt_div_iff₀ (by positivity : 0 < E+1)).mp hcut
    change E * (D*h) ≤ 1
    nlinarith only [ht,mul_pos hD hh]
  have dom (t : ℝ) (ht : t ∈ scales σ L) :
      0 < t*h ∧ t*h < d ∧ t*h < r ∧ t ≤ D := by
    obtain ⟨hp',hu,hle⟩ := shrink h hh hsmall t ht
    obtain ⟨hd',hrest''⟩ := lt_min_iff.mp hu
    exact ⟨hp',hd',(lt_min_iff.mp hrest'').1,hle⟩
  let S : ℝ → Fin q → AddOp := fun t j => (-A i (t*h) j).toLinearMap.toAddMonoidHom
  have hm : Measurable (v (code i)) :=
    (hv.comp (continuous_const.prodMk continuous_id)).measurable
  have heq (t : ℝ) (ht : t ∈ scales σ L) :
      u i (t*h) = g i (t*h) + ∑ j : Fin q, S t j (u i ((σ j*t)*h)) := by
    obtain ⟨ht₀,htd,_⟩ := dom t ht
    rw [eqn i (t*h) ht₀ htd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (g i (t*h) + ·)
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_assoc] <;> rfl
  have hbd (t : ℝ) (ht : t ∈ scales σ L) (j : Fin q) (f : Signal) :
      ‖S t j f‖ ≤ B * ‖f‖ := by
    change ‖-(A i (t*h) j f)‖ ≤ _
    rw [norm_neg]
    exact ((A i (t*h) j).le_opNorm f).trans (mul_le_mul_of_nonneg_right
      (bd i _ (dom t ht).1 (dom t ht).2.1 j) (norm_nonneg _))
  have hsep (t : ℝ) (ht : t ∈ scales σ L) (j : Fin q) :
      SmallRectangles (v (code i)) γ (S t j) ε := by
    intro X Y hx hy hlo f
    obtain ⟨ht₀,_,htr,htD⟩ := dom t ht
    have hs' : Separated G δ (code i) X Y :=
      fun x hxx y hyy => hbuf (code i) x y (hlo x hxx y hyy)
    have hb' := test i (t*h) ht₀ htr j X Y hx hy hs' f
    change ‖project X hx (-(A i (t*h) j (mask Y hy f)))‖ ≤ _
    rw [map_neg, norm_neg]
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀.le
        (mul_le_mul_of_nonneg_right htD hh.le) hp.le) hc.le) (norm_nonneg _))
  obtain ⟨k,hk',hmax,hfinal⟩ := fixed_scale_masks σ S (fun t => u i (t*h))
    (fun t => g i (t*h)) hm (bounds (code i)) gap hb hε s hs small heq hbd hsep
  refine ⟨k,hk',hmax,?_⟩
  simp only [one_mul] at hfinal
  have hcost : (s.card:ℝ)*ε ≤ E*D^M*h^M := by
    unfold ε
    rw [← mul_assoc, mul_assoc E, ← Real.mul_rpow hD.le hh.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      (mul_pos hD hh) h₁.le (show M ≤ p from le_max_left _ _)) he
  refine hfinal.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) ?_)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    F*q*((s.card:ℝ)*ε) ≤ F*q*(E*D^M*h^M) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = F*q*(E*D^M)*h^M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)


theorem from_graph (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A : ι → ℝ → Fin q → L2Op) (u g : ι → ℝ → Signal)
    (G : Set (Triple ι)) (hk : IsCompact G)
    (v : ι → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {a b γ B d : ℝ} (hγ : 0 < γ) (hb : 0 ≤ B) (hd : 0 < d)
    (bounds : ∀ i x, v i x ∈ Icc a b) (gap : b-a < (L:ℝ)*γ)
    (rise : ∀ p ∈ G, 4*γ ≤ gain v p)
    (eqn : ∀ i, ∀ k : ℝ, 0 < k → k < d →
      u i k = g i k - ∑ j : Fin q, A i k j (u i (σ j*k)))
    (bd : ∀ i, ∀ k : ℝ, 0 < k → k < d → ∀ j, ‖A i k j‖ ≤ B)
    (off : OffGraph G A) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ∃ r ∈ scales σ L, (∀ t ∈ scales σ L, ‖u i (t*h)‖ ≤ ‖u i (r*h)‖) ∧
          ‖u i h‖ ≤ C * (∑ t ∈ scales σ L, ‖g i (t*h)‖) +
            C' * h^M * ‖u i (r*h)‖ := by
  exact from_indexed_graph id σ hσ A u g G hk v hv hγ hb hd bounds gap rise eqn bd off

/-- The trace data do not include an endpoint ordering or a finite
iteration hypothesis. The metric factor is the coefficient of dx². -/
def ConformalTrace (v : ι → Plane → ℝ) (τ c : ℝ) (p : Triple ι) : Prop :=
  ∃ (t D : ℝ) (r q : ℝ → Plane) (m : Plane → ℝ) (dm g : Plane → Plane)
      (H : Plane → Plane →L[ℝ] Plane) (u : Plane),
    τ ≤ t ∧ r 0 = p.2.1 ∧ r t = p.2.2 ∧
    (∀ s ∈ Icc 0 t, 0 < m (r s)) ∧
    (∀ s ∈ Icc 0 t, HasFDerivAt m (innerSL ℝ (dm (r s))) (r s)) ∧
    (∀ s ∈ Icc 0 t, HasDerivAt r (q s) s) ∧
    (∀ s ∈ Icc 0 t, HasDerivAt q
      (conformalAcceleration (m (r s)) (dm (r s)) (q s)) s) ∧
    (∀ s ∈ Icc 0 t, HasFDerivAt (v p.1) (innerSL ℝ (g (r s))) (r s)) ∧
    (∀ s ∈ Icc 0 t, HasFDerivAt g (H (r s)) (r s)) ∧
    (∀ s ∈ Icc 0 t, 0 < m (r s) →
      c ≤ inner ℝ (H (r s) (q s)) (q s) +
        inner ℝ (g (r s)) (conformalAcceleration (m (r s)) (dm (r s)) (q s))) ∧
    ‖g p.2.1‖ ≤ D ∧ 0 ≤ inner ℝ (g p.2.1) u ∧ D*‖u-q 0‖ ≤ c*τ/4

theorem order_from_traces (G : Set (Triple ι)) (v : ι → Plane → ℝ)
    {a b τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (traces : ∀ p ∈ G, ConformalTrace v τ c p) :
    ∃ (n : ℕ) (γ : ℝ), 0 < n ∧ 0 < γ ∧ b-a < (n:ℝ)*γ ∧
      ∀ p ∈ G, 4*γ ≤ gain v p := by
  let γ := c*τ^2/16
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((b-a)/γ))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have gap : b-a < (n : ℝ)*γ := (div_lt_iff₀ hγ).mp hn₂
  have rise : ∀ p ∈ G, 4*γ ≤ gain v p := by
    rintro ⟨i,x,y⟩ hp
    obtain ⟨t,D,r,q',m,dm,g',H,z,ht,hx,hy,hpos,_,hr,hq,hw,hh,hconv,hg,href,hdist⟩ :=
      traces (i,x,y) hp
    rw [show 4*γ = c*τ^2/4 by unfold γ; ring]
    exact conformal_trajectory (i := i) v hτ hc ht r q' m dm g' H z
      hx hy hpos hr hq hw hh hconv hg href hdist
  exact ⟨n,γ,by exact_mod_cast hn₁,hγ,gap,rise⟩

/-- The geometric and iteration constants are uniform in the triple.
The derivative estimates are needed only along the oriented curves.
The off-graph test can be supplied by off_graph_of_decay. -/
theorem from_trajectories (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (A : ι → ℝ → Fin q → L2Op) (u g : ι → ℝ → Signal)
    (G : Set (Triple ι)) (hk : IsCompact G)
    (v : ι → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {a b τ c B d : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 < d)
    (bounds : ∀ i x, v i x ∈ Icc a b)
    (traces : ∀ p ∈ G, ConformalTrace v τ c p)
    (eqn : ∀ i, ∀ k : ℝ, 0 < k → k < d →
      u i k = g i k - ∑ j : Fin q, A i k j (u i (σ j*k)))
    (bd : ∀ i, ∀ k : ℝ, 0 < k → k < d → ∀ j, ‖A i k j‖ ≤ B)
    (off : OffGraph G A) :
    ∃ L : ℕ, 0 < L ∧ ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ∃ r ∈ scales σ L, (∀ t ∈ scales σ L, ‖u i (t*h)‖ ≤ ‖u i (r*h)‖) ∧
          ‖u i h‖ ≤ C * (∑ t ∈ scales σ L, ‖g i (t*h)‖) +
            C' * h^M * ‖u i (r*h)‖ := by
  obtain ⟨n,γ,hn,hγ,gap,rise⟩ := order_from_traces (a := a) (b := b) G v hτ hc traces
  exact ⟨n,hn,from_graph σ hσ A u g G hk v hv hγ hb hd
    bounds gap rise eqn bd off⟩

#print axioms restrict_measurable
#print axioms restrict_formula
#print axioms rectangle_bound
#print axioms off_graph_of_decay
#print axioms from_indexed_graph
#print axioms from_graph
#print axioms order_from_traces
#print axioms from_trajectories

end Helmholtz.Nontrapping.EscapeGraph
end

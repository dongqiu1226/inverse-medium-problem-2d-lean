import HourAPatch

/-!
Section 4. Preservation of the escape relation on the left of a
long branch. The profile of the left inverse can change with x and
with the coefficients. No compactness in the space of operators enters.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Set Metric LongChain EscapeGraph
open scoped ContDiff

variable {I κ : Type*} [PseudoMetricSpace κ] {n : ℕ}
  {code : I → κ} {G : Set (Triple κ)} {D W : I → ℝ → Op} {L : I → ℝ → Fin n → Op}
  {a b C d : ℝ} {T P : ℝ → Op} {ev : I → Signal → ℝ → ℝ}

theorem split_output {i : κ} {δ : ℝ} {X Y : Set Plane} (hs : Separated G δ i X Y) :
    ∃ Z : Set Plane, MeasurableSet Z ∧ (∀ x ∈ X, ∀ z ∈ Z, δ/2 ≤ dist x z) ∧
      Separated G (δ/2) i Zᶜ Y := by
  let Z := ⋃ x ∈ X, ball x (δ/2)
  have ho : IsOpen Z := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  refine ⟨Zᶜ,ho.measurableSet.compl,?_,?_⟩
  · intro x hx z hz
    rw [dist_comm]
    exact le_of_not_gt fun h => hz (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,mem_ball.mpr h⟩⟩)
  · rw [compl_compl]
    intro z hz y hy p hp
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    obtain ⟨hx',hz'⟩ := mem_iUnion.mp hx
    have ht : dist (i,x,y) (i,z,y) < δ/2 := by
      rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,max_eq_left dist_nonneg,
        max_eq_right dist_nonneg,dist_comm x z]
      exact mem_ball.mp hz'
    linarith only [ht,hs x hx' y hy p hp,dist_triangle (i,x,y) (i,z,y) p]

theorem ActsBy.mask {V : Op} {w : Plane → ℂ} (h : ActsBy V w)
    (X : Set Plane) (hx : MeasurableSet X) (f : Signal) :
    V (EscapeGraph.mask X hx f) = EscapeGraph.mask X hx (V f) := by
  apply Lp.ext
  filter_upwards [h (EscapeGraph.mask X hx f),mask_ae X hx f,mask_ae X hx (V f),h f]
    with x he h₁ h₂ hf
  rw [he,h₁,h₂]
  by_cases hm : x ∈ X <;> simp [Set.indicator,hm,hf]

def LocalInverse (D : I → ℝ → Op) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 0 < M → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ i h, 0 < h → h < d → ∀ X Y : Set Plane, ∀ hx : MeasurableSet X, ∀ hy : MeasurableSet Y,
      (∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) → ∀ f : Signal,
      ‖mask X hx (D i h (mask Y hy f))‖ ≤ c*h^M*‖f‖

/-- An ordinary rescaled inverse Fourier profile. The exponent is
allowed to vary in ℝ to feed directly into the finite iteration. -/
def RapidInverse (D : I → ℝ → Op) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ i h, 0 < h → h < d → ∃ b : Plane → Plane → ℂ,
      Continuous (Function.uncurry b) ∧
      (∀ x z, ‖z‖^M * ‖b x z‖ ≤ c*radialTail ‖z‖) ∧
      integralRep (D i h) (fun x y => convolutionKernel (b x) h x y)

theorem RapidInverse.locality (r : RapidInverse D) : LocalInverse D := by
  obtain ⟨B,hB,hwt⟩ := plane_tail
  intro δ hδ M hM
  obtain ⟨c,d,hc,hd,decay⟩ := r (M+2) (by positivity)
  refine ⟨c/δ^(M+2)*B,min d 1,by positivity,by positivity,?_⟩
  intro i h hh hs X Y hx hy sep f
  obtain ⟨hd',hu⟩ := lt_min_iff.mp hs
  obtain ⟨b,hb,hdec,rep⟩ := decay i h hh hd'
  let K := fun x y => convolutionKernel (b x) h x y
  let H := restrictKernel K X Y
  let A := c/δ^(M+2)*h^M
  have ha : 0 < A := by unfold A; positivity
  have hp := mul_pos ha hB
  have hm : Measurable (Function.uncurry K) :=
    (continuous_const.mul (hb.comp (by fun_prop :
      Continuous (fun p : Plane × Plane => (p.1,h⁻¹ • (p.1-p.2)))))).measurable
  have hm' : Measurable (Function.uncurry H) := restrict_measurable hm hx hy
  have bound (x y : Plane) : ‖H x y‖ ≤ A*radialTail (dist x y) := by
    classical
    by_cases hxy : x ∈ X ∧ y ∈ Y
    · simp only [H,K,restrictKernel,if_pos hxy]
      exact kernel_tail hh hu.le hc hδ hM (hdec x) (sep x hxy.1 y hxy.2)
    · simp only [H,restrictKernel,if_neg hxy,norm_zero]
      unfold radialTail
      positivity
  have mass (x : Plane) (p : Plane → ℂ) (hpm : Measurable p)
      (hbd : ∀ y, ‖p y‖ ≤ A*radialTail (dist x y)) :
      Integrable (fun y => ‖p y‖) ∧ (∫ y, ‖p y‖) ≤ A*B := by
    have hi := (hwt x).1.const_mul A
    have hh' := hi.mono_nonneg hpm.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hbd)
    refine ⟨hh',(integral_mono hh' hi hbd).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hwt x).2 ha.le
  have hrow (x : Plane) := mass x (H x)
    (hm'.comp (measurable_const.prodMk measurable_id)) (bound x)
  have hcol (y : Plane) := mass y (fun x => H x y)
    (hm'.comp (measurable_id.prodMk measurable_const))
    (fun x => by rw [dist_comm y x]; exact bound x y)
  have he := schur H f (mask X hx (D i h (mask Y hy f))) hp hp.le hm'
    (Filter.Eventually.of_forall hrow) (Filter.Eventually.of_forall hcol)
    (restrict_formula rep hx hy f)
  rw [← sq,Real.sqrt_sq hp.le] at he
  refine he.trans_eq ?_
  unfold A
  ring

theorem PatchFamily.graph (p : PatchFamily T P D W L ev a b C d) (hc : 0 < C)
    (hd : 0 < d) (hl : IndexedOffGraph code G L) (hr : LocalInverse D) :
    IndexedOffGraph (q := 1) code G (fun i h _ => returnOp (D i h) (W i h) (L i h)) := by
  intro δ hδ M hM
  obtain ⟨c,d₁,hc₁,hd₁,h1⟩ := hr (δ/2) (by positivity) M hM
  obtain ⟨b,d₂,hc₂,hd₂,h2⟩ := hl (δ/2) (by positivity) M hM
  let cost := (c*((n:ℝ)*C)+C*((n:ℝ)*b))*C
  have hcost : 0 ≤ cost := by unfold cost; positivity
  refine ⟨cost+1,min d (min d₁ d₂),by positivity,by positivity,?_⟩
  intro i h hh hs j X Y hx hy sep f
  obtain ⟨hd',hs'⟩ := lt_min_iff.mp hs
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp hs'
  obtain ⟨s,_⟩ := p i h hh hd'
  obtain ⟨Z,hz,sd,sg⟩ := split_output sep
  let U := ∑ j, L i h j
  have hU : ‖U‖ ≤ (n:ℝ)*C := uniform_sum _ s.bounded
  have hoff (u : Signal) : ‖mask Zᶜ hz.compl (U (mask Y hy u))‖ ≤
      (n:ℝ)*b*h^M*‖u‖ := by
    change ‖project Zᶜ hz.compl (U (mask Y hy u))‖ ≤ _
    unfold U
    rw [ContinuousLinearMap.sum_apply,map_sum]
    exact (uniform_sum _ (fun j => h2 i h hh ht' j Zᶜ Y hz.compl hy sg u)).trans_eq (by ring)
  have hb := masked_comp hx hy hz (D i h) U hc.le (by positivity : 0 ≤ c*h^M)
    (s.d_bound hc) hU (h1 i h hh ht X Z hx hz sd) hoff (W i h f)
  change ‖mask X hx (D i h (U (W i h (mask Y hy f))))‖ ≤ _
  rw [s.wrep.mask Y hy f]
  have hw := ((W i h).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (s.w_bound hc) (norm_nonneg _))
  refine hb.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
  calc
    _ = cost*h^M*‖f‖ := by unfold cost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (norm_nonneg _)

/-- The long branches in the paper are restricted to a fixed spatial
disk. A small pointwise bound on the complement of the canonical relation
therefore implies the required off-graph estimate on every rectangle. -/
def LongTail (code : I → κ) (G : Set (Triple κ)) (L : I → ℝ → Fin n → Op) (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, 0 < M → ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    ∀ i h, 0 < h → h < d → ∀ j, ∃ K : Plane → Plane → ℂ,
      integralRep (L i h j) K ∧ Measurable (Function.uncurry K) ∧
      (∀ x y, R < ‖x‖ ∨ R < ‖y‖ → K x y = 0) ∧
      ∀ x y, (∀ p ∈ G, δ ≤ dist (code i,x,y) p) → ‖K x y‖ ≤ c*h^M

theorem LongTail.graph {R : ℝ} (hL : LongTail code G L R) : IndexedOffGraph code G L := by
  let B := closedBall (0:Plane) R
  let w : Plane → ℝ := B.indicator (fun _ => 1)
  have hi : Integrable w :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) R)).integrable_indicator
      measurableSet_closedBall
  have hn (x : Plane) : 0 ≤ w x := by
    by_cases hx : x ∈ B <;> simp [w,Set.indicator,hx]
  have hmass : 0 ≤ ∫ x, w x := integral_nonneg hn
  intro δ hδ M hM
  obtain ⟨c,d,hc,hd,hk⟩ := hL δ hδ M hM
  refine ⟨c*((∫ x, w x)+1),d,by positivity,hd,?_⟩
  intro i h hh hs j X Y hx hy sep f
  obtain ⟨K,rep,hm,supp,dec⟩ := hk i h hh hs j
  have wt (x y : Plane) (hs' : ∀ p ∈ G, δ ≤ dist (code i,x,y) p) :
      ‖K x y‖ ≤ c*h^M*w x ∧ ‖K x y‖ ≤ c*h^M*w y := by
    by_cases hu : R < ‖x‖ ∨ R < ‖y‖
    · rw [supp x y hu,norm_zero]
      exact ⟨mul_nonneg (by positivity) (hn _),mul_nonneg (by positivity) (hn _)⟩
    push Not at hu
    have h₁ : x ∈ B := mem_closedBall.mpr (by simpa using hu.1)
    have h₂ : y ∈ B := mem_closedBall.mpr (by simpa using hu.2)
    simpa only [w,Set.indicator_of_mem h₁,Set.indicator_of_mem h₂,mul_one,and_self]
      using dec x y hs'
  exact (rectangle_bound rep hm hx hy hi hn (by positivity : 0 < c*h^M)
    (fun x hxx y hyy => wt x y (sep x hxx y hyy)) f).trans_eq (by ring)

end Helmholtz.Nontrapping.ShellGain
end

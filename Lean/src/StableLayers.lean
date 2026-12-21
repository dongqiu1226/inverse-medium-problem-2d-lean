import LayerTransport

/-!
Appendix A. Combine the escape-time comparison, dissipation, angle
equation, transverse inverse, and center construction in this order.
A perturbation is made before the exponential and the center patch.
Only the norm of the first derivative is shared by smooth approximants.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

/-- The smooth input consists of moving circles and their geometry.
B bounds the negative part of the ambient Gaussian curvature and c
is an initial signed-curvature margin. Neither is a bound on the
curvature of a later shrinking circle. -/
structure ControlledFlow (m : Fn) (D : Domains) (p : Plane) (R E : ℝ)
    (P : ℝ → ℝ) (X q : Family) (L B c : ℝ) : Prop where
  nested : Nested D p E
  trace : Swept D E X
  smooth : ∀ t ∈ Ioo 0 E, ∀ u, ContDiffAt ℝ 2 (material P X) (t,u)
  motion : ∀ t ∈ Ioo 0 E, ∃ F V W, Motion m R P X q t F V W
  length : ContinuousOn P (Ico 0 E)
  initial : 0 ≤ P 0 ∧ P 0 ≤ L
  slabs : ∀ t ∈ Ioo 0 E, ∃ a k K, Slab m P X t a k K ∧
    (∀ y ∈ Icc 0 1, c ≤ k 0 y) ∧ (∀ z ∈ cylinder t, -B ≤ K z.1 z.2)

variable {m n : Fn} {D : Domains} {p : Plane} {R E C L B c δ G : ℝ}
  {P : ℝ → ℝ} {X q : Family}

theorem ControlledFlow.smoothFlow (h : ControlledFlow m D p R E P X q L B c) :
    SmoothFlow m D p R E P X q := by
  refine ⟨h.nested,h.trace,h.smooth,h.motion,?_⟩
  intro t ht
  obtain ⟨a,k,K,hs,_⟩ := h.slabs t ht
  exact ⟨a,k,K,hs⟩

theorem ControlledFlow.interval (h : ControlledFlow m D p R E P X q L B c)
    {t : ℝ} (ht : t ∈ Ioo 0 E) : SmoothOn m R t P X q := by
  constructor
  · exact h.length.mono (fun s hs => ⟨hs.1,hs.2.trans_lt ht.2⟩)
  · exact fun s hs => h.motion s ⟨hs.1,hs.2.trans ht.2⟩

def ForceMargin (m : Fn) (R L B c δ : ℝ) : Prop :=
  ∀ (D : Domains) (p : Plane) (E : ℝ) (P : ℝ → ℝ) (X q : Family),
    ControlledFlow m D p R E P X q L B c →
    ∀ t ∈ Ioo 0 E, ∀ (F V W : ℝ → Plane), Motion m R P X q t F V W →
      ∀ s, δ^2 ≤ bend m (X t s) (F s)

/-- A single δ works on all regular leaves, however close to E, and
for all flows obeying only the indicated shared input bounds. -/
theorem common_margin {A : Set Fn} (ha : compactC1 A)
    (hm : ∀ m ∈ A, Coefficient m C) (hf : ∀ m ∈ A, flatOutside m R)
    (he : ∀ m ∈ A, leaves m R) (hC : 0 < C)
    (hL : 0 < L) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ A, ForceMargin m R L B c δ := by
  obtain ⟨δ,hd,hu⟩ := uniform_curvature ha hm hf he hC hL hB hc
  refine ⟨δ,hd,?_⟩
  intro m h D p E P X q g t ht F V W hw s
  obtain ⟨a,k,K,hg,hi,hk⟩ := g.slabs t ht
  have hl := hu m h t P X q ht.1.le g.initial.1 g.initial.2 (g.interval ht)
    _ _ _ _ _ _ _ hg.cylinder.heat hi hk
  have ht' : t ∈ Icc 0 t := ⟨ht.1.le,le_rfl⟩
  have h₀ (x) (hx : x ∈ Icc 0 1) : δ ≤ k t x := hl (t,x) ⟨ht',hx⟩
  let u := s/P t
  have hp := hw.loop.period
  have hs : P t*u = s := by unfold u; field_simp
  obtain ⟨θ,hθ,_⟩ := hg.charts t ⟨ht.1,le_rfl⟩ u
  have hv := curvature_force hw hθ.here (hm m h)
  rw [hs] at hv
  rw [hv]
  exact pow_le_pow_left₀ hd.le (periodic_lower (hg.periodic t ht') h₀ u) 2

theorem ControlledFlow.arrival_gradient (g : ControlledFlow n D p R E P X q L B c)
    (hi : LocalInverse) (hn : Coefficient n C) (hd : 0 < δ)
    (hg : ForceMargin n R L B c δ) (x : Plane) (hx : x ∈ interior (D 0))
    (hxp : x ≠ p) :
    ‖fderiv ℝ (arrival D E) x‖ ≤ Real.sqrt C/δ := by
  obtain ⟨ht,hb⟩ := g.nested.boundary hx hxp
  let t := last D E x
  obtain ⟨F,V,W,hw⟩ := g.motion t ht
  have hq := hg D p E P X q g t ht F V W hw
  have hd' (s : ℝ) := arrival_derivatives (swept_smooth hi hn g.nested g.trace ht hw
    (g.smooth t ht) (fun r => lt_of_lt_of_le (pow_pos hd 2) (hq r)) s)
  have ha : Arrival (arrival D E) P X t :=
    ⟨swept_value g.nested g.trace ht, swept_time g.nested g.trace ht P,
      fun s => (hd' s).1⟩
  rw [g.trace _ ht] at hb
  obtain ⟨s,hs⟩ := hb
  rw [← hs]
  exact ha.normal_control hw hn hd s (hq s)

/-- The same tolerance works for all approximating flows. The new
coefficient m need not have a smooth curve-shortening flow. -/
theorem nearby_potential (g : ControlledFlow n D p R E P X q L B c)
    (hi : LocalInverse) (hm : Coefficient m C) (hn : Coefficient n C)
    (hd : 0 < δ) (hg : ForceMargin n R L B c δ)
    (hclose : C1Close m n (tolerance C (Real.sqrt C/δ)))
    {S : Set Plane} (hs : IsCompact S) (ho : S ⊆ interior (D 0)) (hne : ∃ z ∈ S, z ≠ p) :
    ∃ (F : Fn) (d : ℝ), 0 < d ∧ ∀ x ∈ S, Positive m F d x := by
  have hC := hm.cp
  have hG : 0 < Real.sqrt C/δ := by positivity
  have hP := g.nested.lifetime
  have hp : p ∈ interior (D 0) :=
    g.nested.inclusion 0 ⟨le_rfl,hP.le⟩ E ⟨hP.le,le_rfl⟩ hP (by simp [g.nested.point])
  have ho' : insert p S ⊆ interior (D 0) := insert_subset hp ho
  have hh := g.smoothFlow.arrival_charts hi hn
  let f := scaleValue (2*C^2) (arrival D E)
  have h₀ : ContinuousAt f p := continuousAt_const.mul g.nested.final_continuity
  have h₁ (x) (hx : x ∈ insert p S) (hn' : x ≠ p) : f p < f x :=
    mul_lt_mul_of_pos_left (hh.strict x (ho' hx) hn') (by positivity)
  have h₂ (x) (hx : x ∈ insert p S) (hn' : x ≠ p) : Layer m f x := by
    have he := hh.regular hn isOpen_interior x (ho' hx) hn'
    have he' : x ∈ ({p} : Set Plane)ᶜ := hn'
    have ht : ∀ᶠ y in 𝓝 x, TwiceAt (arrival D E) y := by
      filter_upwards [isOpen_interior.mem_nhds (ho' hx),isOpen_compl_singleton.mem_nhds he']
        with y hy hy'
      exact (hh.regular hn isOpen_interior y hy hy').twice
    exact transport_layer hm hn hG hclose he ht
      (g.arrival_gradient hi hn hd hg x (ho' hx) hn')
  obtain ⟨z,hz,hz'⟩ := hne
  obtain ⟨F,d,A,r,b,hδ,_,_,hF,_⟩ := puncture_extension hm (hs.insert p)
    (mem_insert _ _) ⟨z,mem_insert_of_mem _ hz,hz'⟩ h₀ h₁ h₂
  exact ⟨F,d,hδ,fun x hx => hF x (mem_insert_of_mem _ hx)⟩

/-- The remaining input is approximation by *classical flows* with
controlled ambient geometry, not by potentials or Hessian inequalities. -/
def SmoothApproximation (m : Fn) (S : Set Plane) (A : Set Fn) (R L B c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n ∈ A, C1Close m n ε ∧
    ∃ (D : Domains) (p : Plane) (E : ℝ) (P : ℝ → ℝ) (X q : Family),
      S ⊆ interior (D 0) ∧ ControlledFlow n D p R E P X q L B c

theorem rough_potential {A : Set Fn} (ha : compactC1 A)
    (hn : ∀ n ∈ A, Coefficient n C) (hf : ∀ n ∈ A, flatOutside n R)
    (he : ∀ n ∈ A, leaves n R) (hL : 0 < L) (hB : 0 ≤ B) (hc : 0 < c)
    (hi : LocalInverse) (hm : Coefficient m C) {S : Set Plane} (hs : IsCompact S)
    (hs' : S.Nontrivial) (hap : SmoothApproximation m S A R L B c) :
    ∃ (F : Fn) (d : ℝ), 0 < d ∧ ∀ x ∈ S, Positive m F d x := by
  obtain ⟨δ,hd,hg⟩ := common_margin ha hn hf he hm.cp hL hB hc
  have hp := hm.cp
  have hG : 0 < Real.sqrt C/δ := by positivity
  obtain ⟨n,h₀,hcl,D,p,E,P,X,q,ho,hw⟩ := hap _ (tolerance_positive hp hG)
  have hne : ∃ z ∈ S, z ≠ p := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hs'
    by_cases h : x = p
    · exact ⟨y,hy,by rw [← h]; exact hxy.symm⟩
    · exact ⟨x,hx,h⟩
  exact nearby_potential hw hi hm (hn n h₀) hd (hg n h₀) hcl hs ho hne

#print axioms ControlledFlow.smoothFlow
#print axioms ControlledFlow.interval
#print axioms common_margin
#print axioms ControlledFlow.arrival_gradient
#print axioms nearby_potential
#print axioms rough_potential

end Helmholtz.Concentration.Shortening.Rounding
end

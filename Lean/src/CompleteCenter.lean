import RegularAnnulus

/-!
Appendix A. Remove the center of a negative-arrival function.
Only the value and continuity at the center are used. All derivative
bounds are extracted after choosing a strictly smaller regular annulus.
The resulting potential need not agree with the arrival time near the
center. It is a positive exponential of that time plus a constant outside.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

variable {m f : Fn} {S : Set Plane} {p : Plane} {C : ℝ}

theorem puncture_extension (hm : Coefficient m C) (hs : IsCompact S)
    (hp : p ∈ S) (hne : ∃ z ∈ S, z ≠ p)
    (hc : ContinuousAt f p) (hmin : ∀ x ∈ S, x ≠ p → f p < f x)
    (hreg : ∀ x ∈ S, x ≠ p → Layer m f x) :
    ∃ (F : Fn) (δ A R b : ℝ), 0 < δ ∧ 0 < A ∧ 0 < R ∧
      (∀ x ∈ S, Positive m F δ x) ∧
      ∀ x : Plane, R < ‖x-p‖ → F x = Real.exp (A*f x) + b := by
  obtain ⟨z,hz,hn⟩ := hne
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let R := min (centerRadius C) ‖z-p‖
  have hR : 0 < R := lt_min (centerRadius_pos hm.cp) h₁
  have hR' : R ≤ centerRadius C := min_le_left _ _
  have h₀ : (outer S p R).Nonempty := ⟨z,hz,min_le_right (centerRadius C) ‖z-p‖⟩
  have hf (x) (hx : x ∈ S) : ContinuousAt f x := by
    by_cases he : x = p
    · exact he.symm ▸ hc
    · exact (hreg x hx he).twice.first.continuousAt
  obtain ⟨l,H,r,hr,hrR,hl,hi,ho⟩ := separated_layers hs p hR h₀ hf hc hmin
  have hne' : (outer S p r).Nonempty := ⟨z,hz,hrR.le.trans (min_le_right (centerRadius C) ‖z-p‖)⟩
  have hex (x) (hx : x ∈ outer S p r) : x ≠ p :=
    sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hx.2))
  have hg (x) (hx : x ∈ outer S p r) := hreg x hx.1 (hex x hx)
  have hmi (x) (hx : x ∈ outer S p r) := (hmin x hx.1 (hex x hx)).le
  obtain ⟨A,δ,hA,hδ,hf'⟩ := convex_annulus (outer_compact hs p r) hne' hm hg hmi
  have hL := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hl hA)
  have hl' (x) (hx : x ∈ S) (h : ‖x-p‖ = r) :
      exponential A f x ≤ Real.exp (A*l) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi x hx h) hA.le)
  have hH' (x) (hx : x ∈ S) (h : ‖x-p‖ = R) :
      Real.exp (A*H) ≤ exponential A f x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ho x hx h) hA.le)
  obtain ⟨δ',hδ',hd,he⟩ := center_extension hm hr hrR hR' hδ hL S
    (fun x hx hrx => hf' x ⟨hx,hrx⟩) hl' hH'
  exact ⟨_,δ',A,R,margin (Real.exp (A*l)) (Real.exp (A*H))*shift,
    hδ',hA,hR,hd,he⟩

/-- Geometry still to construct. Different regular points may use
different normalized parameters and local time charts. They must agree
with one single arrival function, and the center must have the strictly
latest arrival time. No Hessian inequalities are listed here. -/
structure ShrinkingCharts (m f : Fn) (S : Set Plane) (p : Plane) (E : ℝ) : Prop where
  center : f p = -E
  endpoint : ContinuousAt f p
  layers : ∀ x ∈ S, x ≠ p →
    ∃ (R t s : ℝ) (P : ℝ → ℝ) (X q : Family) (F V U : ℝ → Plane),
      t < E ∧ X t s = x ∧ Motion m R P X q t F V U ∧ Arrival f P X t ∧
      ContinuousAt (fderiv ℝ (fderiv ℝ f)) x

theorem ShrinkingCharts.strict {E : ℝ} (h : ShrinkingCharts m f S p E)
    (x : Plane) (hx : x ∈ S) (he : x ≠ p) : f p < f x := by
  obtain ⟨R,t,s,P,X,q,F,V,U,ht,rfl,_,ha,_⟩ := h.layers x hx he
  rw [h.center,ha.1]
  exact neg_lt_neg ht

theorem ShrinkingCharts.regular {E : ℝ} (h : ShrinkingCharts m f S p E)
    (hm : Coefficient m C) (hs : IsOpen S) (x : Plane) (hx : x ∈ S) (he : x ≠ p) :
    Layer m f x := by
  have hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    have hm₀ : x ∈ ({p} : Set Plane)ᶜ := he
    filter_upwards [hs.mem_nhds hx, isOpen_compl_singleton.mem_nhds hm₀] with y hy hy'
    obtain ⟨R,t,s,P,X,q,F,V,U,_,rfl,_,ha,_⟩ := h.layers y hy hy'
    exact (ha.2.2 s).1
  obtain ⟨R,t,s,P,X,q,F,V,U,_,rfl,h₀,ha,hd⟩ := h.layers x hx he
  exact from_arrival hm ha h₀ s hn hd

/-- Existence of one globally defined function with uniformly positive
metric Hessian on a compact target inside the foliated neighborhood. -/
theorem centered_potential {O : Set Plane} {E : ℝ}
    (hm : Coefficient m C) (hs : IsCompact S) (hp : p ∈ S)
    (hne : ∃ z ∈ S, z ≠ p) (ho : IsOpen O) (hso : S ⊆ O)
    (h : ShrinkingCharts m f O p E) :
    ∃ (F : Fn) (δ : ℝ), 0 < δ ∧ ∀ x ∈ S, Positive m F δ x := by
  obtain ⟨F,δ,A,R,b,hδ,_,_,hF,_⟩ := puncture_extension hm hs hp hne h.endpoint
    (fun x hx => h.strict x (hso hx)) (fun x hx => h.regular hm ho x (hso hx))
  exact ⟨F,δ,hδ,hF⟩

#print axioms puncture_extension
#print axioms ShrinkingCharts.strict
#print axioms ShrinkingCharts.regular
#print axioms centered_potential

end Helmholtz.Concentration.Shortening.Rounding
end

import ArcCoordinates

/- Lemma 5.9. Class C. Use the derivative of the actual arc map and its
injectivity on the non-tangent lines. The volume formula for an
injective differentiable map is the sole area formula used here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart

def lifted (R : ℝ) (s : Plane) : Plane :=
  Moments.point (rightArc R s) (leftArc R s)

theorem lifted_coords (R : ℝ) (s : Plane) :
    lifted R s 0 = arcPlus R (s 0) (s 1) ∧ lifted R s 1 = arcMinus R (s 0) (s 1) := by
  simp [lifted,Moments.point_eq,rightArc,leftArc]

theorem lifted_diff {R : ℝ} (hR : 0 < R) {s : Plane} (hs : |lineDistance s| < R) :
    DifferentiableAt ℝ (lifted R) s := by
  have hc : DifferentiableAt ℝ (fun z : Plane => lineDistance z / R) s := by
    unfold lineDistance
    fun_prop (disch := positivity)
  have ht : DifferentiableAt ℝ (fun z : Plane => tilt R (z 0) (z 1)) s :=
    (arcsin_interior (normalized_lt hR hs)).differentiableAt.comp s hc
  have ha : DifferentiableAt ℝ (fun z : Plane => Real.arctan (z 0)) s := (Real.differentiableAt_arctan _).comp s (by fun_prop : DifferentiableAt ℝ (fun z : Plane => z 0) s)
  have hu : DifferentiableAt ℝ (rightArc R) s := (ha.add ht).const_mul R
  have hv : DifferentiableAt ℝ (leftArc R) s := ((ha.add_const Real.pi).sub ht).const_mul R
  unfold lifted Moments.point
  fun_prop

theorem lifted_on {R : ℝ} (hR : 0 < R) {S : Set Plane}
    (hs : ∀ s ∈ S, |lineDistance s| < R) : InjOn (lifted R) S := by
  intro s ht t hu he
  apply lifted_injective hR hs ht hu
  apply Prod.ext
  · exact (lifted_coords R s).1.symm.trans
      ((congrArg (fun z : Plane => z 0) he).trans (lifted_coords R t).1)
  · exact (lifted_coords R s).2.symm.trans
      ((congrArg (fun z : Plane => z 1) he).trans (lifted_coords R t).2)

/-- A matrix entry obtained by differentiating along a coordinate line. -/
theorem component_deriv {f : Plane → Plane} {g : ℝ → Plane} {t : ℝ} {v : Plane}
    (hg : HasDerivAt g v t) (hf : DifferentiableAt ℝ f (g t)) (i : Fin 2) :
    deriv (fun x => f (g x) i) t = fderiv ℝ f (g t) v i := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  exact (P.hasFDerivAt.comp_hasDerivAt t
    (hf.hasFDerivAt.comp_hasDerivAt t hg)).deriv

theorem column0 {f : Plane → Plane} {s : Plane} (hf : DifferentiableAt ℝ f s)
    (i : Fin 2) :
    deriv (fun x => f (Moments.point x (s 1)) i) (s 0) =
      fderiv ℝ f s (!₂[1,0] : Plane) i := by
  let g := fun x => Moments.point x (s 1)
  have he : g (s 0) = s := by
    ext j
    fin_cases j <;> simp [g,Moments.point_eq]
  have hg : HasDerivAt g (!₂[1,0] : Plane) (s 0) := by
    simpa only [one_smul, g, Moments.point] using
      (((hasDerivAt_id' (s 0)).smul_const (!₂[1,0] : Plane)).add_const
        (s 1 • (!₂[0,1] : Plane)))
  have h := component_deriv hg (show DifferentiableAt ℝ f (g (s 0)) by rw [he]; exact hf) i
  rw [he] at h
  exact h

theorem column1 {f : Plane → Plane} {s : Plane} (hf : DifferentiableAt ℝ f s)
    (i : Fin 2) :
    deriv (fun y => f (Moments.point (s 0) y) i) (s 1) =
      fderiv ℝ f s (!₂[0,1] : Plane) i := by
  let g := fun y => Moments.point (s 0) y
  have he : g (s 1) = s := by
    ext j
    fin_cases j <;> simp [g,Moments.point_eq]
  have hg : HasDerivAt g (!₂[0,1] : Plane) (s 1) := by
    simpa only [one_smul, g, Moments.point] using
      (((hasDerivAt_id' (s 1)).smul_const (!₂[0,1] : Plane)).const_add
        (s 0 • (!₂[1,0] : Plane)))
  have h := component_deriv hg (show DifferentiableAt ℝ f (g (s 1)) by rw [he]; exact hf) i
  rw [he] at h
  exact h

theorem plane_determinant (L : Plane →L[ℝ] Plane) :
    LinearMap.det L.toLinearMap =
      L !₂[1,0] 0 * L !₂[0,1] 1 - L !₂[0,1] 0 * L !₂[1,0] 1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hc (z : Plane) (i : Fin 2) : B.repr z i = z i := by simp [B]
  have h₀ : B 0 = (!₂[1,0] : Plane) := by
    ext i
    fin_cases i <;> simp [B,EuclideanSpace.single_apply]
  have h₁ : B 1 = (!₂[0,1] : Plane) := by
    ext i
    fin_cases i <;> simp [B,EuclideanSpace.single_apply]
  rw [← LinearMap.det_toMatrix B L.toLinearMap,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,hc,h₀,h₁]
  <;> rfl

theorem lifted_det {R : ℝ} (hR : 0 < R) {s : Plane} (hs : |lineDistance s| < R) :
    |LinearMap.det (fderiv ℝ (lifted R) s).toLinearMap| = arcJac R (s 0) (s 1) := by
  have hf := lifted_diff hR hs
  rw [plane_determinant,← column0 hf 0,← column1 hf 1,← column1 hf 0,← column0 hf 1]
  simp [lifted,Moments.point_eq,rightArc,leftArc,arcJac,partialDet]

/-- The Jacobian is taken on the same exceptional set as the injectivity
proof. This application of the Mathlib change-of-variables formula does
not require the exceptional set to be bounded. -/
theorem lifted_image {R : ℝ} (hR : 0 < R) {S : Set Plane}
    (hm : MeasurableSet S) (hs : ∀ s ∈ S, |lineDistance s| < R) :
    volume (lifted R '' S) = ∫⁻ s in S, ENNReal.ofReal (arcJac R (s 0) (s 1)) := by
  have hd : ∀ s ∈ S, HasFDerivWithinAt (lifted R) (fderiv ℝ (lifted R) s) S s :=
    fun s h => (lifted_diff hR (hs s h)).hasFDerivAt.hasFDerivWithinAt
  have ha := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hm hd (lifted_on hR hs) (fun _ : Plane => (1 : ℝ≥0∞))
  calc
    _ = ∫⁻ s in S, ENNReal.ofReal |LinearMap.det (fderiv ℝ (lifted R) s).toLinearMap| := by
      simpa only [setLIntegral_const,one_mul,mul_one] using ha
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with s ht
      rw [lifted_det hR (hs s ht)]

theorem preserving_preimage_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) (A : Set β) : μ (f ⁻¹' A) ≤ ν A := by
  apply (measure_mono (preimage_mono (subset_toMeasurable ν A) :
    f ⁻¹' A ⊆ f ⁻¹' toMeasurable ν A)).trans
  rw [hf.measure_preimage (measurableSet_toMeasurable ν A).nullMeasurableSet,measure_toMeasurable]

def arcSet (R : ℝ) (S : Set Plane) : Set (ℝ × ℝ) :=
  (fun s => (rightArc R s,leftArc R s)) '' S

theorem arcSet_bound {R : ℝ} (hR : 0 < R) {S : Set Plane}
    (hm : MeasurableSet S) (hs : ∀ s ∈ S, |lineDistance s| < R) :
    volume (arcSet R S) ≤ ∫⁻ s in S, ENNReal.ofReal (chartWeight R s) := by
  let f := fun uv : ℝ × ℝ => (!₂[uv.1,uv.2] : Plane)
  have hf : MeasurePreserving f volume volume := by
    have ha := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
    exact ha
  have hsub : arcSet R S ⊆ f ⁻¹' (lifted R '' S) := by
    rintro _ ⟨s,ht,rfl⟩
    exact ⟨s,ht,Moments.point_eq _ _⟩
  apply (measure_mono hsub).trans
  apply (preserving_preimage_bound hf _).trans
  rw [lifted_image hR hm hs]
  apply lintegral_mono
  intro s
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _))

def canonical (R : ℝ) (uv : ℝ × ℝ) : Prop :=
  uv.1/R ∈ Icc 0 (2*Real.pi) ∧ uv.2/R ∈ Icc 0 (2*Real.pi)

def boundaryException (R : ℝ) (S : Set Plane) : Set (ℝ × ℝ) :=
  {uv | canonical R uv ∧
    (xcoord R uv.1 = xcoord R uv.2 ∨ chordLine R uv ∈ S)}

theorem exception_measurable (R : ℝ) {S : Set Plane} (hm : MeasurableSet S) :
    MeasurableSet (boundaryException R S) := by
  have hc : MeasurableSet {uv : ℝ × ℝ | canonical R uv} := by
    exact (measurableSet_Icc.preimage (show Measurable (fun uv : ℝ × ℝ => uv.1/R)
      by fun_prop)).inter (measurableSet_Icc.preimage (show Measurable
        (fun uv : ℝ × ℝ => uv.2/R) by fun_prop))
  have he : MeasurableSet {uv : ℝ × ℝ | xcoord R uv.1 = xcoord R uv.2} :=
    (isClosed_eq (show Continuous (fun uv : ℝ × ℝ => xcoord R uv.1) by
        unfold xcoord; fun_prop)
      (show Continuous (fun uv : ℝ × ℝ => xcoord R uv.2) by unfold xcoord; fun_prop)).measurableSet
  have hf : Measurable (chordLine R) := by
    have e : chordLine R = fun uv : ℝ × ℝ => Moments.point (secant R uv.1 uv.2)
        (ycoord R uv.1 - secant R uv.1 uv.2 * xcoord R uv.1) := by
      funext uv
      exact (Moments.point_eq _ _).symm
    rw [e]
    unfold Moments.point secant xcoord ycoord
    fun_prop
  exact hc.inter (he.union (hm.preimage hf))

def wrapBack (R : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ := (uv.1 - 2*Real.pi*R,uv.2)

theorem wrap_preserves (R : ℝ) : MeasurePreserving (wrapBack R) volume volume := by
  let t : ℝ × ℝ := (-(2*Real.pi*R),0)
  have e : wrapBack R = fun z : ℝ × ℝ => t + z := by
    funext z
    ext <;> simp [wrapBack,t,sub_eq_add_neg,add_comm]
  rw [e]
  exact ⟨by fun_prop,map_add_left_eq_self volume t⟩

def orderedSet (R : ℝ) (S : Set Plane) :=
  arcSet R S ∪ wrapBack R ⁻¹' arcSet R S

theorem ordered_mem {R u v : ℝ} {s : Plane} {S : Set Plane} (hs : s ∈ S)
    (hu : u = rightArc R s ∨ u = rightArc R s + 2*Real.pi*R) (hv : v = leftArc R s) :
    (u,v) ∈ orderedSet R S := by
  rcases hu with h | h
  · exact Or.inl ⟨s,hs,Prod.ext h.symm hv.symm⟩
  · right
    exact ⟨s,hs,Prod.ext (by simp [wrapBack,h]) hv.symm⟩

theorem same_right_abscissa {R u v : ℝ} (hR : 0 < R) {s : Plane}
    (hu : u = rightArc R s ∨ u = rightArc R s + 2*Real.pi*R)
    (hv : v = rightArc R s ∨ v = rightArc R s + 2*Real.pi*R) :
    xcoord R u = xcoord R v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [lift_x R _ hR]

theorem exception_cover {R : ℝ} (hR : 0 < R) {S : Set Plane}
    (hs : ∀ s ∈ S, |lineDistance s| < R) :
    boundaryException R S ⊆ verticalPairs R ∪
      (orderedSet R S ∪ Prod.swap ⁻¹' orderedSet R S) := by
  rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,he⟩
  by_cases hx : xcoord R u = xcoord R v
  · exact Or.inl ⟨hu,hv,hx⟩
  right
  let s := chordLine R (u,v)
  have ht : s ∈ S := he.resolve_left hx
  obtain ⟨h₁,h₂⟩ := secant_meets R (u,v) hx
  rcases endpoint_choices hR (hs s ht) hu h₁ with hru | hlu <;>
    rcases endpoint_choices hR (hs s ht) hv h₂ with hrv | hlv
  · exact (hx (same_right_abscissa hR hru hrv)).elim
  · exact Or.inl (ordered_mem ht hru hlv)
  · exact Or.inr (ordered_mem ht hrv hlu)
  · exact (hx (congrArg (xcoord R) (hlu.trans hlv.symm))).elim

theorem boundary_area {R : ℝ} (hR : 0 < R) {S : Set Plane}
    (hm : MeasurableSet S) (hs : ∀ s ∈ S, |lineDistance s| < R) :
    volume (boundaryException R S) ≤
      4 * ∫⁻ s in S, ENNReal.ofReal (chartWeight R s) := by
  let W := ∫⁻ s in S, ENNReal.ofReal (chartWeight R s)
  have ha : volume (arcSet R S) ≤ W := arcSet_bound hR hm hs
  have ht : volume (orderedSet R S) ≤ W+W :=
    (measure_union_le _ _).trans (add_le_add ha
      ((preserving_preimage_bound (wrap_preserves R) _).trans ha))
  have hm' : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  apply (measure_mono (exception_cover hR hs)).trans
  apply (measure_union_le _ _).trans
  rw [vertical_null hR,zero_add]
  apply (measure_union_le _ _).trans
  apply (add_le_add ht ((preserving_preimage_bound hm' _).trans ht)).trans
  change W+W+(W+W) ≤ 4*W
  exact le_of_eq (by ring)

/-- The exceptional pairs are defined by the actual endpoints, including
the diagonal, both arc representatives and the omitted vertical chords.
No assumption about the size of their image measure is used. -/
theorem euclidean_boundary_pairs {c R : ℝ} {r D : ℕ}
    (hc : 0 < c) (hR : 4*c ≤ R) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (K N₀ : ℝ), AreaWitness c r D q G ∧
      0 < K ∧ 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        let A := boundaryException R (profileException q N)
        MeasurableSet A ∧ volume A ≤ ENNReal.ofReal (K/N^2) ∧
        ∀ uv : ℝ × ℝ, canonical R uv → uv ∉ A →
          xcoord R uv.1 ≠ xcoord R uv.2 ∧
          meets R (chordLine R uv) uv.1 ∧ meets R (chordLine R uv) uv.2 ∧
          ∀ a : ℝ, arcChord (profile q N a) R (chordLine R uv) = 0 := by
  obtain ⟨q,G,C,T,hw,hC,hT,h⟩ := weighted_profile_exception hc hR hr hD
  have hp : 0 < R := by linarith
  refine ⟨q,G,32*R*C,T,hw,by positivity,hT,?_⟩
  intro N hN
  obtain ⟨_,hd,hi,hz⟩ := h N hN
  have hm := (profileException_closed q N).measurableSet
  refine ⟨exception_measurable R hm,?_,?_⟩
  · apply (boundary_area hp hm (fun s hs => (hd s hs).trans_lt (by linarith))).trans
    apply (mul_le_mul_of_nonneg_left hi (bot_le)).trans
    have he : (4 : ENNReal) = ENNReal.ofReal (4:ℝ) := by norm_num
    rw [he,← ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · intro uv hu hv
    have hn : xcoord R uv.1 ≠ xcoord R uv.2 := fun he => hv ⟨hu,Or.inl he⟩
    have he : chordLine R uv ∉ profileException q N := fun he => hv ⟨hu,Or.inr he⟩
    exact ⟨hn,(secant_meets R uv hn).1,(secant_meets R uv hn).2,fun a => hz a _ he⟩

#print axioms lifted_coords
#print axioms lifted_diff
#print axioms lifted_on
#print axioms component_deriv
#print axioms column0
#print axioms column1
#print axioms plane_determinant
#print axioms lifted_det
#print axioms lifted_image
#print axioms preserving_preimage_bound
#print axioms arcSet_bound
#print axioms exception_measurable
#print axioms wrap_preserves
#print axioms ordered_mem
#print axioms same_right_abscissa
#print axioms exception_cover
#print axioms boundary_area
#print axioms euclidean_boundary_pairs
end Helmholtz.Concentration.Lines.Endpoint
end

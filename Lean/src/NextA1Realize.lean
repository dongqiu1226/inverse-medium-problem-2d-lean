import HourAClosure

/-!
Section 4.4. Realize the untruncated convolution before choosing
the spatial cutoff. A row is square integrable by its pointwise
ceiling and its L¹ majorant. The ceiling is not used in the operator
bound and may grow when the scale tends to zero.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open MeasureTheory Filter LongChain
open EscapeGraph (integralRep)
open scoped Real Topology

variable {h C : ℝ} {K : Plane → Plane → ℂ}

theorem every_row (E : Envelope h C) (hk : Continuous (Function.uncurry K))
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) (x : Plane) :
    MemLp (K x) 2 volume := by
  have hc : Continuous (K x) := hk.comp (continuous_const.prodMk continuous_id)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply ((E.finite.comp_sub_left x).const_mul E.J).mono_nonneg
    (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards with y
  rw [sq]
  exact mul_le_mul ((hp x y).trans (E.ceiling _)) (hp x y) (norm_nonneg _) E.jpos

theorem row_input (E : Envelope h C) (hk : Continuous (Function.uncurry K))
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) (v : Signal) (x : Plane) :
    Integrable (fun y => K x y * v y) :=
  (every_row E hk hp x).integrable_mul (Lp.memLp v)

theorem vector (E : Envelope h C) (hc : 0 < C) (hk : Continuous (Function.uncurry K))
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) (v : Signal) :
    ∃ z : Signal, (∀ᵐ x ∂(volume : Measure Plane), z x = ∫ y, K x y * v y) ∧
      ‖z‖ ≤ C*‖v‖ := by
  let g := fun x => ∫ y, K x y * v y
  have ht : StronglyMeasurable (fun p : Plane × Plane => K p.1 p.2 * v p.2) :=
    hk.stronglyMeasurable.mul ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  have hg : Measurable g := (ht.integral_prod_right' (ν:=volume)).measurable
  obtain ⟨hi,hu⟩ := schur_output K hk E.p E.finite hp hc E.mass v g hg
    (Eventually.of_forall fun _ => rfl)
  have hv := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr hi
  let z : Signal := hv.toLp g
  have hz : (z : Plane → ℂ) =ᵐ[volume] g := hv.coeFn_toLp
  refine ⟨z,hz,?_⟩
  have he : ‖z‖^2 = ∫ x, ‖g x‖^2 := by
    rw [signal_energy]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
  rwa [← he,Real.sqrt_sq (norm_nonneg _)] at hu

theorem realize (E : Envelope h C) (hc : 0 < C) (hk : Continuous (Function.uncurry K))
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) : ∃ A : Op, integralRep A K := by
  choose T ht hbound using vector E hc hk hp
  have hi := row_input E hk hp
  let L : Signal →ₗ[ℂ] Signal := {
    toFun := T
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [ht (f+g),ht f,ht g,Lp.coeFn_add (T f) (T g)] with x h₀ h₁ h₂ h₃
      rw [h₀,h₃,Pi.add_apply,h₁,h₂,← integral_add (hi f x) (hi g x)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with y hy
      rw [hy,Pi.add_apply,mul_add]
    map_smul' := by
      intro a f
      simp only [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [ht (a • f),ht f,Lp.coeFn_smul a (T f)] with x h₀ h₁ h₂
      rw [h₀,h₂,Pi.smul_apply,h₁,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a f] with y hy
      rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  refine ⟨L.mkContinuous C hbound,fun f => ?_⟩
  filter_upwards [ht f] with x hx
  exact ⟨hi f x,hx⟩

theorem rep_sum {ι : Type*} [Fintype ι] {T : ι → Op} {K : ι → Plane → Plane → ℂ}
    (ht : ∀ i, integralRep (T i) (K i)) :
    integralRep (∑ i, T i) (fun x y => ∑ i, K i x y) := by
  classical
  suffices h : ∀ s : Finset ι, integralRep (∑ i ∈ s, T i)
      (fun x y => ∑ i ∈ s, K i x y) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
    simp [hx]
  | @insert i s hnot ih =>
    intro f
    rw [Finset.sum_insert hnot]
    filter_upwards [ht i f,ih f,Lp.coeFn_add (T i f) ((∑ j ∈ s, T j) f)] with x hx hy hz
    simp only [Finset.sum_insert hnot,add_mul]
    refine ⟨hx.1.add hy.1,?_⟩
    rw [ContinuousLinearMap.add_apply,hz,Pi.add_apply,hx.2,hy.2,integral_add hx.1 hy.1]

theorem rep_right {A W : Op} {w : Plane → ℂ} (ha : integralRep A K) (hw : ActsBy W w) :
    integralRep (A.comp W) (fun x y => K x y * w y) := by
  intro f
  filter_upwards [ha (W f)] with x hx
  have he : (fun y => K x y * W f y) =ᵐ[volume] (fun y => K x y * w y * f y) := by
    filter_upwards [hw f] with y hy
    rw [hy,mul_assoc]
  exact ⟨hx.1.congr he,hx.2.trans (integral_congr_ae he)⟩

end Helmholtz.Nontrapping.ShellGain.Early
end

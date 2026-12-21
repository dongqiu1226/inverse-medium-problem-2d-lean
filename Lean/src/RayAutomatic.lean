import RayOrder

/-!
Lemma 5.5. A simultaneous L² envelope for any square-summable sequence.
The dominating field is the square root of the pointwise sum of energies.
Continuity is then forced by order comparison alone. No prior estimate
on the optical normal kernel or compactness of the medium class is used.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

theorem envelope (v : ℕ → Contrast) (hv : ∀ k, Supported (v k))
    (hs : Summable (fun k => ‖v k‖^2)) :
    ∃ w : Contrast, Supported w ∧ ∀ k, ∀ᵐ y ∂volume, |v k y| ≤ w y := by
  let f := fun (k : ℕ) (x : Plane) => ENNReal.ofReal ((v k x)^2)
  let Y := fun x : Plane => ∑' k, f k x
  have hf (k : ℕ) : Measurable (f k) :=
    ((Lp.stronglyMeasurable (v k)).measurable.pow_const 2).ennreal_ofReal
  have hm : Measurable Y := Measurable.tsum hf
  have hsq (k : ℕ) : (∫⁻ x, f k x) = ENNReal.ofReal (‖v k‖^2) := by
    have he : ‖v k‖^2 = ∫ x, (v k x)^2 := by
      simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
        L2.inner_def (𝕜 := ℝ) (v k) (v k)
    rw [he]
    exact (ofReal_integral_eq_lintegral_ofReal (square_int _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hfin : (∫⁻ x, Y x) ≠ ⊤ := by
    unfold Y
    rw [lintegral_tsum (fun k => (hf k).aemeasurable)]
    simp_rw [hsq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  let g := fun x => Real.sqrt (Y x).toReal
  have hgm : Measurable g := hm.ennreal_toReal.sqrt
  have hmem : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr
    refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).congr ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs,sq_abs,g,Real.sq_sqrt ENNReal.toReal_nonneg]
  refine ⟨hmem.toLp g,?_,?_⟩
  · have hall : ∀ᵐ x ∂volume, ∀ k, 1 ≤ ‖x‖ → v k x = 0 :=
      ae_all_iff.mpr hv
    filter_upwards [hall,hmem.coeFn_toLp] with x hx he
    intro ho
    have hz (k : ℕ) : f k x = 0 := by simp [f,hx k ho]
    simp [he,g,Y,hz]
  · intro k
    filter_upwards [ae_lt_top hm hfin,hmem.coeFn_toLp] with x hx he
    have ht : f k x ≤ Y x := ENNReal.le_tsum (f := fun j => f j x) k
    have ht' := ENNReal.toReal_mono hx.ne ht
    unfold f at ht'
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at ht'
    rw [he]
    exact Real.le_sqrt_of_sq_le ((sq_abs _).le.trans ht')

theorem ray_bounded {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Contrast, Supported v → ‖J n v‖ ≤ C * ‖v‖ := by
  by_contra h
  push Not at h
  have bad (k : ℕ) : ∃ w : Contrast, Supported w ∧
      ‖w‖ ≤ (1/2:ℝ)^k ∧ (k:ℝ) < ‖J n w‖ := by
    let t := (1/2:ℝ)^k
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨v,hv,hv'⟩ := h (((k:ℝ)+1) / t) (by positivity)
    have hv₀ : 0 < ‖v‖ := by
      by_contra! hv₁
      have hz := norm_eq_zero.mp (le_antisymm hv₁ (norm_nonneg _))
      have h0 := ray_smul hn hrep hv 0
      rw [zero_smul,zero_smul] at h0
      simp [hz,h0] at hv'
    let c := t / ‖v‖
    have hc : 0 < c := div_pos ht hv₀
    refine ⟨c • v,supported_smul hv c,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact (div_mul_cancel₀ t hv₀.ne').le
    · rw [ray_smul hn hrep hv,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      refine (show (k:ℝ) < k+1 by linarith).trans_le ?_
      calc
        (k:ℝ)+1 = c * ((((k:ℝ)+1)/t) * ‖v‖) := by
          unfold c
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hv'.le hc.le
  choose v hv hvnorm hvbad using bad
  have hs : Summable (fun k => ‖v k‖^2) := by
    have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/2:ℝ)^2)
      (by norm_num)
    refine hg.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    intro k
    rw [← pow_mul,mul_comm 2 k,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvnorm k) 2
  obtain ⟨w,hw,hvw⟩ := envelope v hv hs
  obtain ⟨k,hk⟩ := exists_nat_gt ‖J n w‖
  exact hk.not_ge ((hvbad k).le.trans (ray_order hn hrep (hv k) hw (hvw k)))

theorem ray_continuous {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) :
    ContinuousOn (J n) {v | Supported v} := by
  obtain ⟨C,hc,hb⟩ := ray_bounded hn hrep
  apply LipschitzOnWith.continuousOn (K := ⟨C,hc.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  rw [dist_eq_norm,dist_eq_norm,← ray_sub hn hrep hv hw]
  exact hb _ (supported_sub hv hw)

/-- The representation on the compact parameter family suffices, including
any limit media. If the original S is not closed, its representation
alone cannot justify this statement on the missing boundary points. -/
theorem ray_input_with_representation {S : Set Medium} (hne : S.Nonempty)
    {r b : ℝ} (hr : 1 < r) (hrb : r < b)
    {A : Type*} [TopologicalSpace A] [CompactSpace A] (F : A → Medium)
    (cover : S ⊆ range F) (J : Medium → Contrast → InData b)
    {u : Rays} {τ : ExitTimes}
    (hsimple : SimpleFamily S) (hrays : OpticalRays S b u τ)
    (hrep : RayRepresentation (range F) b u τ J)
    {E : Plane → Probe} (he : CutoffTests E)
    (hd : ExteriorDensity) (hs : SmoothL2Density)
    (L R T M : A → State →L[ℝ] State)
    (near far : A → Fin 2 → State →L[ℝ] State)
    (N : A → Test r → State)
    (hl : ∀ v, Continuous (fun a => L a v))
    (hrm : ∀ v, Continuous (fun a => R a v))
    (hn : NormalDecomposition F J L R)
    (hc : ∀ i, Continuous (fun a => N a i))
    (hdiag : ∀ a, ∀ i : Test r, inner ℝ (down i.val) (N a i) = ‖J (F a) i.val‖^2)
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hleft : ∀ a, Function.LeftInverse (M a) (T a))
    (hm : ∀ a, MapsTo (M a) (range low.op) (range low.op))
    (ht : ∀ a, LocalDerivativeTests (N a) (T a) (near a) (far a))
    (hi : ∀ a, ∀ v : Contrast, Supported v → J (F a) v = 0 → v = 0) :
    RayInput S b u τ J := by
  have hS : RayRepresentation S b u τ J := fun n hn => hrep n (cover hn)
  exact ray_input_from_local_tests hne hr hrb F cover J hsimple hrays hS he hd hs L R T M
    near far N hl hrm hn hc hdiag hpair hleft hm ht
    (fun a => ray_continuous (show F a ∈ range F from ⟨a,rfl⟩) hrep) hi

#print axioms envelope
#print axioms ray_bounded
#print axioms ray_continuous
#print axioms ray_input_with_representation
end Helmholtz.Interfaces.RayForms
end

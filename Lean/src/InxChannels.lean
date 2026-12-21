import InxLift

/-!
Lemma 5.1, TeX 1457–1472. Two full volume-corrected fields, with
first component T₁ = I + S₁ and second component Mᵥ (I + S₂). The
only L∞ bound is on the correction S₂, never on an arbitrary L²
incident wave. The output is complex bilinear as required by the
transpose in the volume resolvent identity.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

variable {ν : Measure Plane} [IsFiniteMeasure ν]

theorem bar_mem (v : Field ν) : MemLp (fun z => conj (v z)) 2 ν := by
  have h : Continuous (fun z : ℂ => conj z) := by fun_prop
  refine (Lp.memLp v).mono
    (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)) ?_
  filter_upwards with x
  rw [Complex.norm_conj]

def barField (v : Field ν) := (bar_mem v).toLp (fun z => conj (v z))

theorem bar_point (v : Field ν) : ∀ᵐ x ∂ν, barField v x = conj (v x) :=
  (bar_mem v).coeFn_toLp

theorem bar_involution (v : Field ν) : barField (barField v) = v := by
  apply Lp.ext
  filter_upwards [bar_point (barField v),bar_point v] with x h₁ h₂
  rw [h₁,h₂]
  simp

theorem bar_add (v w : Field ν) :
    barField (v+w) = barField v + barField w := by
  apply Lp.ext
  filter_upwards [bar_point (v+w),bar_point v,bar_point w,
    Lp.coeFn_add v w,Lp.coeFn_add (barField v) (barField w)]
    with x h₀ hv hw h ha
  simp only [h₀,h,ha,Pi.add_apply,hv,hw,map_add]

theorem bar_scale (c : ℂ) (v : Field ν) :
    barField (c • v) = conj c • barField v := by
  apply Lp.ext
  filter_upwards [bar_point (c • v),bar_point v,
    Lp.coeFn_smul c v,Lp.coeFn_smul (conj c) (barField v)] with x h₀ hv h hs
  simp only [h₀,h,hs,Pi.smul_apply,hv,smul_eq_mul,map_mul]

theorem bar_contract (v : Field ν) : ‖barField v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [bar_point v] with x hx
  rw [hx,Complex.norm_conj]

theorem bar_norm (v : Field ν) : ‖barField v‖ = ‖v‖ := by
  apply le_antisymm (bar_contract v)
  simpa only [bar_involution] using bar_contract (barField v)

abbrev Channel (ν : Measure Plane) := Pair ν →L[ℂ] Field ν

def left (S : EndField ν) : Channel ν :=
  (1 + S).comp (ContinuousLinearMap.fst ℂ (Field ν) (Field ν))

def right (v : Field ν) (M S : EndField ν) : Channel ν :=
  (‖v‖:ℂ) • (ContinuousLinearMap.snd ℂ (Field ν) (Field ν)) +
  (M.comp S).comp (ContinuousLinearMap.fst ℂ (Field ν) (Field ν))

theorem left_on_lift (v : Field ν) (M S : EndField ν) (u : Field ν) :
    left S (lift v M u) = u + S u := rfl

theorem right_on_lift {v : Field ν} {M : EndField ν}
    (h : Multiplies v M) (S : EndField ν) (u : Field ν) :
    right v M S (lift v M u) = M (u + S u) := by
  change (‖v‖:ℂ) • (lift v M u).2 + M (S u) = _
  rw [restore h,map_add]

def correctionBound (S : EndField ν) (L : ℝ) : Prop :=
  ∀ u : Field ν, ∀ᵐ z ∂ν, ‖S u z‖ ≤ L * ‖u‖

theorem left_norm {S : EndField ν} {A : ℝ} (ha : ‖1+S‖ ≤ A) :
    ‖left S‖ ≤ A := by
  have hn := (norm_nonneg _).trans ha
  refine (left S).opNorm_le_bound hn ?_
  intro z
  have hz : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  exact ((1+S : EndField ν).le_opNorm z.1).trans
    (mul_le_mul ha hz (norm_nonneg _) hn)

theorem right_norm {v : Field ν} {M : EndField ν}
    (h : Multiplies v M) {S : EndField ν} {L : ℝ}
    (hl : 0 ≤ L) (hs : correctionBound S L) :
    ‖right v M S‖ ≤ (1+L)*‖v‖ := by
  refine (right v M S).opNorm_le_bound (by positivity) ?_
  intro z
  have h₁ : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  change ‖(‖v‖:ℂ) • z.2 + M (S z.1)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ‖v‖*‖z‖ + (L*‖z‖)*‖v‖ := by
      apply add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      refine (mult_bounded h (by positivity : 0 ≤ L*‖z.1‖) (hs z.1)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hl) (norm_nonneg _)
    _ = _ := by ring

def volumeCore (k : ℝ) (A B : Channel ν) : Pair ν →ₗ[ℂ] Pair ν →L[ℂ] ℂ where
  toFun g := (k:ℂ)^2 • ((innerSL ℂ (barField (A g))).comp B)
  map_add' := by
    intro x y
    apply ContinuousLinearMap.ext
    intro w
    change (k:ℂ)^2 * inner ℂ (barField (A (x+y))) (B w) =
      (k:ℂ)^2 * inner ℂ (barField (A x)) (B w) +
        (k:ℂ)^2 * inner ℂ (barField (A y)) (B w)
    rw [map_add,bar_add,inner_add_left,mul_add]
  map_smul' := by
    intro c x
    apply ContinuousLinearMap.ext
    intro w
    change (k:ℂ)^2 * inner ℂ (barField (A (c • x))) (B w) =
      c * ((k:ℂ)^2 * inner ℂ (barField (A x)) (B w))
    rw [map_smul,bar_scale,inner_smul_left]
    simp
    <;> ring

theorem volume_norm (k : ℝ) (A B : Channel ν) (g : Pair ν) :
    ‖volumeCore k A B g‖ ≤ (k^2 * ‖A‖ * ‖B‖) * ‖g‖ := by
  refine (volumeCore k A B g).opNorm_le_bound (by positivity) ?_
  intro x
  change ‖(k:ℂ)^2 * inner ℂ (barField (A g)) (B x)‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ k^2 * ((‖A‖*‖g‖) * (‖B‖*‖x‖)) := by
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (sq_nonneg _)
      rw [bar_norm]
      exact mul_le_mul (A.le_opNorm g) (B.le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def pairResponse (k : ℝ) (v : Field ν) (M S T : EndField ν) : Response (Pair ν) :=
  (volumeCore k (left S) (right v M T)).mkContinuous
    (k^2 * ‖left S‖ * ‖right v M T‖) (volume_norm _ _ _)

theorem response_size {k A L : ℝ} {v : Field ν} {M S T : EndField ν}
    (h : Multiplies v M) (ha : ‖1+S‖ ≤ A) (hl : 0 ≤ L) (ht : correctionBound T L) :
    ‖pairResponse k v M S T‖ ≤ k^2 * A * ((1+L)*‖v‖) := by
  have he : ‖pairResponse k v M S T‖ ≤ k^2 * ‖left S‖ * ‖right v M T‖ :=
    (pairResponse k v M S T).opNorm_le_bound (by positivity) (volume_norm _ _ _)
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left (left_norm ha) (sq_nonneg _))
    (right_norm h hl ht) (norm_nonneg _) (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans ha)))

theorem response_poly {k A L : ℝ} {p r : ℕ} {v : Field ν} {M S T : EndField ν}
    (hk : 0 < k) (h : Multiplies v M) (ha : ‖1+S‖ ≤ A*(1+k)^p)
    (hl : 0 ≤ L) (ht : correctionBound T (L*(1+k)^r)) :
    ‖pairResponse k v M S T‖ ≤ A*(1+L)*(1+k)^(2+p+r)*‖v‖ := by
  have hb := (norm_nonneg _).trans ha
  have he : 1+L*(1+k)^r ≤ (1+L)*(1+k)^r := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by linarith : 1 ≤ 1+k)) le_rfl
  refine (response_size h ha (by positivity) ht).trans ?_
  calc
    _ ≤ (1+k)^2 * (A*(1+k)^p) * (((1+L)*(1+k)^r)*‖v‖) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hk.le (by linarith : k ≤ 1+k) 2) hb)
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity) ?_
      exact mul_nonneg (sq_nonneg _) hb
    _ = _ := by rw [pow_add,pow_add]; ring

theorem response_exact (k : ℝ) {v : Field ν} {M : EndField ν}
    (h : Multiplies v M) (S T : EndField ν) (g f : Field ν) :
    pairResponse k v M S T (lift v M g) (lift v M f) =
      (k:ℂ)^2 * (∫ z, (g+S g) z * v z * (f+T f) z ∂ν) := by
  change (k:ℂ)^2 * inner ℂ (barField (left S (lift v M g))) (right v M T (lift v M f)) = _
  rw [left_on_lift,right_on_lift h,MeasureTheory.L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [bar_point (g+S g),h (f+T f)] with z hz hm
  rw [hz,hm]
  simp [RCLike.inner_apply]
  <;> ring

#print axioms bar_mem
#print axioms bar_point
#print axioms bar_involution
#print axioms bar_add
#print axioms bar_scale
#print axioms bar_contract
#print axioms bar_norm
#print axioms left_on_lift
#print axioms right_on_lift
#print axioms left_norm
#print axioms right_norm
#print axioms volume_norm
#print axioms response_size
#print axioms response_poly
#print axioms response_exact

end Helmholtz.Optimality.AngularParity.Disk.Wide
end

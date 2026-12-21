import WindowWeightedMass

/-!
Lemma 4.3. The energy-averaged signed jump converges to the actual
bounded multiplier in the spectral representation. The spectral
space is permitted to have atoms and infinite total measure.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
variable {Φ : Coordinates μ} {E : Ω → ℝ} {w : ℝ → ℂ} {a b ε : ℝ}

def jumpIntegral (w : ℝ → ℂ) (a b : ℝ) (Rp Rm : ℝ → Op) (f g : Signal) :=
  ∫ k in Ioc a b, w k * inner ℂ g (jump (Rp k) (Rm k) f)

theorem weighted_jump (hE : Measurable E) (hab : a ≤ b) (he : 0 < ε)
    (hw : Continuous w) (hs : tsupport w ⊆ Ioo a b)
    (Rp Rm : ℝ → Op)
    (plus : ∀ k, Mult Φ (symbol E 1 k ε) (Rp k))
    (minus : ∀ k, Mult Φ (symbol E (-1) k ε) (Rm k)) (f g : Signal) :
    Integrable (fun y => weightedMass a b w ε (E y) * pairDensity Φ f g y) μ ∧
    jumpIntegral w a b Rp Rm f g =
      ∫ y, weightedMass a b w ε (E y) * pairDensity Φ f g y ∂μ := by
  obtain ⟨B,_,hb⟩ := test_bound hab hw hs
  let ν := volume.restrict (Ioc a b)
  let F := fun k y => (poisson ε (E y-k) : ℂ) * pairDensity Φ f g y
  let G := fun k y => w k * F k y
  have hF : Integrable (Function.uncurry F) (ν.prod μ) := flux_integrable hE hab he Φ f g
  have hG : Integrable (Function.uncurry G) (ν.prod μ) := by
    refine (hF.norm.const_mul B).mono'
      ((hw.measurable.comp measurable_fst).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun p => by
      change ‖w p.1 * F p.1 p.2‖ ≤ B * ‖F p.1 p.2‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have hp (k : ℝ) : w k * inner ℂ g (jump (Rp k) (Rm k) f) = ∫ y, G k y ∂μ := by
    unfold G F
    rw [integral_const_mul,(jump_pair he (plus k) (minus k) f g).2]
    simp only [pairDensity,mul_assoc]
  have hm : (fun y => weightedMass a b w ε (E y) * pairDensity Φ f g y) =
      fun y => ∫ k, G k y ∂ν := by
    funext y
    unfold weightedMass
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    exact mul_assoc _ _ _
  rw [hm]
  refine ⟨hG.integral_prod_right,?_⟩
  unfold jumpIntegral
  simp_rw [hp]
  exact integral_integral_swap hG

theorem weighted_stone (hE : Measurable E) (hab : a < b)
    (hw : Continuous w) (hs : tsupport w ⊆ Ioo a b)
    (Rp Rm : ℝ → ℝ → Op)
    (plus : ∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E 1 k ε) (Rp ε k))
    (minus : ∀ ε : ℝ, 0 < ε → ∀ k, Mult Φ (symbol E (-1) k ε) (Rm ε k))
    {P : Op} (hp : Mult Φ (fun y => w (E y)) P) (f g : Signal) :
    Tendsto (fun ε => jumpIntegral w a b (Rp ε) (Rm ε) f g)
      (𝓝[>] 0) (𝓝 (inner ℂ g (P f))) := by
  obtain ⟨B,hb,hbound⟩ := test_bound hab.le hw hs
  have ht : inner ℂ g (P f) = ∫ y, w (E y) * pairDensity Φ f g y ∂μ := by
    rw [← Φ.inner_map_map g (P f),L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp f] with y hy
    change Φ (P f) y * conj (Φ g y) = _
    rw [hy,pairDensity,mul_assoc]
  have ht' : Tendsto (fun ε =>
      ∫ y, weightedMass a b w ε (E y) * pairDensity Φ f g y ∂μ)
      (𝓝[>] 0) (𝓝 (∫ y, w (E y) * pairDensity Φ f g y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ ((density_integrable Φ f g).norm.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact (weighted_jump hE hab.le he hw hs (Rp ε) (Rm ε)
        (plus ε he) (minus ε he) f g).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (mass_bound hab.le hw hb hbound he _) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun y =>
        (weighted_mass_limit hab hw hs (E y)).mul tendsto_const_nhds
  rw [ht]
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (weighted_jump hE hab.le he hw hs (Rp ε) (Rm ε)
    (plus ε he) (minus ε he) f g).2.symm

#print axioms weighted_jump
#print axioms weighted_stone

end Helmholtz.Nontrapping.WindowCommutators.Stone
end

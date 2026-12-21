import FinishDPhysical

/-! main.tex 1071–1094 (C). Recover M itself and transport estimates
on χ M to any prescribed compact positive energy band. The proof
works also where χ vanishes and never divides by χ. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open TimeGap (Energy Physics observed_positive observed_profile)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.Radial.Circle (ν)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Nontrapping.EscapeGraph (mask mask_ae)
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {V X : FieldPair} {χ : ℝ → ℝ} {S a b a' b' h C : ℝ}
    {M : Signal →L[ℂ] BandData a b} {M' : Signal →L[ℂ] BandData a' b'}

structure CompactRows (S : ℝ) (V : FieldPair) : Prop where
  first : positiveRows V.1
  second : positiveRows V.2
  outside : ∀ x : Plane, S < ‖x‖ → ∀ E, V.1 E x = 0

theorem CompactRows.zero (v : CompactRows S V) (χ : ℝ → ℝ) (x : Plane) (hx : S < ‖x‖)
    (E : ℝ) : bandProfile χ V (x,E) = 0 := by
  apply norm_eq_zero.mp
  rw [bandProfile,norm_smul,angular_pair_norm,v.outside _ hx]
  simp

theorem CompactRows.cont (v : CompactRows S V) (hc : Profile χ) :
    Continuous (bandProfile χ V) := observed_profile hc v.first v.second

theorem CompactRows.measurement (v : CompactRows S V) (hc : Profile χ) (a b : ℝ) :
    ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ V M := by
  refine create_measurement a b (v.cont hc) (isCompact_closedBall (0:Plane) S) ?_
  intro x hx E
  exact Or.inl (v.outside x (by simpa [Metric.mem_closedBall] using hx) E)

theorem CompactRows.formula (v : CompactRows S V) (hc : Profile χ) (hm : measuresRows χ V M)
    (f : Signal) :
    ∀ᵐ E ∂bandMeasure a b, M f E = rowIntegral f (bandProfile χ V) E := by
  let K := Metric.closedBall (0:Plane) S
  have hk : IsCompact K := isCompact_closedBall _ _
  let g := mask K hk.measurableSet f
  have hg : ∀ᵐ x ∂(volume : Measure Plane), g x = K.indicator (fun y => f y) x :=
    mask_ae _ _ _
  have hi : Integrable (fun x => g x) := by
    apply cutoff_l1 hk
    filter_upwards [hg] with x hx ho
    rw [hx,indicator_of_notMem ho]
  have hu' (u : BandData a b) : inner ℂ u (M f) = inner ℂ u (M g) := by
    rw [weak_measurement hm,weak_measurement hm]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases ho : x ∈ K
    · rw [hx,indicator_of_mem ho]
    have he : S < ‖x‖ := by simpa [K,Metric.mem_closedBall] using ho
    simp [v.zero χ x he]
  have hu : M f = M g := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_right,hu',sub_self]
  have ht : HasCompactSupport (bandProfile χ V) := by
    apply HasCompactSupport.intro (hk.prod hc.compact.isCompact)
    rintro ⟨x,E⟩ ho
    by_cases hx : x ∈ K
    · have he : E ∉ tsupport χ := fun he => ho ⟨hx,he⟩
      simp [bandProfile,image_eq_zero_of_notMem_tsupport he]
    exact v.zero χ x (by simpa [K,Metric.mem_closedBall] using hx) E
  obtain ⟨z,hz⟩ := (v.cont hc).norm.exists_forall_ge_of_hasCompactSupport ht.norm
  rw [hu]
  filter_upwards [measured_values hm hi (v.cont hc) hz] with E hE
  rw [hE]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  by_cases ho : x ∈ K
  · rw [hx,indicator_of_mem ho]
  have he : S < ‖x‖ := by simpa [K,Metric.mem_closedBall] using ho
  rw [v.zero χ x he,smul_zero,smul_zero]

/-- Both operators are defined on all of L². The second equality keeps
the energy multiplier at the same E and in the same angular L² space. -/
def Unweighted (χ : ℝ → ℝ) (V : FieldPair) (M : Signal →L[ℂ] BandData a b) :=
  ∃ R : Signal →L[ℂ] BandData a b, measuresRows (fun _ => 1) V R ∧
    ∀ f : Signal, ∀ᵐ E ∂bandMeasure a b,
      R f E = rowIntegral f (bandProfile (fun _ => 1) V) E ∧
      M f E = (χ E:ℂ) • R f E

theorem CompactRows.raw (v : CompactRows S V) (hc : Energy χ a b) (hm : measuresRows χ V M) :
    Unweighted χ V M := by
  obtain ⟨ρ,hρ⟩ := Arc.range_cut (sq_pos_of_pos hc.pos)
    (pow_le_pow_left₀ hc.pos.le hc.order 2)
  have hP : Profile ρ := ⟨hρ.smooth,hρ.compact,fun _ ht => hρ.pos _ ht⟩
  obtain ⟨R,hr⟩ := v.measurement hP a b
  have hot (E : ℝ) (he : E ∈ Icc (a^2) (b^2)) (x : Plane) :
      bandProfile ρ V (x,E) = bandProfile (fun _ => 1) V (x,E) := by
    simp only [bandProfile,hρ.one E he]
  refine ⟨R,?_,?_⟩
  · obtain ⟨K,hK,hk⟩ := hr
    refine ⟨K,hK,?_⟩
    intro x
    filter_upwards [hk x,ae_restrict_mem (μ:=volume)
      (show MeasurableSet (Icc (a^2) (b^2)) from measurableSet_Icc)] with E hE he
    exact hE.trans (hot E he x)
  intro f
  filter_upwards [v.formula hc.profile hm f,v.formula hP hr f,ae_restrict_mem (μ:=volume)
    (show MeasurableSet (Icc (a^2) (b^2)) from measurableSet_Icc)] with E hE hE' he
  have heq : R f E = rowIntegral f (bandProfile (fun _ => 1) V) E := by
    rw [hE']
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg (fun z => f x • z) (hot E he x))
  refine ⟨heq,?_⟩
  rw [hE,heq,rowIntegral,rowIntegral,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [bandProfile,Complex.ofReal_one,one_smul]
  exact smul_comm _ _ _

/-- The literal tensor carries no angular normalization. The factor
(2π)⁻¹ belongs to the isometry to the implementation using dθ₁ dθ₂. -/
def literalRows (V : FieldPair) (f : Signal) (E : ℝ) : TwoAngles :=
  ∫ x : Plane, f x • tensorVector (V.1 E x) (V.2 E x)

def sigmaSquare (G : ℝ → TwoAngles) (a b : ℝ) : ℝ :=
  ∫ E, ((∫ z, ‖G E z‖^2 ∂(ν.prod ν))/(2*π)^2) ∂bandMeasure a b

/-- main.tex 432 and 1071–1084 (C). Identify both energy-band norms
in the original dE dσ(d₁) dσ(d₂) normalization. -/
theorem Unweighted.literal (hM : Unweighted χ V M) :
    ∃ R : Signal →L[ℂ] BandData a b, ∀ f : Signal,
      (∀ᵐ E ∂bandMeasure a b, R f E = ((2*π:ℝ):ℂ)⁻¹ • literalRows V f E ∧
        M f E = ((2*π:ℝ):ℂ)⁻¹ • ((χ E:ℂ) • literalRows V f E)) ∧
      ‖R f‖^2 = sigmaSquare (literalRows V f) a b ∧
      ‖M f‖^2 = sigmaSquare (fun E => (χ E:ℂ) • literalRows V f E) a b := by
  obtain ⟨R,_,hR⟩ := hM
  refine ⟨R,?_⟩
  intro f
  have he : ∀ᵐ E ∂bandMeasure a b, R f E = ((2*π:ℝ):ℂ)⁻¹ • literalRows V f E ∧
        M f E = ((2*π:ℝ):ℂ)⁻¹ • ((χ E:ℂ) • literalRows V f E) := by
    filter_upwards [hR f] with E h
    have h₁ : R f E = ((2*π:ℝ):ℂ)⁻¹ • literalRows V f E := by
      rw [h.1,literalRows,← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [bandProfile,Complex.ofReal_one,one_smul,angularPair]
      exact smul_comm _ _ _
    exact ⟨h₁,by rw [h.2,h₁,smul_comm]⟩
  have eq (g : BandData a b) (G : ℝ → TwoAngles)
      (hg : ∀ᵐ E ∂bandMeasure a b, g E = ((2*π:ℝ):ℂ)⁻¹ • G E) :
      ‖g‖^2 = sigmaSquare G a b := by
    rw [square_lp,sigmaSquare]
    apply integral_congr_ae
    filter_upwards [hg] with E hE
    rw [hE,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),mul_pow,inv_pow,square_lp (G E),div_eq_mul_inv]
    exact mul_comm _ _
  exact ⟨he,eq _ _ (he.mono fun _ h => h.1),eq _ _ (he.mono fun _ h => h.2)⟩

#print axioms Unweighted.literal

private theorem norm_formula (v : CompactRows S V) (hc : Energy χ a b)
    (hm : measuresRows χ V M) (f : Signal) :
    ‖M f‖^2 = ∫ E : ℝ, ‖rowIntegral f (bandProfile χ V) E‖^2 := by
  rw [square_lp]
  have hu (E : ℝ) (he : E ∉ Icc (a^2) (b^2)) :
      ‖rowIntegral f (bandProfile χ V) E‖^2 = 0 := by
    have hχ : E ∉ tsupport χ := fun h => he (Ioo_subset_Icc_self (hc.cover h))
    simp [rowIntegral,bandProfile,image_eq_zero_of_notMem_tsupport hχ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu]
  apply integral_congr_ae
  filter_upwards [v.formula hc.profile hm f] with E hE
  rw [hE]

theorem CompactRows.transfer (v : CompactRows S V) (hc : Energy χ a b)
    (hc' : Energy χ a' b') (hm : measuresRows χ V M) (hm' : measuresRows χ V M') :
    ‖M'‖ ≤ ‖M‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro f
  have he := (norm_formula v hc' hm' f).trans (norm_formula v hc hm f).symm
  exact (show ‖M' f‖ ≤ ‖M f‖ by nlinarith [norm_nonneg (M' f),norm_nonneg (M f)]).trans
    (M.le_opNorm f)

#print axioms CompactRows.zero
#print axioms CompactRows.cont
#print axioms CompactRows.measurement
#print axioms CompactRows.formula
#print axioms CompactRows.raw
#print axioms CompactRows.transfer
end Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
end

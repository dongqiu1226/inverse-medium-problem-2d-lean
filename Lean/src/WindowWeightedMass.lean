import WindowMovingEnergy

/-!
Lemma 4.3. Weighted Stone formula in the spectral variable. A test
function supported in the open energy interval kills the two atom
weights, even if the spectral measure itself charges the endpoints.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {a b ε B : ℝ} {w : ℝ → ℂ}

def weightedMass (a b : ℝ) (w : ℝ → ℂ) (ε y : ℝ) : ℂ :=
  ∫ k in Ioc a b, w k * (poisson ε (y-k) : ℂ)

theorem test_bound (hab : a ≤ b) (hw : Continuous w) (hs : tsupport w ⊆ Ioo a b) :
    ∃ B : ℝ, 0 < B ∧ ∀ k, ‖w k‖ ≤ B := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc a b).Nonempty from ⟨a,le_rfl,hab⟩) hw.norm.continuousOn
  refine ⟨‖w x‖+1,by positivity,?_⟩
  intro k
  by_cases h : w k = 0
  · rw [h,norm_zero]; positivity
  · exact (hx (Ioo_subset_Icc_self (hs (subset_closure h)))).trans
      (le_add_of_nonneg_right zero_le_one)

theorem mass_bound (hab : a ≤ b) (hw : Continuous w)
    (hb : 0 < B) (hbound : ∀ k, ‖w k‖ ≤ B) (he : 0 < ε) (y : ℝ) :
    ‖weightedMass a b w ε y‖ ≤ B := by
  have h₁ := continuous_poisson he y
  have h₂ := hw.mul (Complex.continuous_ofReal.comp h₁)
  unfold weightedMass
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (h₂.intervalIntegrable a b).1.norm
      ((h₁.intervalIntegrable a b).1.const_mul B) ?_).trans ?_)
  · intro k
    change ‖w k * (poisson ε (y-k) : ℂ)‖ ≤ B * poisson ε (y-k)
    rw [norm_mul,Complex.norm_of_nonneg (poisson_nonneg he _)]
    exact mul_le_mul_of_nonneg_right (hbound k) (poisson_nonneg he _)
  · rw [integral_const_mul,poisson_mass hab he]
    exact mul_le_of_le_one_right hb.le ((le_abs_self _).trans (mass_abs _ _ _ _))

/-- A near/far estimate for continuous weights. No derivative or
spectrum-dependent rate of weak convergence is assumed. -/
theorem weighted_defect (hab : a ≤ b) (hw : Continuous w)
    (hb : 0 < B) (hbound : ∀ k, ‖w k‖ ≤ B) (he : 0 < ε) (y : ℝ)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (close : ∀ k, dist k y < r → dist (w k) (w y) < δ) :
    ‖weightedMass a b w ε y - w y * (mass ε a b y : ℂ)‖ ≤
      δ + (volume.real (Ioc a b)) * (2*B*(ε/(Real.pi*r^2))) := by
  let p := fun k => poisson ε (y-k)
  let F := fun k => (w k-w y) * (p k : ℂ)
  let D := 2*B*(ε/(Real.pi*r^2))
  have hp : Continuous p := continuous_poisson he y
  have hc : Continuous (fun k => (p k : ℂ)) := Complex.continuous_ofReal.comp hp
  have hf : Continuous F := (hw.sub continuous_const).mul hc
  have hi := (hp.intervalIntegrable (μ := volume) a b).1
  have heq : weightedMass a b w ε y - w y * (mass ε a b y : ℂ) =
      ∫ k in Ioc a b, F k := by
    unfold weightedMass F p
    simp_rw [sub_mul]
    have hsub := integral_sub ((hw.mul hc).intervalIntegrable (μ := volume) a b).1
      ((hc.intervalIntegrable (μ := volume) a b).1.const_mul (w y))
    simp only [Pi.mul_apply,p] at hsub
    rw [hsub, integral_const_mul,
      integral_complex_ofReal,poisson_mass hab he]
  have hd : 0 ≤ D := by unfold D; positivity
  have hpt (k : ℝ) : ‖F k‖ ≤ δ*p k + D := by
    have hn : 0 ≤ p k := poisson_nonneg he _
    rw [show F k = (w k-w y)*(p k : ℂ) by rfl,norm_mul,Complex.norm_of_nonneg hn]
    rcases lt_or_ge (dist k y) r with h | h
    · have ht := close k h
      rw [dist_eq_norm_sub] at ht
      exact (mul_le_mul_of_nonneg_right ht.le hn).trans (le_add_of_nonneg_right hd)
    · have hdist : r^2 ≤ (y-k)^2 := by
        rw [dist_comm,Real.dist_eq] at h
        simpa only [sq_abs] using pow_le_pow_left₀ hr.le h 2
      have hp' : p k ≤ ε/(Real.pi*r^2) := by
        exact div_le_div_of_nonneg_left he.le (by positivity)
          (mul_le_mul_of_nonneg_left (hdist.trans (le_add_of_nonneg_right (sq_nonneg _)))
            Real.pi_pos.le)
      have hw' : ‖w k-w y‖ ≤ 2*B :=
        (norm_sub_le _ _).trans (by linarith [hbound k,hbound y])
      exact (mul_le_mul hw' hp' hn (by positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg hδ.le hn))
  rw [heq]
  have hiD : IntegrableOn (fun _ => D) (Ioc a b) := integrable_const _
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hf.intervalIntegrable a b).1.norm
      ((hi.const_mul δ).add hiD) hpt).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul δ) hiD,integral_const_mul,setIntegral_const,smul_eq_mul]
  unfold p
  rw [poisson_mass hab he]
  exact add_le_add (mul_le_of_le_one_right hδ.le
    ((le_abs_self _).trans (mass_abs _ _ _ _))) le_rfl


theorem weighted_mass_limit (hab : a < b) (hw : Continuous w)
    (hs : tsupport w ⊆ Ioo a b) (y : ℝ) :
    Tendsto (fun ε => weightedMass a b w ε y) (𝓝[>] 0) (𝓝 (w y)) := by
  obtain ⟨B,hb,hbound⟩ := test_bound hab.le hw hs
  have hdef : Tendsto (fun ε => weightedMass a b w ε y - w y * (mass ε a b y : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro δ hδ
    have hδ' : 0 < δ/2 := by positivity
    obtain ⟨r,hr,close⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := y)) (δ/2) hδ'
    let K := fun ε : ℝ => volume.real (Ioc a b) * (2*B*(ε/(Real.pi*r^2)))
    have hc : Continuous K := by unfold K; fun_prop
    have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), K ε < δ/2 :=
      (hc.continuousWithinAt.tendsto).eventually
        (Iio_mem_nhds (by simpa [K] using hδ' : K 0 < δ/2))
    filter_upwards [self_mem_nhdsWithin,hsmall] with ε he hr'
    rw [dist_zero_right]
    exact (weighted_defect hab.le hw hb hbound he y hδ' hr
      (fun k hk => close hk)).trans_lt (by change δ/2+K ε < δ; linarith)
  have he : w y * (window a b y : ℂ) = w y := by
    by_cases hy : w y = 0
    · rw [hy,zero_mul]
    have hy' := hs (subset_closure hy)
    rw [window_values hab,if_neg (not_or.mpr ⟨hy'.1.ne',hy'.2.ne⟩),if_pos (show a < y ∧ y < b from hy')]
    simp
  have hmain := (tendsto_const_nhds (x := w y)).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (mass_limit a b y))
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,he] using hdef.add hmain

#print axioms test_bound
#print axioms mass_bound
#print axioms weighted_defect
#print axioms weighted_mass_limit

end Helmholtz.Nontrapping.WindowCommutators.Stone
end

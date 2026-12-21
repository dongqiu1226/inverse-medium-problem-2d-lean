import WindowEndpoint

/-!
Lemma 4.3, energy-averaged truncation of the resolvent. The
cutoff approximation is removed at fixed h, ε and T. The resulting
estimate is uniform in ε>0 and valid for every positive real order.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h ε : ℝ} {U : ℝ → Op}
variable {a b T : ℝ}

theorem endpoint_full
    (onto : Function.Surjective Φ) (hE : Measurable E)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (f g : Signal)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 < ε)
    (hab : a ≤ b) (ht : 0 < T)
    (w : ℕ → ℝ → ℂ) (hc : ∀ j, Continuous (w j))
    (hd : ∀ j x, x ∈ Icc a b → HasDerivAt (w j) (w (j+1) x) x)
    (edge : ∀ j, w j a = 0 ∧ w j b = 0)
    {R : ℝ → Op} (rep : ∀ k, Mult Φ (symbol E σ k ε) (R k)) (n : ℕ) :
    IntegrableOn (fun k => w 0 k * inner ℂ g (wave U σ h k ε (R k f) T)) (Ioc a b) ∧
    ‖∫ k in Ioc a b, w 0 k * inner ℂ g (wave U σ h k ε (R k f) T)‖ ≤
      ((∫ k in Ioc a b, ‖w (n+2) k‖)*h^(n+1)/T^(n+1))*‖f‖*‖g‖ := by
  have hr := resolvent_continuous rep hσ he f
  have hp : Continuous (fun k => w 0 k * inner ℂ g (wave U σ h k ε (R k f) T)) := by
    have hx := (U T).continuous.comp hr
    have hz : Continuous (fun k => damp σ h k ε T) := by unfold damp pole; fun_prop
    exact (hc 0).mul (continuous_const.inner (hz.smul hx))
  refine ⟨(hp.intervalIntegrable a b).1,?_⟩
  choose P Q hP cut hQ clip using fun j : ℕ => spectral_cutoffs onto hE j (by positivity)
  have hv := cut_strong hE cut f
  let F := fun v : Signal => fun k => w 0 k * inner ℂ g (wave U σ h k ε (R k v) T)
  have hstep (j : ℕ) :=
    endpoint_packet ev (clip j) (by positivity) (cut_in_band (cut j) f)
      g hσ hh he hab ht w hc hd edge rep n
  have hl : Tendsto (fun j => ∫ k in Ioc a b, F (P j f) k) atTop
      (𝓝 (∫ k in Ioc a b, F f k)) := by
    have hi : IntegrableOn (fun k => ‖w 0 k‖ * (‖g‖ * (ε⁻¹*‖f‖))) (Ioc a b) :=
      ((hc 0).intervalIntegrable a b).1.norm.mul_const _
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Filter.Eventually.of_forall fun j => (hstep j).1.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun j => Filter.Eventually.of_forall fun k => ?_
      have hpf : ‖P j f‖ ≤ ‖f‖ := ((P j).le_opNorm f).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hP j))
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((wave_le ev (rep k) hσ hh he (P j f) ht.le).trans
          (mul_le_mul_of_nonneg_left hpf (by positivity))) (norm_nonneg _))) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun k => ?_
      have hc' : Continuous (fun v => F v k) := by
        unfold F wave
        fun_prop
      exact (hc'.tendsto f).comp hv
  let B := (∫ k in Ioc a b, ‖w (n+2) k‖)*h^(n+1)/T^(n+1)
  have hb : Tendsto (fun j => B*‖P j f‖*‖g‖) atTop (𝓝 (B*‖f‖*‖g‖)) :=
    (tendsto_const_nhds.mul hv.norm).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hl.norm hb (Filter.Eventually.of_forall fun j => (hstep j).2)


/-- Class C uniform time-cutoff step. The leading constant depends on
the packet, its derivatives, T₀ and the requested order. In particular
it is independent of the spectral parameter ε and the medium. -/
theorem averaged_resolvent.{u} {T₀ : ℝ} (ht₀ : 0 < T₀) (hab : a ≤ b)
    (w : ℕ → ℝ → ℂ) (hc : ∀ j, Continuous (w j))
    (hd : ∀ j x, x ∈ Icc a b → HasDerivAt (w j) (w (j+1) x) x)
    (edge : ∀ j, w j a = 0 ∧ w j b = 0) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
      ∀ {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ},
      ∀ (Φ : Coordinates ν) (E : Ξ → ℝ), Function.Surjective Φ → Measurable E →
      ∀ σ h ε T : ℝ, |σ| = 1 → 0 < h → h ≤ 1 → 0 < ε → T₀ ≤ T →
      ∀ (U R : ℝ → Op),
        (∀ t, Mult Φ (phase E (σ*t) h) (U t)) →
        (∀ k, Mult Φ (symbol E σ k ε) (R k)) →
      ∀ f g : Signal,
        IntegrableOn (fun k => w 0 k * inner ℂ g
          (R k f - timePiece U σ h k ε 0 T f)) (Ioc a b) ∧
        ‖∫ k in Ioc a b, w 0 k * inner ℂ g
          (R k f - timePiece U σ h k ε 0 T f)‖ ≤ C*h^M*‖f‖*‖g‖ := by
  intro M hM
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let J := ∫ k in Ioc a b, ‖w (n+2) k‖
  have hj : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  let K := J/T₀^(n+1)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K+1,by positivity,?_⟩
  intro Ξ inst ν Φ E onto hE σ h ε T hσ hh hs he ht U R ev rep f g
  have ht' := ht₀.trans_le ht
  have heq (k : ℝ) :
      R k f - timePiece U σ h k ε 0 T f = wave U σ h k ε (R k f) T := by
    exact sub_eq_iff_eq_add.mpr
      ((finite_time_full onto hE hσ hh he ev (rep k) f ht'.le).trans (add_comm _ _))
  simp_rw [heq]
  obtain ⟨hi,hbd⟩ := endpoint_full onto hE ev f g hσ hh he hab ht' w hc hd edge rep n
  refine ⟨hi,hbd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))⟩
  have hpow : h^(n+1) ≤ h^M := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hh hs ?_
    push_cast
    linarith
  calc
    _ ≤ J*h^(n+1)/T₀^(n+1) :=
      div_le_div_of_nonneg_left (mul_nonneg hj (by positivity)) (by positivity)
        (pow_le_pow_left₀ ht₀.le ht _)
    _ = K*h^(n+1) := by unfold K; ring
    _ ≤ (K+1)*h^M :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hpow (by positivity) (by positivity)

#print axioms endpoint_full
#print axioms averaged_resolvent

end Helmholtz.Nontrapping.WindowCommutators.Stone
end

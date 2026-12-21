import WindowPacketTail

/-!
Section 4.3. Uniform estimate of the terminal resolvent contribution
after energy averaging against a compactly supported test packet.
First send S to infinity at fixed ε. Only afterwards use the bound
independent of ε. No pointwise limiting absorption is assumed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {σ h ε k Λ : ℝ}
variable {U : ℝ → Op} {Q : Op} {f : Signal} {a b T S : ℝ}

theorem endpoint_difference
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f)
    {R : Op} (rep : Mult Φ (symbol E σ k ε) R)
    (hσ : |σ| = 1) (he : 0 < ε) (T S : ℝ) :
    timePiece U σ h k ε T S f =
      wave U σ h k ε (R f) T - wave U σ h k ε (R f) S := by
  have hc := drive_continuous ev clip hΛ hf k ε
  have ha : timePiece U σ h k ε 0 T f + timePiece U σ h k ε T S f =
      timePiece U σ h k ε 0 S f :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 T) (hc.intervalIntegrable T S)
  have hb := (finite_time hσ he ev clip hΛ rep hf T).symm.trans
    (finite_time hσ he ev clip hΛ rep hf S)
  rw [← ha,add_assoc] at hb
  exact eq_sub_of_add_eq (add_left_cancel hb).symm

theorem wave_le
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    {R : Op} (rep : Mult Φ (symbol E σ k ε) R)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 < ε) (f : Signal) (ht : 0 ≤ T) :
    ‖wave U σ h k ε (R f) T‖ ≤ ε⁻¹*‖f‖ := by
  have hd : Real.exp (-(ε*T/h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg he.le ht) hh.le))
  rw [wave,norm_smul,damp_norm hσ,evolution_norm ev]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans ((R.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (resolvent_norm hσ he rep) (norm_nonneg _)))

theorem wave_at_infinity
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 < ε) (k : ℝ) (v : Signal) :
    Tendsto (wave U σ h k ε v) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => ε*t/h) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro B
    filter_upwards [eventually_ge_atTop (B*h/ε)] with t ht
    exact (le_div_iff₀ hh).mpr ((div_le_iff₀ he).mp ht |>.trans_eq (mul_comm _ _))
  have hd := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [wave,norm_smul,damp_norm hσ,evolution_norm ev]
  simpa only [zero_mul,Function.comp_apply] using! hd.mul_const ‖v‖

theorem energy_endpoint_limit
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f) (g : Signal)
    (hσ : |σ| = 1) (hh : 0 < h) (he : 0 < ε)
    (hab : a ≤ b) (ht : 0 ≤ T)
    {w : ℝ → ℂ} (hw : Continuous w)
    {R : ℝ → Op} (rep : ∀ k, Mult Φ (symbol E σ k ε) (R k)) :
    Tendsto (fun S => ∫ k in Ioc a b, w k * inner ℂ g (timePiece U σ h k ε T S f))
      atTop (𝓝 (∫ k in Ioc a b, w k * inner ℂ g (wave U σ h k ε (R k f) T))) := by
  let J := ‖g‖*(ε⁻¹*‖f‖ + ε⁻¹*‖f‖)
  have hi : IntegrableOn (fun k => ‖w k‖ * J) (Ioc a b) :=
    (hw.intervalIntegrable a b).1.norm.mul_const _
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [eventually_ge_atTop T] with S hs
    exact (weighted_interchange ev clip hΛ hf g hσ hh he.le hab ht hs hw).1.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop T] with S hs
    refine Filter.Eventually.of_forall fun k => ?_
    rw [norm_mul,endpoint_difference ev clip hΛ hf (rep k) hσ he T S]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add (wave_le ev (rep k) hσ hh he f ht)
      (wave_le ev (rep k) hσ hh he f (ht.trans hs)))
  · refine Filter.Eventually.of_forall fun k => ?_
    have hu := wave_at_infinity ev hσ hh he k (R k f)
    have hv := (tendsto_const_nhds (x := wave U σ h k ε (R k f) T)).sub hu
    rw [sub_zero] at hv
    simp_rw [endpoint_difference ev clip hΛ hf (rep k) hσ he]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.inner hv)


theorem resolvent_variation {R : ℝ → Op}
    (rep : ∀ k, Mult Φ (symbol E σ k ε) (R k))
    (hσ : |σ| = 1) (he : 0 < ε) (f : Signal) (k l : ℝ) :
    R k f - R l f = ((k-l:ℝ):ℂ) • R k (R l f) := by
  apply Φ.injective
  rw [map_sub,map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Φ (R k f)) (Φ (R l f)),
    Lp.coeFn_smul ((k-l:ℝ):ℂ) (Φ (R k (R l f))),rep k f,rep l f,rep k (R l f)]
    with x h1 h2 h3 h4 h5
  rw [h1,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h5,h4,symbol,symbol]
  have hn := denominator_ne hσ he (E x) k
  have hn' := denominator_ne hσ he (E x) l
  field_simp [hn,hn']
  unfold pole
  push_cast
  ring

theorem resolvent_continuous {R : ℝ → Op}
    (rep : ∀ k, Mult Φ (symbol E σ k ε) (R k))
    (hσ : |σ| = 1) (he : 0 < ε) (f : Signal) :
    Continuous (fun k => R k f) := by
  let B := ε⁻¹*(ε⁻¹*‖f‖)
  have hb : 0 ≤ B := by unfold B; positivity
  have h : LipschitzWith ⟨B,hb⟩ (fun k => R k f) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro k l
    change dist (R k f) (R l f) ≤ B * dist k l
    rw [dist_eq_norm_sub,resolvent_variation rep hσ he,norm_smul,Complex.norm_real,
      ← dist_eq_norm_sub,mul_comm B]
    refine mul_le_mul_of_nonneg_left ((R k).le_opNorm _ |>.trans ?_) dist_nonneg
    exact mul_le_mul (resolvent_norm hσ he (rep k))
      (((R l).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (resolvent_norm hσ he (rep l)) (norm_nonneg _))) (norm_nonneg _) (by positivity)
  exact h.continuous

theorem endpoint_packet
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ E Λ f) (g : Signal)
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
  have hl := energy_endpoint_limit ev clip hΛ hf g hσ hh he hab ht.le (hc 0) rep
  refine ⟨(hp.intervalIntegrable a b).1,le_of_tendsto hl.norm ?_⟩
  filter_upwards [eventually_ge_atTop T] with S hs
  exact packet_tail ev clip hΛ hf g hσ hh he.le hab ht hs w hc hd edge n

#print axioms endpoint_difference
#print axioms wave_le
#print axioms wave_at_infinity
#print axioms energy_endpoint_limit
#print axioms resolvent_variation
#print axioms resolvent_continuous
#print axioms endpoint_packet

end Helmholtz.Nontrapping.WindowCommutators.Stone
end

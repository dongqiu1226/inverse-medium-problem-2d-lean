import Helmholtz.P1S6InvertRapid

/-! Section 6. The phase transfer at the level of local fields under explicit
Fourier localization of each endpoint separately. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ}

theorem leakage_nonneg (a b κ : ℝ) (f : ℝ → ℂ) : 0 ≤ leakage a b κ f :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem Patch.delta_leakage (hw : Patch w) (hψ : Test ψ) (a b κ q y : ℝ) :
    leakage a b κ (traceX ψ (delta q w) y) ≤
      leakage a b κ (traceX ψ (travel π w) (-y)) + leakage a b κ (traceX ψ w y) := by
  have had := ((hw.delta_patch q).trace_test hψ y).transform_integrable.norm
  have ha := ((hw.travel_patch π).trace_test hψ (-y)).transform_integrable.norm
  have hb := (hw.trace_test hψ y).transform_integrable.norm
  unfold leakage
  rw [← integral_add ha.integrableOn hb.integrableOn]
  refine integral_mono had.integrableOn (ha.integrableOn.add hb.integrableOn) (fun r => ?_)
  simp only [trace_transform,hw.row_delta q _ hψ]
  exact (norm_sub_le _ _).trans (by rw [norm_mul,phase_norm,one_mul])

theorem sample_in_cone {ι : Type*} {k : ι → ℝ} {a b : ℝ} (p : Samples k a b) :
    2*π*p.1.2 ∈ Icc (a*k p.1.1) (b*k p.1.1) := by
  have hp : 0 < 2*π := by positivity
  have h := p.2
  rw [band,mem_Icc,div_le_iff₀ hp,le_div_iff₀ hp] at h
  rwa [mem_Icc,mul_comm (2*π)]

theorem positive_half {ι : Type*} {k B C D x y : ι → ℝ} {d : ℕ}
    {v : ι → ℝ × ℝ → ℂ} {a b s : ℝ}
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hx : ∀ i, ψ (x i) = 1)
    (hy : ∀ i, χ (y i) = 1) (hy' : ∀ i, χ (-(y i)) = 1)
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (v i))
    (hr : ∀ i, OnStrip ψ χ (helm (angular (k i)) (v i)) (B i))
    (hw' : ∀ i, OnStrip ψ χ (v i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (v i)) (D i))
    (h₀ : Rapid k (fun i => leakage a b (k i) (traceX ψ (v i) (y i))))
    (h₁ : Rapid k (fun i => leakage a b (k i) (traceX ψ (travel π (v i)) (-(y i))))) :
    Rapid k (fun i => ‖v i (x i+π,-y i) - phase (angular (k i))*v i (x i,y i)‖) := by
  let p : Samples k a b → ι := fun z => z.1.1
  have hg := positive_strip (w:=fun z => v (p z)) (ξ:=fun z => 2*π*z.1.2)
    (y:=fun z => y (p z)) h (fun z => hk _) (fun z => hs _) (fun z => ha _)
    sample_in_cone (fun z => hy _) (fun z => hy' _) (hp.reindex p) (hc.reindex p)
    (hd.reindex p) hψ hχ (fun z => hw _) (fun z => hr _) (fun z => hw' _) (fun z => ht _)
  have hl := (h₁.add h₀).mono hk (fun _ => leakage_nonneg _ _ _ _)
    (fun i => (hw i).delta_leakage hψ a b (k i) (angular (k i)) (y i))
  have hv := invert_rapid x hk h.ab (fun i => ((hw i).delta_patch _).trace_test hψ (y i)) hl
    (by simp_rw [trace_transform]; exact hg)
  simpa only [traceX,hx,one_mul,delta,flipY,travel] using hv

#print axioms leakage_nonneg
#print axioms Patch.delta_leakage
#print axioms sample_in_cone
#print axioms positive_half
end Helmholtz.Instability.P1Strip

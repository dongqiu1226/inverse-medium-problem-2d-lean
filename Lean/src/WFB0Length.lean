import WFB0Comparison

/- Local minimization on the actual closed disk. Strict regularization
of optical arclength works even when a competitor has stationary arcs. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set MeasureTheory Metric Helmholtz.Concentration.Virial

variable {m : Plane → ℝ} {X P γ : ℝ → Plane} {d : ℝ}

theorem AffineArc.compare (h : AffineArc m X P d) (hm : FlatOnDisk m)
    (hγ : path (X 0) (X 1) γ) :
    d ≤ ∫ t in (0:ℝ)..1, cost m γ t := by
  let l := cost m γ
  have hl : ContinuousOn l seg :=
    (hm.cont.comp hγ.1.continuousOn hγ.2.2.2).sqrt.mul hγ.velocity_cont.norm
  by_contra! hbad
  let ε := (d - (∫ t in (0:ℝ)..1, l t))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
  let s := Virial.normalized l ε
  let L := (∫ t in (0:ℝ)..1, l t)+ε
  obtain ⟨hL,hc,h₀,h₁,hmap,hd⟩ := normalized_speed hl
    (fun t _ => cost_nonnegative m γ t) hε
  have hq (t : ℝ) : 0 < (l t+ε)/L :=
    div_pos (add_pos_of_nonneg_of_pos (cost_nonnegative m γ t) hε) hL
  have hmono : StrictMonoOn s seg := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hq t
  have hs₀ : s 0 = 0 := h₀
  have hs₁ : s 1 = 1 := h₁
  have hf : ContinuousOn (surplus X P γ s d L) seg := by
    have hb := hγ.1.continuousOn.sub (h.curve.1.continuousOn.comp hc.continuousOn hmap)
    exact (continuousOn_const.mul hc.continuousOn).sub
      ((continuousOn_const.mul ((h.momentum.comp hc.continuousOn hmap).inner hb)).sub
        ((hc.continuousOn.mul (hb.inner hb)).div_const 16))
  have he := interval_increase hf (by
    intro t ht
    have ht' : t ∈ seg := Ioo_subset_Icc_self ht
    have hu : s t ∈ Ioo (0:ℝ) 1 := by
      exact ⟨hs₀.symm.trans_lt (hmono (left_mem_Icc.mpr zero_le_one) ht' ht.1),
        (hmono ht' (right_mem_Icc.mpr zero_le_one) ht.2).trans_eq hs₁⟩
    refine surplus_step hm h hγ ht hu (hq t) (hd t ht') ?_
    have hp : 0 < L := hL
    rw [show L * ((l t+ε)/L) = l t+ε by field_simp]
    exact le_add_of_nonneg_right hε.le)
  simp only [surplus,hs₀,hs₁,hγ.2.1,hγ.2.2.1,sub_self,inner_zero_right,
    mul_zero,mul_one] at he
  have hg : d ≤ L := le_of_sq_le_sq (by linarith only [he]) hL.le
  change (∫ t in (0:ℝ)..1, l t) < d at hbad
  unfold L ε at hg
  linarith

theorem AffineArc.minimum (h : AffineArc m X P d) (hm : FlatOnDisk m) (hd : 0 ≤ d) :
    d = sInf (values m (X 0) (X 1)) := by
  have he : (∫ t in (0:ℝ)..1, cost m X t) = d := by
    calc
      _ = ∫ _t in (0:ℝ)..1, d := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hn : 0 ≤ m (X t) := by linarith [hm.lower _ (h.curve.2.2.2 ht)]
        apply (sq_eq_sq₀ (cost_nonnegative m X t) hd).mp
        rw [cost,mul_pow,Real.sq_sqrt hn,← h.energy t ht]
      _ = d := by simp
  have hmemb := h.curve.member m
  rw [he] at hmemb
  refine le_antisymm (le_csInf ⟨d,hmemb⟩ ?_) (csInf_le (values_lower _ _ _) hmemb)
  rintro _ ⟨γ,hc,h₀,h₁,hk,rfl⟩
  exact h.compare hm ⟨hc,h₀,h₁,hk⟩

#print axioms AffineArc.compare
#print axioms AffineArc.minimum
end Helmholtz.Concentration.BTwo.Ge
end




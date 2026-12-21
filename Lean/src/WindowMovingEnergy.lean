import WindowAveraging

/-!
Section 4.3. The symbol cutoff in the energy variable is allowed
to vary with h. Quantitative loss per derivative is δ<1. The fixed
loss ρ is arbitrary. No pointwise spectral estimate is concluded.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology ContDiff

def energyDerivative (w : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => w
  | n+1 => deriv (energyDerivative w n)

theorem energy_smooth {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (n : ℕ) :
    ContDiff ℝ ∞ (energyDerivative w n) := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    change ContDiff ℝ ∞ (deriv (energyDerivative w n))
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem energy_differentiates {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (energyDerivative w n) (energyDerivative w (n+1) x) x := by
  change HasDerivAt (energyDerivative w n) (deriv (energyDerivative w n) x) x
  exact ((energy_smooth hw n).differentiable (by simp) x).hasDerivAt

theorem energy_vanishes (w : ℝ → ℂ) (n : ℕ) :
    ∀ x ∉ tsupport w, energyDerivative w n x = 0 := by
  induction n with
  | zero =>
    intro x hx
    change w x = 0
    by_contra h
    exact hx (subset_closure h)
  | succ n ih =>
    intro x hx
    have ho : IsOpen (tsupport w)ᶜ := isClosed_closure.isOpen_compl
    have he : energyDerivative w n =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact ih y hy
    exact ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq he).deriv

theorem packet_exponent {δ ρ M : ℝ} (hδ : δ < 1) :
    ∃ n : ℕ, M ≤ (n:ℝ)+1 - (δ*((n:ℝ)+2)+ρ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((M-1+2*δ+ρ)/(1-δ))
  have hh := (div_lt_iff₀ (sub_pos.mpr hδ)).mp hn
  exact ⟨n,by linarith only [hh]⟩

theorem packet_scale_loss {h B J M δ ρ T T₀ : ℝ} {n : ℕ}
    (hh : 0 < h) (hs : h ≤ 1) (ht₀ : 0 < T₀) (ht : T₀ ≤ T)
    (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hn : M ≤ (n:ℝ)+1 - (δ*((n:ℝ)+2)+ρ))
    (hbd : J ≤ B*h^(-(δ*((n:ℝ)+2)+ρ))) :
    J*h^(n+1)/T^(n+1) ≤ (B/T₀^(n+1))*h^M := by
  let A := δ*((n:ℝ)+2)+ρ
  calc
    _ ≤ J*h^(n+1)/T₀^(n+1) :=
      div_le_div_of_nonneg_left (mul_nonneg hj (by positivity)) (by positivity)
        (pow_le_pow_left₀ ht₀.le ht _)
    _ ≤ (B*h^(-A))*h^(n+1)/T₀^(n+1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbd (by positivity)) (by positivity)
    _ = (B/T₀^(n+1))*h^((n:ℝ)+1-A) := by
      rw [Real.rpow_sub hh,Real.rpow_add hh,Real.rpow_natCast,Real.rpow_one,
        Real.rpow_neg hh.le,pow_succ h n]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hs hn) (by positivity)


/-- The frequency width may shrink with h. The cutoff family and
all of its quantitative derivatives are fixed before choosing M.
Uniformity is over the whole index set and all spectral models. -/
theorem moving_energy.{u,v} {ι : Type v} {a b T₀ δ ρ : ℝ}
    (ht₀ : 0 < T₀) (hab : a ≤ b) (hδ : δ < 1)
    (w : ι → ℝ → ℝ → ℂ)
    (smooth : ∀ i h, 0 < h → h ≤ 1 → ContDiff ℝ ∞ (w i h))
    (supp : ∀ i h, 0 < h → h ≤ 1 → tsupport (w i h) ⊆ Ioo a b)
    (bd : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ i h, 0 < h → h ≤ 1 →
        (∫ k in Ioc a b, ‖energyDerivative (w i h) j k‖) ≤
          B*h^(-(δ*(j:ℝ)+ρ))) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ i : ι,
      ∀ {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ},
      ∀ (Φ : Coordinates ν) (E : Ξ → ℝ), Function.Surjective Φ → Measurable E →
      ∀ σ h ε T : ℝ, |σ| = 1 → 0 < h → h ≤ 1 → 0 < ε → T₀ ≤ T →
      ∀ (U R : ℝ → Op),
        (∀ t, Mult Φ (phase E (σ*t) h) (U t)) →
        (∀ k, Mult Φ (symbol E σ k ε) (R k)) →
      ∀ f g : Signal,
        IntegrableOn (fun k => w i h k * inner ℂ g
          (R k f - timePiece U σ h k ε 0 T f)) (Ioc a b) ∧
        ‖∫ k in Ioc a b, w i h k * inner ℂ g
          (R k f - timePiece U σ h k ε 0 T f)‖ ≤ C*h^M*‖f‖*‖g‖ := by
  intro M hM
  obtain ⟨n,hn⟩ := packet_exponent (ρ := ρ) (M := M) hδ
  obtain ⟨B,hB,hbound⟩ := bd (n+2)
  refine ⟨B/T₀^(n+1),by positivity,?_⟩
  intro i Ξ inst ν Φ E onto hE σ h ε T hσ hh hs he ht U R ev rep f g
  have hsm := smooth i h hh hs
  have hsup := supp i h hh hs
  have hc (j : ℕ) := (energy_smooth hsm j).continuous
  have hd (j : ℕ) (x : ℝ) (_ : x ∈ Icc a b) := energy_differentiates hsm j x
  have edge (j : ℕ) :
      energyDerivative (w i h) j a = 0 ∧ energyDerivative (w i h) j b = 0 := by
    exact ⟨energy_vanishes _ j _ (fun hx => (lt_irrefl a) (hsup hx).1),
      energy_vanishes _ j _ (fun hx => (lt_irrefl b) (hsup hx).2)⟩
  have ht' := ht₀.trans_le ht
  have heq (k : ℝ) :
      R k f - timePiece U σ h k ε 0 T f = wave U σ h k ε (R k f) T := by
    exact sub_eq_iff_eq_add.mpr
      ((finite_time_full onto hE hσ hh he ev (rep k) f ht'.le).trans (add_comm _ _))
  simp_rw [heq]
  obtain ⟨hi,hbd⟩ := endpoint_full onto hE ev f g hσ hh he hab ht' (energyDerivative (w i h)) hc hd edge rep n
  refine ⟨hi,hbd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))⟩
  apply packet_scale_loss hh hs ht₀ ht (integral_nonneg fun _ => norm_nonneg _) hB.le hn
  have hb := hbound i h hh hs
  push_cast at hb
  exact hb

#print axioms energy_smooth
#print axioms energy_differentiates
#print axioms energy_vanishes
#print axioms packet_exponent
#print axioms packet_scale_loss
#print axioms moving_energy

end Helmholtz.Nontrapping.WindowCommutators.Stone
end

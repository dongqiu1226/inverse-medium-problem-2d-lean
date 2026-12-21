import CnBalance

/-!
Appendix A, lines 2765–2800. Inverse curvature is bounded on the whole regular strip. The constants are independent of the endpoint L and of the smoothing parameter r≥1.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet

variable {m : Fn} {R L V t : ℝ} {P : ℝ → ℝ} {X : Family}
variable {a k K : Scalar} {n : ℕ}

variable {A r : ℝ}

theorem scaled_at {x : ℝ} (h : 1 ≤ x) (n : ℕ) : ((x⁻¹)^n)^2 ≤ 1 := by
  have hp := zero_lt_one.trans_le h
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))

theorem sample_twice (V : ℝ) (P : ℝ → ℝ) (k : Scalar) (n : ℕ) (t : ℝ) :
    sample (width P) (invCurv V k) (2*n) t =
      mass (width P t) (fun u ↦ (zeta V k n t u)^2) := by
  simp only [sample,panel,zeta,mass,Nat.mul_comm 2 n,pow_mul]

theorem sample_gain (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hv : 0 < V) (hk : ∀ s ∈ Icc 0 L, ∀ u, 0 < k s u)
    (ht : t ∈ Ioo 0 L) (ha : ∃ u ∈ Icc (0:ℝ) 1, 1 ≤ V*k t u)
    (hG : mass (width P t) (K t) ≤ A*r^6) :
    ∃ b D : ℝ, HasDerivAt (sample (width P) (invCurv V k) n) b t ∧ 0 ≤ D ∧
      b+D ≤ reaction A r n*(1+sample (width P) (invCurv V k) n t) ∧
      sample (width P) (invCurv V k) (2*n) t ≤
        sample (width P) (invCurv V k) n t * (1+sample (width P) (invCurv V k) n t+D) := by
  have hi : t ∈ Ioc 0 L := ⟨ht.1,ht.2.le⟩
  obtain ⟨_,hx,_⟩ := g.charts t hi 0
  have hw := hx.here.wp
  have hp := hk t (Ioo_subset_Icc_self ht)
  obtain ⟨hz,hb,hd⟩ := power_slice g hv hp hi n
  have he : ∃ u ∈ Icc (0:ℝ) 1, (zeta V k n t u)^2 ≤ 1 := by
    obtain ⟨u,hu,h₁⟩ := ha
    exact ⟨u,hu,scaled_at h₁ n⟩
  have hK : Continuous (K t) := g.ambient.comp (continuous_const.prodMk continuous_id)
  refine ⟨_,_,sample_derivative g e hv hk ht n,diss_nn hw (U (zeta V k n) t),?_,?_⟩
  · have hu := (integrated_flux g e hv hk ht n).trans
      (potential_bound hw hA hr hn hz hb hd he hK hG)
    change averageU (panelT V (width P) k n) t +
      diss (width P t) (U (zeta V k n) t) ≤
      reaction A r n * (1+mass (width P t) (zeta V k n t))
    linarith only [hu]
  · rw [sample_twice]
    exact fourth_moment hw hz hb hd he

theorem initial_sample (g : AngleStrip m R P X L a k K)
    (hc : Coefficient m A) (hf : flatOutside m R) (hR : 0 < R)
    (hV : R ≤ V) (hw : 0 < width P 0) (n : ℕ) :
    sample (width P) (invCurv V k) n 0 ≤ width P 0 := by
  have he : sample (width P) (invCurv V k) n 0 =
      ∫ _u in (0:ℝ)..1, width P 0 * (((V*(1/R))⁻¹)^n)^2 := by
    unfold sample
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro u hu
    rw [panel,invCurv,g.initial u hu,curvature_initial hc hf hR u]
  rw [he,intervalIntegral.integral_const,sub_zero,one_smul]
  exact mul_le_of_le_one_right hw.le (scaled_at
    (by rw [← mul_div_assoc,mul_one,le_div_iff₀ hR,one_mul]; exact hV) n)

theorem curvature_lower {D : ℝ} (g : AngleStrip m R P X L a k K) (e : Extra P a k L)
    (hc : Coefficient m D) (hf : flatOutside m R) (hR : 0 < R)
    (hw : ∀ s ∈ Icc 0 L, 0 < width P s) (h₀ : width P 0 ≤ A)
    (hA : 1 ≤ A) (hr : 1 ≤ r) (hL : 0 < L) (ht : L ≤ A)
    (hV : R ≤ V) (ha : ∀ s ∈ Ioo 0 L, ∃ u ∈ Icc (0:ℝ) 1, 1 ≤ V*k s u)
    (hG : ∀ s ∈ Ioo 0 L, mass (width P s) (K s) ≤ A*r^6) (u : ℝ) :
    1/(V*ceiling A r) ≤ k L u := by
  have hv := hR.trans_le hV
  have hk := fun s (hs : s ∈ Icc 0 L) y ↦ strip_positive g hc hf hR hs y
  let I := sample (width P) (invCurv V k)
  have hi (n : ℕ) (_ : 1 ≤ n) : ContinuousOn (I n) (Icc 0 L) :=
    sample_cont g e hv hk hL.le n
  have hn (n : ℕ) (_ : 1 ≤ n) (s : ℝ) (hs : s ∈ Icc 0 L) : 0 ≤ I n s :=
    sample_nn (hw s hs) _ _
  have hb (n : ℕ) (_ : 1 ≤ n) : I n 0 ≤ A :=
    (initial_sample g hc hf hR hV (hw 0 ⟨le_rfl,hL.le⟩) n).trans h₀
  have he := iterative_bound hA hr ht hL.le hi hn hb
    (fun n h s hs ↦ sample_gain g e hA hr h hv hk hs (ha s hs) (hG s hs))
  have hq := zero_lt_one.trans_le (ceiling_ge A r)
  have hℓ : L ∈ Icc 0 L := ⟨hL.le,le_rfl⟩
  apply periodic_lower (g.periodic _ hℓ) _ u
  intro y hy
  have h₁ := point_bound hL hq e.widthCont hw (inv_cont g hv hk) hi he hℓ hy
  have h₂ : invCurv V k L y ≤ ceiling A r := by nlinarith [ceiling_ge A r]
  have hp := hk _ hℓ y
  rw [invCurv,← one_div,div_le_iff₀ (by positivity : 0 < V*k L y)] at h₂
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₂]

#print axioms scaled_at
#print axioms sample_twice
#print axioms sample_gain
#print axioms initial_sample
#print axioms curvature_lower

end Helmholtz.Concentration.Shortening.Rounding.Moser
end

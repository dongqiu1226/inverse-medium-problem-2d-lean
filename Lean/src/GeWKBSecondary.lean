import GeWKBAverage

/-!
Lemma 5.2, lines 1507–1514. Classification C.
C¹ of the transported correction and C³ of the principal amplitude
under the actual chart regularity and no-conjugate-points conditions.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {j : Polar} {r s θ : ℝ}

theorem average_exact (F : Polar) (r s θ : ℝ) :
    averaging (sampled F r) (s,θ) = ∫ t in r..s, F t θ := by
  change (∫ t in Ioc (0:ℝ) 1, (s-r)*F (r+(s-r)*t) θ) = _
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul]
  by_cases h : s-r = 0
  · rw [h,zero_mul,sub_eq_zero.mp h,intervalIntegral.integral_same]
  · rw [intervalIntegral.integral_comp_mul_left (fun u ↦ F (r+u) θ) h,
      intervalIntegral.integral_comp_add_left (fun t ↦ F t θ) r,mul_zero,mul_one,add_zero,
      show r+(s-r) = s by ring,smul_eq_mul,mul_inv_cancel_left₀ h]

theorem Safe.secondary_amp (hrs : r ≤ s) (h : ∀ u ∈ Icc r s, Safe j u θ) :
    ChartC 1 (secondary j r) s θ := by
  have ha := (h s ⟨hrs,le_rfl⟩).1.principal_raw (h s ⟨hrs,le_rfl⟩).2
  have hb := smooth_average (Safe.segment hrs h)
  have he : Function.uncurry (secondary j r) = fun p : Coordinates ↦
      -factor*(Function.uncurry (leading j) p *
        (seed r+averaging (sampled (forcing j) r) p)) := by
    funext p
    rcases p with ⟨u,v⟩
    rw [average_exact]
    rfl
  unfold ChartC
  rw [he]
  filter_upwards [ha.lower (d := 1) (by decide),hb] with p hp hq
  exact contDiffAt_const.mul (hp.mul (contDiffAt_const.add hq))

variable {n : ScalarField} {X : ChartMap} {y : Plane} {T : ℝ}

theorem Fan.regular (h : Fan n X y T) (hn : FlatOutside n)
    (hr : r ∈ Ioc (0:ℝ) s) (hs : s < T) (hd : 1+r < ‖y‖)
    (hf : ∀ t ∈ Icc r s, angular X t θ ≠ 0)
    (hX : ∀ t ∈ Icc r s, ChartC 4 X t θ)
    (hN : ∀ t ∈ Icc r s, NearC 3 n (X t θ)) :
    let j := angularDensity n X
    ChartC 3 (principal j) s θ ∧ ChartC 1 (secondary j r) s θ ∧ InitialForcing j r s θ := by
  have hp (t : ℝ) (ht : t ∈ Icc r s) : Safe (angularDensity n X) t θ :=
    ⟨(hX _ ht).density (hN _ ht),h.positive hn ⟨hr.1,ht.1⟩ (ht.2.trans_lt hs) hd
      (fun u hu ↦ hf u (Icc_subset_Icc le_rfl ht.2 hu))⟩
  have hj := hp s ⟨hr.2,le_rfl⟩
  exact ⟨hj.1.principal_amp hj.2,Safe.secondary_amp hr.2 hp,Safe.initial hr.2 hp⟩

#print axioms average_exact
#print axioms Safe.secondary_amp
#print axioms Fan.regular
end Helmholtz.Paper.WKB
end

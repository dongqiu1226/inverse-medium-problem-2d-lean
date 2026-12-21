import NextA1FlatWeight

/-! The local derivative tests in §3 and §4 agree, including the
choice of zero extensions. Only a null circle is discarded. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Paper.SmoothRows

variable {r R h : ℝ} {u v : Signal} {i : Fin 2} {a b : Plane → ℂ}

theorem derivative_iff : weakFirst R u v i ↔ WeakPartial R i u v := by
  rw [partial_iff]
  constructor
  · intro hw φ hφ
    rw [(hφ.gradient i).eval,hφ.test.eval,← eq_neg_iff_add_eq_zero]
    exact hw φ hφ
  intro hw φ hφ
  have ht : Here R φ := hφ
  have he := hw φ ht
  rw [(ht.gradient i).eval,ht.test.eval] at he
  exact eq_neg_of_add_eq_zero_left he

theorem trim_zero (r : ℝ) (u : Signal) : vanishesOutside r (trim r u) := by
  filter_upwards [trim_ae r u] with x hx he
  rw [hx,indicator_of_notMem (show x ∉ ball r from fun h => he.not_gt (mem_ball.mp h))]

theorem trim_agrees (hu : agreesOn a u R) (hr : r ≤ R) :
    agreesOn a (trim r u) r := by
  have hnull : ∀ᵐ x : Plane, x ∉ Metric.sphere (0:Plane) r := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Plane) r
  filter_upwards [hu,trim_ae r u,hnull] with x hx hz hn hh
  have hs : ‖x‖ < r := lt_of_le_of_ne hh (fun he => hn
    (Metric.mem_sphere.mpr (by rwa [dist_zero_right])))
  rw [hz,indicator_of_mem (mem_ball.mpr hs),hx (hh.trans hr)]

theorem restrict_derivative (hx : WeakPartial R i u v) (hr : r ≤ R) :
    weakFirst r (trim r u) (trim r v) i := by
  have hy : WeakPartial r i u v := by
    intro φ hφ
    exact hx φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (Metric.ball_subset_ball hr)⟩
  exact derivative_iff.mpr ((hy.change (trim_same r u)).trimmed)

theorem trim_bound {D : Signal} (he : SameDisk r v D) :
    ‖trim r v‖ ≤ ‖D‖ := by
  rw [trim_eq_iff.mpr he]
  exact trim_norm _ _

theorem graph_unit (hh : 0 < h) (ha : agreesOn a u R) (hb : agreesOn b v R)
    (hl : lapGraph h a b) :
    InGraph R u (((h:ℂ)^2)⁻¹ • v : Signal) := by
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have he : InGraph R a (fun x => ((h:ℂ)^2)⁻¹*b x) := by
    intro φ hφ
    have hw := hl φ hφ.1 hφ.2.1
    have hz : zeroTest (fun x => a x * (-((h:ℂ)^2)*Helmholtz.Concentration.LocalResolvent.lap φ x) -
        b x * φ x) := hw
    apply (hz.scale (((h:ℂ)^2)⁻¹)).change
    filter_upwards with x
    field_simp
    <;> ring
  apply he.change
  · filter_upwards [ha] with x hx ht
    exact (hx ht.le).symm
  filter_upwards [hb,Lp.coeFn_smul (((h:ℂ)^2)⁻¹) v] with x hx hy ht
  rw [hy,Pi.smul_apply,smul_eq_mul,hx ht.le]

end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end

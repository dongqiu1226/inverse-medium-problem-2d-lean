import NextA2Cohort
import Helmholtz.P1S4Reference

/-! Uniformity of the physical band estimate. In the contradiction
argument the sampling function is defined at every positive scale.
It interpolates a strictly decreasing bad sequence and converges to
the selected limit in C¹. No regularity in the scale is needed. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Paper.SmoothFamily (full_near)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Data (Medium)
open scoped Topology

theorem interpolating_index {s : ℕ → ℝ} (hs : StrictAnti s) (hp : ∀ i, 0 < s i) :
    ∃ j : ℝ → ℕ, Tendsto j (𝓝[>] (0:ℝ)) atTop ∧ ∀ i, j (s i) = i := by
  classical
  let j := fun h : ℝ => if z : ∃ i, s i = h then z.choose else ⌊h⁻¹⌋₊
  refine ⟨j,tendsto_atTop.2 ?_,?_⟩
  · intro i
    have hi : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] (0:ℝ)) atTop := tendsto_inv_nhdsGT_zero
    filter_upwards [hi.eventually (eventually_ge_atTop (i:ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hp i))] with h hh ht
    unfold j
    split
    · rename_i hz
      exact le_of_not_gt fun ha => by
        have h' := hs ha
        rw [hz.choose_spec] at h'
        exact (not_lt.mpr h'.le) ht
    exact Nat.le_floor hh
  intro i
  have hx : ∃ k, s k = s i := ⟨i,rfl⟩
  rw [show j (s i) = hx.choose by simp only [j,dif_pos hx]]
  exact hs.injective hx.choose_spec

theorem bad_scales {I : Type} (Q : I → ℝ → ℝ → Prop)
    (hbad : ¬ ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → ∀ i : I, Q i h C) :
    ∃ (s : ℕ → ℝ) (v : ℕ → I) (B : ℕ → ℝ), StrictAnti s ∧
      (∀ i, 0 < s i) ∧ Tendsto s atTop (𝓝[>] (0:ℝ)) ∧
      ∀ i : ℕ, (i:ℝ) ≤ B i ∧ ¬ Q (v i) (s i) (B i) := by
  classical
  let P := Ioi (0:ℝ)
  have step (n : ℕ) (t : P) : ∃ h : P, (h:ℝ) < t.val ∧
      (h:ℝ) < 1/((n:ℝ)+1) ∧ ∃ (C : ℝ) (i : I), (n:ℝ) ≤ C ∧ ¬ Q i h C := by
    by_contra! h
    apply hbad
    refine ⟨n,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds t.property),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
        (show 0 < 1/((n:ℝ)+1) by positivity))] with x hx ht hs C hC i
    exact h ⟨x,hx⟩ ht hs C i hC
  choose f hs using step
  choose C i hi using fun n t => (hs n t).2.2
  let t : ℕ → P := Nat.rec (motive:=fun _ => ↥P) ⟨1,by change (0:ℝ) < 1; norm_num⟩ f
  let s := fun n => (t (n+1)).val
  refine ⟨s,fun n => i n (t n),fun n => C n (t n),
    strictAnti_nat_of_succ_lt (fun n => (hs (n+1) (t (n+1))).1),
    fun n => (t (n+1)).property,?_,fun n => hi n (t n)⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (t (n+1)).property.le)
    (fun n => (hs n (t n)).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (t (n+1)).property⟩

variable {S : Set Medium} {G : Set Coeff} {a D A : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

def movingAt (μ : Measure Plane) (σ : ℝ → S) (h : ℝ) :=
  smoothAt μ (σ h).val.n h

theorem Cohort.approach (H : Cohort S G a D A) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    {w : Coeff} (hw : w ∈ G) {σ : ℝ → S}
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (σ h).val.n w ε) :
    Approaches (movingAt μ σ) w := by
  intro K _ ε he
  have he' : 0 < ε/5 := by positivity
  obtain ⟨t,ht,hb⟩ := H.uniform hμ he'
  filter_upwards [hs _ he',self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with h hn hh hu x _
  have hclose := close_triangle (hb h hh (show h < t from hu).le _
    (H.incl (σ h).property)) hn
  unfold movingAt
  linarith [(hclose x).1,(hclose x).2]

theorem Cohort.uniform_sample (H : Cohort S G a D A) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (Q : S → ℝ → ℝ → Prop)
    (hq : ∀ σ : ℝ → S, ∀ w ∈ G, Approaches (movingAt μ σ) w →
      ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → Q (σ h) h C) :
    ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → ∀ i : S, Q i h C := by
  classical
  by_contra hbad
  obtain ⟨s,v,B,ha,hp,hs,hv⟩ := bad_scales Q hbad
  obtain ⟨φ,hφ,w,hw,ht⟩ := H.compact (fun n => (v n).val.n)
    (fun n => H.incl (v n).property)
  obtain ⟨j,hj,he⟩ := interpolating_index (s:=fun n => s (φ n)) (fun _ _ hij => ha (hφ hij)) (fun n => hp (φ n))
  let σ := fun h => v (φ (j h))
  have hc : Approaches (movingAt μ σ) w := by
    apply H.approach hμ hw
    intro ε hε
    filter_upwards [hj.eventually (ht ε hε)] with h hh x
    have hx := full_near hε (H.exterior _ (H.incl (σ h).property)) (H.exterior _ hw) hh x
    rw [Real.dist_eq,dist_eq_norm] at hx
    exact hx
  obtain ⟨c,hc'⟩ := hq σ w hw hc
  obtain ⟨N,hN⟩ := exists_nat_gt c
  obtain ⟨i,hi,hg⟩ := ((eventually_ge_atTop N).and
    ((hs.comp hφ.tendsto_atTop).eventually hc')).exists
  have hC : c ≤ B (φ i) :=
    hN.le.trans ((Nat.cast_le.mpr (hi.trans (hφ.id_le i))).trans (hv (φ i)).1)
  have heq : σ (s (φ i)) = v (φ i) := by
    unfold σ
    rw [show j (s (φ i)) = i from he i]
  exact (hv (φ i)).2 (by simpa only [Function.comp_apply,heq] using hg _ hC)

end Helmholtz.Nontrapping.ShellGain.Arc
end

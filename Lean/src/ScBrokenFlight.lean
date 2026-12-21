import ScReferenceMeeting

/-!
Lemmas 4.7–4.8, lines 1189–1194 and 1228–1230.
The second leg starts at a perturbed end of the first leg.
All three coefficients and all three times may vary.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


abbrev Phase := Plane × Plane
abbrev Flight := Phase × ℝ × ℝ × ℝ

/-- q = (z,u,s,v). Left ends near Φ^s Φ^u z, right near Φ^v z.
Each of the three individual propagations uses its own actual ray. -/
def broken (m : Fn) (d : ℝ) (q : Flight) (L R : Phase) : Prop :=
  ∃ (a b c : Fn) (x y w : Ray),
    C1Close a m d ∧ C1Close b m d ∧ C1Close c m d ∧
    ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 1 c ∧
    actual a x ∧ actual b y ∧ actual c w ∧
    dist (x 0) q.1 ≤ d ∧ dist (y 0) q.1 ≤ d ∧
    dist (w 0) (x q.2.1) ≤ d ∧
    dist L (w q.2.2.1) ≤ d ∧ dist R (y q.2.2.2) ≤ d

variable {m : Fn} {d : ℕ → ℝ} {a : ℕ → Fn}

theorem variable_coefficient (hd : Tendsto d atTop (𝓝 0))
    (hc : ∀ n, C1Close (a n) m (d n)) : convergesC1 a m := by
  intro e he
  filter_upwards [hd.eventually (Iio_mem_nhds he)] with n hn
  intro x
  exact ⟨(hc n x).1.trans (le_of_lt hn),(hc n x).2.trans (le_of_lt hn)⟩

theorem small_move {V : Type*} [MetricSpace V] {x y : ℕ → V} {z : V}
    (hd : Tendsto d atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 z))
    (hy : ∀ n, dist (y n) (x n) ≤ d n) : Tendsto y atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hp := half_pos he
  filter_upwards [hd.eventually (Iio_mem_nhds hp),Metric.tendsto_nhds.mp hx _ hp]
    with n hn hn'
  exact (dist_triangle _ (x n) _).trans_lt
    ((add_lt_add ((hy n).trans_lt hn) hn').trans_eq (add_halves _))

theorem flight_limit (hf : CompleteFlow m) (hd : Tendsto d atTop (𝓝 0))
    (hc : ∀ n, C1Close (a n) m (d n)) (ha : ∀ n, ContDiff ℝ 1 (a n))
    {x : ℕ → Ray} {z : Ray} (hx : ∀ n, actual (a n) (x n)) (hz : actual m z)
    (hi : Tendsto (fun n ↦ x n 0) atTop (𝓝 (z 0)))
    {t : ℕ → ℝ} {u : ℝ} (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun n ↦ x n (t n)) atTop (𝓝 (z u)) := by
  have h := hf.2.2 z hz a (variable_coefficient hd hc) ha x hx hi
  have ht' : ∀ᶠ n in atTop, |t n| < |u|+1 :=
    ht.abs.eventually (Iio_mem_nhds (lt_add_one _))
  have hu : Tendsto (fun n ↦ z (t n)) atTop (𝓝 (z u)) :=
    ((actual_continuous hz).tendsto u).comp ht
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hp : 0 < |u|+1 := by positivity
  filter_upwards [ht',h _ hp.le _ (half_pos he),Metric.tendsto_nhds.mp hu _ (half_pos he)]
    with n hn hn' hn''
  apply (dist_triangle _ (z (t n)) _).trans_lt
  rw [dist_eq_norm]
  exact (add_lt_add_of_le_of_lt (hn' _ hn.le) hn'').trans_eq (add_halves _)


theorem meeting_limit (hf : CompleteFlow m) (hd : Tendsto d atTop (𝓝 0))
    {q : ℕ → Flight} {Q : Flight} (hq : Tendsto q atTop (𝓝 Q))
    {L R : ℕ → Phase} (hb : ∀ n, broken m (d n) (q n) (L n) (R n)) :
    ∃ z : Ray, actual m z ∧ z 0 = Q.1 ∧
      Tendsto L atTop (𝓝 (z (Q.2.1 + Q.2.2.1))) ∧
      Tendsto R atTop (𝓝 (z Q.2.2.2)) := by
  obtain ⟨z,hz,hz'⟩ := hf.1 Q.1.1 Q.1.2
  unfold broken at hb
  choose a b c x y w ha hbNear hc hda hdb hdc hx hy hw hix hiy hiw hl hr using hb
  have hq' : Tendsto (fun n ↦ (q n).1) atTop (𝓝 (z 0)) := by
    rw [hz]
    exact hq.fst_nhds
  have hx' := flight_limit hf hd ha hda hx hz' (small_move hd hq' hix) hq.snd_nhds.fst_nhds
  have hy' := flight_limit hf hd hbNear hdb hy hz' (small_move hd hq' hiy) hq.snd_nhds.snd_nhds.snd_nhds
  let v := fun t ↦ z (Q.2.1+t)
  have hv : actual m v := shift_solution hz' _
  have h0 : Tendsto (fun n ↦ w n 0) atTop (𝓝 (v 0)) := by
    simp only [v,add_zero]
    exact small_move hd hx' hiw
  have hw' := flight_limit hf hd hc hdc hw hv h0 hq.snd_nhds.snd_nhds.fst_nhds
  exact ⟨z,hz',hz,small_move hd hw' hl,small_move hd hy' hr⟩

/-- Strict reference tests on a compact set have a common lower
bound for all nearby media, endpoint boxes, and middle defects.
The argument also works when the exact meeting set is empty. -/
theorem robust_test (hf : CompleteFlow m) {K : Set Flight} (hk : IsCompact K)
    (F : (Flight × Phase × Phase) → ℝ) (hc : Continuous F)
    (hpos : ∀ Q ∈ K, ∀ z : Ray, actual m z → z 0 = Q.1 →
      0 < F (Q,z (Q.2.1+Q.2.2.1),z Q.2.2.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q ∈ K, ∀ L R, broken m δ Q L R → δ ≤ F (Q,L,R) := by
  by_contra! h
  let d := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose q hq L R hb hsmall using fun n ↦ h (d n) (by unfold d; positivity)
  obtain ⟨Q,hQ,p,hp,hlim⟩ := hk.tendsto_subseq hq
  have hd' := hd.comp hp.tendsto_atTop
  obtain ⟨z,hz,hi,hl,hr⟩ := meeting_limit hf hd' hlim
    (L := L ∘ p) (R := R ∘ p) (fun n ↦ hb (p n))
  have hF := (hc.tendsto _).comp (hlim.prodMk_nhds (hl.prodMk_nhds hr))
  exact (hpos Q hQ z hz hi).not_ge
    (le_of_tendsto_of_tendsto hF hd' (Eventually.of_forall (fun n ↦ (hsmall (p n)).le)))

#print axioms variable_coefficient
#print axioms small_move
#print axioms flight_limit
#print axioms meeting_limit
#print axioms robust_test

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end

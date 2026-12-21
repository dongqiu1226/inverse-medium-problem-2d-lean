import CoLapBound

/- Draft 1061–1068. Derive the h^(1+μ) local H² bound and h^μ
pointwise bound from the compact source and local resolvent bound.
The embedding input concerns all functions on the disk at scale h.
Both higher norm and pointwise statements hold for every g. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

theorem field_gain {n m : Medium} {u v : Total} {w : RowFamily}
    {R : Resolvent} {V : Synthesis}
    {h k a b C B Q D A P r L : ℝ}
    (hh : 0 < h) (hs : h ≤ 1) (hk : 0 < k) (ha : 0 < a)
    (hl : a ≤ h*k) (hu : h*k ≤ b) (hc : 0 ≤ C) (hb : 0 ≤ B) (hq : 0 ≤ Q)
    (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hn : Continuous n) (hm : Continuous m) (hD : ∀ x, |n x| ≤ D)
    (hnr : flatOutside n r) (hmr : flatOutside m r)
    (htu : totalSolution n k u) (htv : totalSolution m k v)
    (hR : cutResolvent R n k r (L+1)) (hR' : ‖R‖ ≤ C/k)
    (hV : ∀ g : CircleL2, agreesOn (synthesisValue v g) (V g) r)
    (hV' : ‖V‖ ≤ C/Real.sqrt k)
    (hv : ∀ x, ‖x‖ ≤ r → anglesOf v w x ∧ ‖w x‖ ≤ B)
    (hpr : sourcePrior n m h Q) (hi : flatInterior L A) (he : scaledEmbedding L P)
    (g : CircleL2) :
    let H := gainH2 A D b C (sourceCost Q C B a)
    scaledH2 L h (differenceWave u v g) (H*h^(1+mu)*‖g‖) ∧
    ∀ x : Plane, ‖x‖ ≤ L-1 →
       ‖synthesisValue v g x - synthesisValue u g x‖ ≤ P*H*h^mu*‖g‖ := by
  let H := gainH2 A D b C (sourceCost Q C B a)
  have hd := (abs_nonneg _).trans (hD 0)
  have hq' : 0 ≤ sourceCost Q C B a := sourceCost_nonneg hq hc hb
  obtain ⟨hct,hf,ho⟩ := physical_difference htu htv g
  obtain ⟨f,hfe,hfs,hfr⟩ := source_representative hnr hmr hn hm htv (hV g)
  have hL : ‖f‖ ≤ sourceCost Q C B a * h^(2+mu)*‖g‖ := by
    refine source_product (v := v) (r := w) hh hs ha hk hl hc hq hb hV' hfs ?_ ?_ hpr
    · filter_upwards [hV g] with x hx
      exact fun hl' => hx (same_support hnr hmr hl')
    exact fun x hx => hv x (same_support hnr hmr hx)
  obtain ⟨z,hz,hz'⟩ := delta_l2 hk hh hu hc hq' hR hR' hct hfr hfe hf ho hL
  obtain ⟨G,hG,hg⟩ := lap_representative hn hD hh hk hu hz hfe
  have hfct : Continuous (sourceWave n m v g) :=
    ((Complex.continuous_ofReal.comp hm).sub
      (Complex.continuous_ofReal.comp hn)).mul (htv g).1
  have hgct : Continuous (lapSource h k n (differenceWave u v g) (sourceWave n m v g)) :=
    continuous_const.mul (((Complex.continuous_ofReal.comp hn).mul hct).add hfct)
  have hj := (hi h hh hs _ _ z G hct hgct hz hG (to_lapGraph hk hf)).mono
    (combined_gain hA hd hq' hh hs hz' hL hg)
  refine ⟨hj,?_⟩
  intro x hx
  have hm' := he h hh hs _ _ hct hj x hx
  rw [(power_source hh).2] at hm'
  change h * ‖synthesisValue v g x - synthesisValue u g x‖ ≤
    P * (H*(h*h^mu)*‖g‖) at hm'
  apply le_of_mul_le_mul_left _ hh
  exact hm'.trans_eq (by ring)

theorem recover_angle_mass {r s : RowFamily} {u v : Total} {x : Plane} {h B M : ℝ}
    (hh : 0 < h) (hs : h ≤ 1) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hx : anglesOf u r x) (hy : anglesOf v s x) (hy' : ‖s x‖ ≤ B)
    (hd : ∀ g : CircleL2, ‖synthesisValue v g x - synthesisValue u g x‖ ≤ M*h^mu*‖g‖) :
    angleMass v x ≤ (B+2*Real.pi*M)^2/(2*Real.pi) ∧
    angleMass u x ≤ (B+2*Real.pi*M)^2/(2*Real.pi) := by
  have hp := Real.pi_pos
  have hlim : h^mu ≤ 1 := Real.rpow_le_one hh.le hs power_account.2.2.le
  have hn : ‖r x - s x‖ ≤ 2*Real.pi*M := by
    rw [norm_sub_rev]
    exact (row_dual_difference hy hx (by positivity) hd).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hm hlim) (by positivity))
  have hr : ‖r x‖ ≤ B+2*Real.pi*M := by linarith [norm_sub_norm_le (r x) (s x)]
  rw [angular_mass hy,angular_mass hx]
  exact ⟨div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hy'.trans (le_add_of_nonneg_right (by positivity))) 2)
      (by positivity),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by positivity)⟩

#print axioms field_gain
#print axioms recover_angle_mass
end Helmholtz.Paper.SmoothRows
end

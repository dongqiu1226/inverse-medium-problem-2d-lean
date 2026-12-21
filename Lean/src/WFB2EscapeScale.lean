import WFB2EnlargedEscape

/-! Lemma 5.5. Normalize any nonzero optical trajectory to unit energy.
On the enlarged disk this gives actual escape at all nonzero initial
velocities and compact velocity bounds for all unit-time segments. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
variable {S : Set Medium} {b T : ℝ} {n : Medium}
  {x v : Plane} {z : ℝ → PhaseState}

theorem acceleration_scale (n : Medium) (x v : Plane) (c : ℝ) :
    accelerationTerm n x (c • v) = (c^2) • accelerationTerm n x v := by
  rw [accelerationTerm,accelerationTerm,map_smul,smul_eq_mul,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,smul_sub,smul_smul,smul_smul,smul_smul]
  congr 2 <;> ring

def rescaleOrbit (c : ℝ) (z : ℝ → PhaseState) (t : ℝ) : PhaseState :=
  ((z (c*t)).1,c • (z (c*t)).2)

theorem scale_orbit (hz : solution n x v z) (c : ℝ) :
    solution n x (c • v) (rescaleOrbit c z) := by
  refine ⟨by simp [rescaleOrbit,hz.1],?_⟩
  intro t
  have hd := (hasDerivAt_id' t).const_mul c
  obtain ⟨hp,hv⟩ := components hz (c*t)
  simpa only [rescaleOrbit,Function.comp_def,Pi.smul_def,smul_smul,smul_neg,sq,
    acceleration_scale,mul_one] using! (hp.scomp t hd).prodMk ((hv.scomp t hd).const_smul c)

def initialSpeed (n : Medium) (x v : Plane) : ℝ := Real.sqrt (n.n x) * ‖v‖

theorem all_speeds_escape (hd : Differentiable ℝ n.n)
    (h : ∀ y, ¬ resides n b T y) (hz : solution n x v z) (hv : v ≠ 0) :
    ∃ u, 0 ≤ u ∧ initialSpeed n x v * u ≤ T ∧ b < ‖(z u).1‖ := by
  let L := initialSpeed n x v
  have hL : 0 < L := mul_pos (Real.sqrt_pos.mpr (n.pos _)) (norm_pos_iff.mpr hv)
  have hL₂ : L^2 = n.n x * ‖v‖^2 := by
    unfold L initialSpeed
    rw [mul_pow,Real.sq_sqrt (n.pos x).le]
  have hz' := scale_orbit hz L⁻¹
  by_contra! hn
  apply h (rescaleOrbit L⁻¹ z)
  refine ⟨hz'.2,?_⟩
  intro t ht
  refine ⟨hn (L⁻¹*t) (mul_nonneg (inv_pos.mpr hL).le ht.1) ?_,?_⟩
  · change L * (L⁻¹*t) ≤ T
    rw [mul_inv_cancel_left₀ hL.ne']
    exact ht.2
  · rw [unitEnergy,metric_speed hd hz',norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL),mul_pow,inv_pow,mul_left_comm,← hL₂,
      inv_mul_cancel₀ (pow_ne_zero _ hL.ne')]

theorem unit_segment_speed (hd : Differentiable ℝ n.n) (hT : 0 < T)
    (h : ∀ y, ¬ resides n b T y) (hz : solution n x v z)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖(z t).1‖ ≤ b) :
    initialSpeed n x v < T := by
  by_cases hv : v = 0
  · simpa [initialSpeed,hv] using hT
  obtain ⟨u,hu,he,ho⟩ := all_speeds_escape hd h hz hv
  by_contra! hn
  have hp := hT.trans_le hn
  exact ho.not_ge (hb u ⟨hu,le_of_mul_le_mul_left (by rw [mul_one]; exact he.trans hn) hp⟩)

theorem common_velocity_bound (hs : SimpleFamily S) (hne : S.Nonempty) :
    ∃ b T R : ℝ, 1 < b ∧ 0 < T ∧ 0 < R ∧
      ∀ a : Param S, ∀ x v z, solution (media hs a) x v z →
        (v ≠ 0 → ∃ t, 0 < t ∧ b < ‖(z t).1‖) ∧
        ((∀ t ∈ Icc (0:ℝ) 1, ‖(z t).1‖ ≤ b) →
          ∀ t : ℝ, ‖(z t).2‖ ≤ R) := by
  obtain ⟨b,T,hb,hT,h⟩ := simple_family_enlarged_escape hs
  obtain ⟨c,hc,_,hm⟩ := uniform_positive hs hne
  refine ⟨b,T,T / Real.sqrt c,hb,hT,by positivity,?_⟩
  intro a x v z hz
  have hd := (media_spec hs a).2.2.1.differentiable (by norm_num)
  constructor
  · intro hv
    obtain ⟨u,hu,_,ho⟩ := all_speeds_escape hd (h a) hz hv
    rcases hu.eq_or_lt with hu|hu
    · subst u
      have hh := (components hz 0).1.continuousAt.norm.eventually (lt_mem_nhds ho)
      obtain ⟨t,ht,hout⟩ := (eventually_mem_nhdsWithin.and
        (hh.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists
      exact ⟨t,ht,hout⟩
    exact ⟨u,hu,ho⟩
  intro hseg t
  have hL := unit_segment_speed hd hT (h a) hz hseg
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hc)]
  apply le_of_sq_le_sq _ hT.le
  rw [mul_pow,Real.sq_sqrt hc.le,mul_comm]
  have hp : 0 ≤ initialSpeed (media hs a) x v :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (hm a (z t).1) (sq_nonneg _)).trans ?_
  rw [metric_speed hd hz]
  have he := pow_le_pow_left₀ hp hL.le 2
  rwa [initialSpeed,mul_pow,Real.sq_sqrt ((media hs a).pos _).le] at he

#print axioms acceleration_scale
#print axioms scale_orbit
#print axioms all_speeds_escape
#print axioms unit_segment_speed
#print axioms common_velocity_bound
end Helmholtz.Interfaces.RayForms
end

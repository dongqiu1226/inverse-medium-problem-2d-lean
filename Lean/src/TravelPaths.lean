import Helmholtz.Concentration

/-!
Appendix B.2, lines 2953–2989. Classification C.
Two-sided comparison directly for the diskDistance infimum. The lower
bound is tested on every admissible curve and the upper bound on a chord.
No minimizer or regularity of the distance is assumed.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo

open Set MeasureTheory Metric
open scoped Topology ContDiff

abbrev K := closedBall (0 : Plane) (1/3)
abbrev U := ball (0 : Plane) (1/2)
abbrev seg := Icc (0 : ℝ) 1

theorem K_sub_U : K ⊆ U :=
  closedBall_subset_ball (by norm_num)

def path (z z' : Plane) (γ : ℝ → Plane) : Prop :=
  ContDiffOn ℝ 1 γ seg ∧ γ 0 = z ∧ γ 1 = z' ∧ MapsTo γ seg K

def velocity (γ : ℝ → Plane) (t : ℝ) : Plane := derivWithin γ seg t

def cost (n : Plane → ℝ) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  Real.sqrt (n (γ t)) * ‖velocity γ t‖

def values (n : Plane → ℝ) (z z' : Plane) : Set ℝ :=
  {L | ∃ γ : ℝ → Plane, ContDiffOn ℝ 1 γ seg ∧ γ 0 = z ∧ γ 1 = z' ∧
    MapsTo γ seg K ∧ L = ∫ t in (0:ℝ)..1, cost n γ t}

theorem distance_eq (μ : MetricJet) (J : ℕ) (z z' : Plane) (u : ℝ) :
    diskDistance μ J z z' u = sInf (values (fun x => metricValue μ J x u) z z') :=
  rfl

theorem chord_path {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K) :
    path z z' (chord z z') := by
  refine ⟨?_,?_,?_,?_⟩
  · apply ContDiff.contDiffOn
    unfold chord
    fun_prop
  · simp [chord]
  · simp [chord]
  · intro t ht
    have he : chord z z' t = (1-t) • z + t • z' := by
      rw [chord,smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    exact convex_closedBall _ _ hz hz' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem chord_velocity (z z' : Plane) {t : ℝ} (ht : t ∈ seg) :
    velocity (chord z z') t = z' - z := by
  have hc : HasDerivAt (chord z z') (z'-z) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (z'-z)).const_add z
  exact hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

theorem path.member {z z' : Plane} {γ : ℝ → Plane} (hγ : path z z' γ)
    (n : Plane → ℝ) :
    (∫ t in (0:ℝ)..1, cost n γ t) ∈ values n z z' :=
  ⟨γ,hγ.1,hγ.2.1,hγ.2.2.1,hγ.2.2.2,rfl⟩

theorem values_lower (n : Plane → ℝ) (z z' : Plane) : BddBelow (values n z z') := by
  refine ⟨0,?_⟩
  rintro _ ⟨γ,_,_,_,_,rfl⟩
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem path.velocity_cont {z z' : Plane} {γ : ℝ → Plane} (hγ : path z z' γ) :
    ContinuousOn (velocity γ) seg :=
  hγ.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

theorem segment_integrable {g : ℝ → ℝ} (hg : ContinuousOn g seg) :
    IntervalIntegrable g volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le zero_le_one] using hg

theorem path.cost_integrable {z z' : Plane} {γ : ℝ → Plane} (hγ : path z z' γ)
    {n : Plane → ℝ} (hn : ContinuousOn n K) :
    IntervalIntegrable (cost n γ) volume 0 1 :=
  segment_integrable (((hn.comp hγ.1.continuousOn hγ.2.2.2).sqrt).mul hγ.velocity_cont.norm)

/-- A real phase coefficient, differentiated in the ambient plane. -/
def regular (p : Plane → ℝ) : Prop :=
  (∀ x ∈ K, DifferentiableAt ℝ p x) ∧ ContinuousOn (fderiv ℝ p) K

def flux (p : Plane → ℝ) (e : Plane) (u : ℝ) (x v : Plane) : ℝ :=
  inner ℝ e v + u * fderiv ℝ p x v

def traceFlux (p : Plane → ℝ) (e : Plane) (u : ℝ) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  flux p e u (γ t) (velocity γ t)

theorem path.flux_integrable {z z' : Plane} {γ : ℝ → Plane} (hγ : path z z' γ)
    {p : Plane → ℝ} (hp : regular p) (e : Plane) (u : ℝ) :
    IntervalIntegrable (traceFlux p e u γ) volume 0 1 := by
  have hv := hγ.velocity_cont
  have hA := hp.2.comp hγ.1.continuousOn hγ.2.2.2
  exact segment_integrable (((innerSL ℝ e).continuous.comp_continuousOn hv).add
    (continuousOn_const.mul (hA.clm_apply hv)))

/-- Fundamental theorem along an admissible curve. Endpoint values of the
within derivative are used for continuity only. The chain rule is applied
in the open interval. -/
theorem path.integrate_flux {z z' : Plane} {γ : ℝ → Plane} (hγ : path z z' γ)
    {p : Plane → ℝ} (hp : regular p) (e : Plane) (u : ℝ) :
    (∫ t in (0:ℝ)..1, traceFlux p e u γ t) =
      inner ℝ e (z'-z) + u * (p z'-p z) := by
  let L := fun t => inner ℝ e (γ t) + u * p (γ t)
  have hc : ContinuousOn L seg := by
    have hpc : ContinuousOn p K := fun x hx => (hp.1 x hx).continuousAt.continuousWithinAt
    exact ((innerSL ℝ e).continuous.comp_continuousOn hγ.1.continuousOn).add
      (continuousOn_const.mul (hpc.comp hγ.1.continuousOn hγ.2.2.2))
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt L (traceFlux p e u γ t) t := by
    have ht' : t ∈ seg := ⟨ht.1.le,ht.2.le⟩
    have hv : HasDerivAt γ (velocity γ t) t :=
      (hγ.1.differentiableOn one_ne_zero t ht').hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have ha := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t hv
    have hb := (hp.1 (γ t) (hγ.2.2.2 ht')).hasFDerivAt.comp_hasDerivAt t hv
    exact ha.add (hb.const_mul u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
    (hγ.flux_integrable hp e u)]
  unfold L
  rw [hγ.2.1,hγ.2.2.1,inner_sub_right]
  ring

/-- Two-sided estimate for the infimum using the same real potential
on every curve. The pointwise bounds will follow from the eikonal
identities, independently of the optimizing curve. -/
theorem compare_distance {μ : MetricJet} {J : ℕ} {u : ℝ}
    {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    {p : Plane → ℝ} (hp : regular p) (e : Plane)
    {F E : ℝ} (hF : 0 < F)
    (hn : ContinuousOn (fun x => metricValue μ J x u) K)
    (hl : ∀ x ∈ K, ∀ v : Plane, flux p e u x v ≤
      F * (Real.sqrt (metricValue μ J x u) * ‖v‖))
    (hu : ∀ x ∈ K, Real.sqrt (metricValue μ J x u) * ‖z'-z‖ ≤
      flux p e u x (z'-z) + E) :
    (inner ℝ e (z'-z) + u * (p z'-p z)) / F ≤ diskDistance μ J z z' u ∧
    diskDistance μ J z z' u ≤ inner ℝ e (z'-z) + u * (p z'-p z) + E := by
  let n := fun x => metricValue μ J x u
  have hline := chord_path hz hz'
  have hm := hline.member n
  rw [distance_eq]
  constructor
  · apply le_csInf ⟨_,hm⟩
    rintro _ ⟨γ,hγ,h₀,h₁,hK,rfl⟩
    have h : path z z' γ := ⟨hγ,h₀,h₁,hK⟩
    rw [div_le_iff₀ hF,mul_comm _ F,← h.integrate_flux hp e u,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (h.flux_integrable hp e u)
      ((h.cost_integrable hn).const_mul F) ?_
    intro t ht
    exact hl (γ t) (hK ht) (velocity γ t)
  · refine (csInf_le (values_lower n z z') hm).trans ?_
    have hi : IntervalIntegrable (fun _ : ℝ => E) volume 0 1 := intervalIntegrable_const
    have hh := hline.flux_integrable hp e u
    calc
      _ ≤ (∫ t in (0:ℝ)..1, traceFlux p e u (chord z z') t + E) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hline.cost_integrable hn) (hh.add hi) ?_
        intro t ht
        change Real.sqrt (n (chord z z' t)) * ‖velocity (chord z z') t‖ ≤
          flux p e u (chord z z' t) (velocity (chord z z') t) + E
        rw [chord_velocity z z' ht]
        exact hu _ (hline.2.2.2 ht)
      _ = _ := by
        rw [intervalIntegral.integral_add hh hi,hline.integrate_flux hp e u]
        simp

#print axioms K_sub_U
#print axioms distance_eq
#print axioms chord_path
#print axioms chord_velocity
#print axioms path.member
#print axioms values_lower
#print axioms path.velocity_cont
#print axioms segment_integrable
#print axioms path.cost_integrable
#print axioms path.flux_integrable
#print axioms path.integrate_flux
#print axioms compare_distance
end Helmholtz.Concentration.BTwo
end

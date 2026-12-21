import CoRowPatches

/- Lemma 4.5, lines 1048–1059. Reserve an open buffer both for
the positive energy region and for the support of the cutoff.
The bounds d,D belong to the family, not to an individual metric. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut


def phaseRegion (L u v : ℝ) : Set Phase :=
  {z | ‖z.1‖ ≤ L ∧ u ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ v}

theorem region_compact (L u v : ℝ) : IsCompact (phaseRegion L u v) := by
  have he : phaseRegion L u v = (closedBall (0:Plane) L ×ˢ closedBall (0:Plane) v) ∩
      {z : Phase | u ≤ ‖z.2‖} := by
    ext z
    simp only [phaseRegion,mem_setOf_eq,mem_inter_iff,mem_prod,mem_closedBall,
      dist_zero_right]
    tauto
  rw [he]
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const continuous_snd.norm)

theorem region_buffer {L L' u u' v v' : ℝ} (hl : L < L') (hu : u' < u)
    (hv : v < v') : phaseRegion L u v ⊆ interior (phaseRegion L' u' v') := by
  let U : Set Phase := {z | ‖z.1‖ < L' ∧ u' < ‖z.2‖ ∧ ‖z.2‖ < v'}
  have ho : IsOpen U :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  have hu' : U ⊆ phaseRegion L' u' v' := fun z hz =>
    ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩
  intro z hz
  apply interior_maximal hu' ho
  exact ⟨hz.1.trans_lt hl,hu.trans_le hz.2.1,hz.2.2.trans_lt hv⟩

def energy (n : Medium) (z : Phase) := ‖z.2‖^2 / n z.1

theorem in_protected {L d D e E : ℝ} {n : Medium} {z : Phase}
    (hd : 0 < d) (he : 0 < e) (hn : d ≤ n z.1) (hm : n z.1 ≤ D)
    (hx : ‖z.1‖ ≤ L) (h : energy n z ∈ Icc e E) :
    z ∈ phaseRegion L (Real.sqrt (e*d)) (Real.sqrt (E*D)) := by
  have hp := hd.trans_le hn
  have hE := he.trans_le (h.1.trans h.2)
  refine ⟨hx,?_,?_⟩
  · have hs := (le_div_iff₀ hp).mp h.1
    exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      (mul_le_mul_of_nonneg_left hn he.le).trans hs⟩)
  · have hs := (div_le_iff₀ hp).mp h.2
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg hE.le (hp.le.trans hm))).mpr
      (hs.trans (mul_le_mul_of_nonneg_left hm hE.le))

theorem band_energy {a b h k : ℝ} (ha : 0 < a) (hh : 0 < h) (hl : a ≤ h*k)
    (hu : h*k ≤ b) : (h*k)^2 ∈ Icc (a^2) (b^2) ∧ Real.sqrt ((h*k)^2)/h = k := by
  have hp := ha.trans_le hl
  refine ⟨⟨pow_le_pow_left₀ ha.le hl 2,pow_le_pow_left₀ hp.le hu 2⟩,?_⟩
  rw [Real.sqrt_sq hp.le]
  field_simp

#print axioms region_compact
#print axioms region_buffer
#print axioms in_protected
#print axioms band_energy
end Helmholtz.Paper.SmoothRows
end

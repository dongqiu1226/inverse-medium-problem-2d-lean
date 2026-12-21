import GeStationaryPeriods

/-!
Lemma 5.7, line 1864. Classification C.
Smooth periodic bumps on short arcs defined by squared half-chord
length. Compactness of one lap gives finitely many centers, without
choosing an arclength seam away from the critical points.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

def chordPhase (L a t : ℝ) := Real.sin ((t-a)*π/L)^2

def patch (L δ a : ℝ) := {t | chordPhase L a t ≤ δ}

def edgeBump {δ : ℝ} (hd : 0 < δ) : ContDiffBump (0:ℝ) :=
  ⟨δ/2,δ,half_pos hd,half_lt_self hd⟩

def localized {δ : ℝ} (hd : 0 < δ) (L a t : ℝ) :=
  edgeBump hd (chordPhase L a t)

variable {δ L : ℝ}

theorem localized_regular (hd : 0 < δ) (L a : ℝ) :
    ContDiff ℝ ∞ (localized hd L a) :=
  (edgeBump hd).contDiff.comp (show ContDiff ℝ ∞ (chordPhase L a)
    by unfold chordPhase; fun_prop)

theorem localized_periodic (hd : 0 < δ) (hL : 0 < L) (a : ℝ) :
    Function.Periodic (localized hd L a) L := by
  intro t
  have he : (t+L-a)*π/L = (t-a)*π/L+π := by field_simp <;> ring
  simp [localized,chordPhase,he,Real.sin_add_pi]

theorem localized_support (hd : 0 < δ) (L a : ℝ) :
    tsupport (localized hd L a) ⊆ patch L δ a := by
  have hc : Continuous (chordPhase L a) := by unfold chordPhase; fun_prop
  apply closure_minimal _ (isClosed_le hc continuous_const)
  intro x hx
  by_contra hh
  have h₀ : δ < chordPhase L a x := lt_of_not_ge hh
  apply hx
  apply (edgeBump hd).zero_of_le_dist
  change δ ≤ dist (chordPhase L a x) 0
  rw [Real.dist_eq,sub_zero,abs_of_pos (hd.trans h₀)]
  exact h₀.le

theorem localized_center (hd : 0 < δ) (L a : ℝ) : localized hd L a a = 1 := by
  apply (edgeBump hd).one_of_mem_closedBall
  rw [Metric.mem_closedBall]
  simp only [chordPhase,sub_self,zero_mul,zero_div,Real.sin_zero,zero_pow
    (by decide : 2 ≠ 0),dist_self]
  exact (edgeBump hd).rIn_pos.le

theorem finite_centers (hd : 0 < δ) (hL : 0 < L) :
    ∃ T : Finset ℝ, ∀ t : ℝ, ∃ a ∈ T, 0 < localized hd L a t := by
  let U := fun a ↦ {t : ℝ | 0 < localized hd L a t}
  have ho (a : ℝ) : IsOpen (U a) :=
    isOpen_lt continuous_const (localized_regular hd L a).continuous
  have hk : IsCompact (Icc (0:ℝ) L) := isCompact_Icc
  have hh : Icc (0:ℝ) L ⊆ ⋃ a, U a := by
    intro t _
    exact mem_iUnion.mpr ⟨t,show 0 < localized hd L t t by rw [localized_center]; exact zero_lt_one⟩
  obtain ⟨T,hT⟩ := hk.elim_finite_subcover U ho hh
  refine ⟨T,?_⟩
  intro t
  obtain ⟨u,hu,he⟩ := reduce_period hL t
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hT hu)
  obtain ⟨hat,hv⟩ := mem_iUnion.mp ha
  exact ⟨a,hat,(he _ (localized_periodic hd hL a)) ▸ (show 0 < localized hd L a u from hv)⟩

#print axioms localized_regular
#print axioms localized_periodic
#print axioms localized_support
#print axioms localized_center
#print axioms finite_centers
end Helmholtz.Paper.Stationary
end

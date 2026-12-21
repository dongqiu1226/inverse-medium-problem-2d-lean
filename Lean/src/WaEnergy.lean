import WaPath

/-! Lemma 3.1, lines 592–599. Use the real part of the spatial
inner product, so that the symmetry cancellation is exactly a real identity. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

def energy (u v p : ℝ → X) (t : ℝ) := ‖v t‖^2 + inner ℝ (u t) (p t)

theorem Flight.cont_energy (h : Flight G u v a p q) : Continuous (energy u v p) :=
  (h.cont_v.norm.pow 2).add (h.cont_u.inner h.cont_p)

theorem energy_derivative (hG : SymmetricCore G κ) (h : Flight G u v a p q) (t : ℝ) :
    HasDerivAt (energy u v p) (2*inner ℝ (v t) (a t+p t)) t := by
  have hv := (h.vDer t).inner ℝ (h.vDer t)
  have hu := (h.uDer t).inner ℝ (h.pDer t)
  have hx := hv.add hu
  simp only [real_inner_self_eq_norm_sq] at hx
  convert hx using 1 <;> try rfl
  rw [inner_add_right,hG.symmetry (h.base t) (h.tangent t),
    real_inner_comm (v t) (a t)]
  ring

theorem energy_components (hG : SymmetricCore G κ) (hu : G (u 0) (p 0))
    (v : ℝ → X) : ‖v 0‖^2 + κ*‖u 0‖^2 ≤ energy u v p 0 :=
  add_le_add le_rfl (hG.gap hu)

theorem energy_speed (hG : SymmetricCore G κ) (h : Flight G u v a p q) (t : ℝ) :
    ‖v t‖^2 ≤ energy u v p t :=
  le_add_of_nonneg_right ((mul_nonneg hG.pos.le (sq_nonneg _)).trans (hG.gap (h.base t)))

theorem speed_bound (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M t : ℝ} (hm : 0 ≤ M) (he : energy u v p t ≤ M^2) : ‖v t‖ ≤ M :=
  le_of_sq_le_sq ((energy_speed hG h t).trans he) hm

theorem displacement_bound (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M t : ℝ} (hm : 0 ≤ M) (he : energy u v p t ≤ M^2) :
    ‖u t‖ ≤ M/Real.sqrt κ := by
  have hk := hG.pos
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hk)]
  apply le_of_sq_le_sq _ hm
  rw [mul_pow,Real.sq_sqrt hk.le,mul_comm]
  exact (hG.gap (h.base t)).trans
    ((le_add_of_nonneg_left (sq_nonneg ‖v t‖)).trans he)

theorem energy_max (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    (ht : 0 < T) :
    ∃ M s : ℝ, 0 ≤ M ∧ s ∈ Icc (-T) 0 ∧ energy u v p s = M^2 ∧
      ∀ t ∈ Icc (-T) 0, energy u v p t ≤ M^2 := by
  obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -T ≤ 0 by linarith)) h.cont_energy.continuousOn
  have h₀ := (sq_nonneg _).trans (energy_speed hG h s)
  refine ⟨Real.sqrt (energy u v p s),s,Real.sqrt_nonneg _,hs,(Real.sq_sqrt h₀).symm,?_⟩
  intro t ht
  rw [Real.sq_sqrt h₀]
  exact he ht

#print axioms Flight.cont_energy
#print axioms energy_derivative
#print axioms energy_components
#print axioms energy_speed
#print axioms speed_bound
#print axioms displacement_bound
#print axioms energy_max
end Helmholtz.WaveWindow.Control
end

import WaAllFrequencies

/-! Lemma 3.1, lines 592–598 and 606–613. No data are imposed at either
endpoint. Only finite sums of separated tests are needed. Requiring the
spatial pair to be stable under scalar averaging avoids closing the core. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

structure Flight (G : Relation X) (u v a p q : ℝ → X) : Prop where
  uDer : ∀ t, HasDerivAt u (v t) t
  vDer : ∀ t, HasDerivAt v (a t) t
  pDer : ∀ t, HasDerivAt p (q t) t
  acc : Continuous a
  force : Continuous q
  base : ∀ t, G (u t) (p t)
  tangent : ∀ t, G (v t) (q t)
  integrate : ∀ (f : ℝ → ℂ), Continuous f → ∀ s t : ℝ,
    G (∫ r in s..t, f r • u r) (∫ r in s..t, f r • p r)

theorem Flight.cont_u (h : Flight G u v a p q) : Continuous u :=
  continuous_iff_continuousAt.mpr (fun t ↦ (h.uDer t).continuousAt)

theorem Flight.cont_v (h : Flight G u v a p q) : Continuous v :=
  continuous_iff_continuousAt.mpr (fun t ↦ (h.vDer t).continuousAt)

theorem Flight.cont_p (h : Flight G u v a p q) : Continuous p :=
  continuous_iff_continuousAt.mpr (fun t ↦ (h.pDer t).continuousAt)

theorem Flight.zero (hG : SymmetricCore G κ) :
    Flight G 0 0 0 0 0 := by
  refine ⟨fun _ ↦ hasDerivAt_const _ _,fun _ ↦ hasDerivAt_const _ _,
    fun _ ↦ hasDerivAt_const _ _,continuous_const,continuous_const,
    fun _ ↦ hG.empty,fun _ ↦ hG.empty,?_⟩
  intro f _ s t
  simp only [Pi.zero_apply,smul_zero,intervalIntegral.integral_zero]
  exact hG.empty

theorem Flight.add (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {u' v' a' p' q' : ℝ → X} (g : Flight G u' v' a' p' q') :
    Flight G (u+u') (v+v') (a+a') (p+p') (q+q') := by
  refine ⟨fun t ↦ (h.uDer t).add (g.uDer t),fun t ↦ (h.vDer t).add (g.vDer t),
    fun t ↦ (h.pDer t).add (g.pDer t),h.acc.add g.acc,h.force.add g.force,
    fun t ↦ hG.add (h.base t) (g.base t),fun t ↦ hG.add (h.tangent t) (g.tangent t),?_⟩
  intro f hf s t
  simp only [Pi.add_apply,smul_add]
  erw [intervalIntegral.integral_add ((hf.smul h.cont_u).intervalIntegrable _ _)
    ((hf.smul g.cont_u).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hf.smul h.cont_p).intervalIntegrable _ _)
    ((hf.smul g.cont_p).intervalIntegrable _ _)]
  exact hG.add (h.integrate f hf s t) (g.integrate f hf s t)

theorem Flight.scale (hG : SymmetricCore G κ) (h : Flight G u v a p q) (c : ℂ) :
    Flight G (c • u) (c • v) (c • a) (c • p) (c • q) := by
  refine ⟨fun t ↦ (h.uDer t).const_smul c,fun t ↦ (h.vDer t).const_smul c,
    fun t ↦ (h.pDer t).const_smul c,h.acc.const_smul c,h.force.const_smul c,
    fun t ↦ hG.scale c (h.base t),fun t ↦ hG.scale c (h.tangent t),?_⟩
  intro f hf s t
  simp only [Pi.smul_apply]
  simp_rw [show ∀ t, f t • c • u t = c • f t • u t from fun t ↦ smul_comm _ _ _,
    show ∀ t, f t • c • p t = c • f t • p t from fun t ↦ smul_comm _ _ _,
    intervalIntegral.integral_smul]
  exact hG.scale c (h.integrate f hf s t)

#print axioms Flight.cont_u
#print axioms Flight.cont_v
#print axioms Flight.cont_p
#print axioms Flight.zero
#print axioms Flight.add
#print axioms Flight.scale
end Helmholtz.WaveWindow.Control
end

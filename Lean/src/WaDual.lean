import WaTrace

/-! Lemma 3.1, lines 606–612. Hahn–Banach on the forcing subspace. The
bounded extension is fixed before complex frequency is introduced. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {F W : Window X T} {x y : X}

def initial (hG : SymmetricCore G κ) (ho : Observable G T) : signals hG T →ₗ[ℂ] X where
  toFun F := Classical.choose (show ∃ x, TracePair G T F.val x from F.property)
  map_add' := by
    intro F W
    exact TracePair.unique hG ho (Classical.choose_spec (show
      ∃ x, TracePair G T (F+W).val x from (F+W).property))
      (TracePair.add hG (Classical.choose_spec F.property) (Classical.choose_spec W.property))
  map_smul' := by
    intro c F
    exact TracePair.unique hG ho (Classical.choose_spec (show
      ∃ x, TracePair G T (c • F).val x from (c • F).property))
      (TracePair.scale hG c (Classical.choose_spec F.property))

theorem initial_pair (hG : SymmetricCore G κ) (ho : Observable G T)
    (F : signals hG T) : TracePair G T F.val (initial hG ho F) :=
  Classical.choose_spec (show ∃ x, TracePair G T F.val x from F.property)

theorem dual_control (hG : SymmetricCore G κ) (ho : Observable G T)
    (ht : 0 < T) (h : X →L[ℂ] ℂ) :
    ∃ P : Window X T →L[ℂ] ℂ, ‖P‖ ≤ 4*T*‖h‖ ∧
      ∀ F x, TracePair G T F x → P F = h x := by
  have hb : ∀ F : signals hG T, ‖initial hG ho F‖ ≤ 4*T*‖F‖ :=
    fun F ↦ TracePair.bound ho (initial_pair hG ho F)
  let J := (initial hG ho).mkContinuous (4*T) hb
  obtain ⟨P,hP,hN⟩ := exists_extension_norm_eq (signals hG T) (h.comp J)
  refine ⟨P,?_,?_⟩
  · rw [hN,mul_comm (4*T)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro F
    rw [mul_assoc]
    exact (h.le_opNorm (J F)).trans (mul_le_mul_of_nonneg_left (hb F) (norm_nonneg _))
  · intro F x hx
    let S : signals hG T := ⟨F,x,hx⟩
    exact (hP S).trans (congrArg h (TracePair.unique hG ho (initial_pair hG ho S) hx))

#print axioms initial_pair
#print axioms dual_control
end Helmholtz.WaveWindow.Control
end

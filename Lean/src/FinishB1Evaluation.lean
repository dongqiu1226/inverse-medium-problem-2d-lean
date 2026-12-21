import FinishB1Model

/-! Evaluation is C⁴ jointly in the C⁴ parameter and the position.
The top derivative is continuous in the strong topology. Operator-norm
continuity of evaluation is required only through order three. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.P1S5Prior
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

local instance modelGroup : NormedAddCommGroup Model := inferInstance
local instance modelSpace : NormedSpace ℝ Model := inferInstance
local instance jetGroup (i : ℕ) : NormedAddCommGroup (Der i) := inferInstance
local instance jetSpace (i : ℕ) : NormedSpace ℝ (Der i) := inferInstance

def sample (i : ℕ) (hi : i ≤ 4) (x : Plane) : Model →L[ℝ] Der i := by
  let L : Model →ₗ[ℝ] Der i :=
    { toFun := fun u => u.val (clamp x) ⟨i,by omega⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact L.mkContinuous 1 fun (u : Model) => by
    rw [one_mul]
    exact (norm_le_pi_norm (u.val (clamp x)) ⟨i,by omega⟩).trans (u.val.norm_coe_le_norm _)

theorem sample_eq (i : ℕ) (hi : i ≤ 4) (u : Model) (x : Plane) :
    sample i hi x u = iteratedFDeriv ℝ i (readout u) x :=
  (congrFun (congrFun (readout_spec u).2 x) (⟨i,by omega⟩ : Fin 5)).symm

theorem sample_bound (i : ℕ) (hi : i ≤ 4) (u : Model) (x : Plane) :
    ‖sample i hi x u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm (u.val (clamp x)) ⟨i,by omega⟩).trans (u.val.norm_coe_le_norm _)

private def liftOperator {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] Plane →L[ℝ] G) : (E →L[ℝ] F) →L[ℝ] Plane →L[ℝ] E →L[ℝ] G :=
  (ContinuousLinearMap.flipₗᵢ ℝ E Plane G).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ E F (Plane →L[ℝ] G) T)

def liftJet (i : ℕ) :
    (Model →L[ℝ] Der (i+1)) →L[ℝ] Plane →L[ℝ] Model →L[ℝ] Der i :=
  liftOperator (E:=Model) (F:=Der (i+1)) (G:=Der i)
    (link i).toContinuousLinearEquiv.toContinuousLinearMap

theorem sample_space (i : ℕ) (hi : i < 4) (u : Model) (x : Plane) :
    HasFDerivAt (fun y => sample i hi.le y u) (link i (sample (i+1) hi x u)) x := by
  simp only [sample_eq]
  have hd : ContDiff ℝ (4:ℕ) (readout u) := by simpa using (readout_spec u).1
  exact ((contDiff_nat_iff_continuous_differentiable.mp hd).2 i hi x).hasFDerivAt

theorem sample_lip (i : ℕ) (hi : i < 4) (x y : Plane) :
    ‖sample i hi.le x - sample i hi.le y‖ ≤ ‖x-y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [mul_comm]
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f:=fun y => sample i hi.le y u)
    (f':=fun y => link i (sample (i+1) hi y u))
    (fun z _ => (sample_space i hi u z).hasFDerivWithinAt)
    (fun z _ => by rw [LinearIsometryEquiv.norm_map]; exact sample_bound _ _ _ _)
    (mem_univ y) (mem_univ x)

theorem sample_cont (i : ℕ) (hi : i < 4) : Continuous (sample i hi.le) := by
  refine (show LipschitzWith 1 (sample i hi.le) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using sample_lip i hi x y

private theorem operator_derivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Plane → E →L[ℝ] F)
    (d : Plane → E → Plane →L[ℝ] F) (x : Plane) (D : Plane →L[ℝ] E →L[ℝ] F)
    (hD : ∀ y u, D y u = d x u y)
    (hd : ∀ y u, HasFDerivAt (fun z => A z u) (d y u) y)
    (hl : ∀ y u, ‖d y u - d x u‖ ≤ ‖y-x‖ * ‖u‖) :
    HasFDerivAt A D x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds x hε] with y hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  have hM (z : Plane) (hz : z ∈ ball x ε) : ‖d z u - d x u‖ ≤ ε*‖u‖ := by
    refine (hl z u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← dist_eq_norm]
    exact (mem_ball.mp hz).le
  change ‖A y u - A x u - D (y - x) u‖ ≤ ε * ‖y - x‖ * ‖u‖
  rw [hD,mul_right_comm ε]
  exact (convex_ball x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f:=fun z => A z u) (f':=fun z => d z u)
    (fun z _ => (hd z u).hasFDerivWithinAt) hM (mem_ball_self hε) hy

theorem sample_diff (i : ℕ) (hi : i+1 < 4) (x : Plane) :
    HasFDerivAt (sample i (by omega)) (liftJet i (sample (i+1) hi.le x)) x := by
  refine operator_derivative (E:=Model) (F:=Der i) (sample i (by omega))
    (fun z u => link i (sample (i+1) hi.le z u)) x (liftJet i (sample (i+1) hi.le x))
    (fun _ _ => rfl) (fun z u => sample_space i (by omega) u z) ?_
  intro z u
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact ((sample (i+1) hi.le z - sample (i+1) hi.le x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (sample_lip (i+1) hi z x) (norm_nonneg _))

theorem sample_smooth (j i : ℕ) (h : i+j < 4) :
    ContDiff ℝ j (sample i (by omega)) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact sample_cont _ h
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,(liftJet i).contDiff.comp (ih (i+1) (by omega)),sample_diff i (by omega)⟩

#print axioms sample_smooth
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end

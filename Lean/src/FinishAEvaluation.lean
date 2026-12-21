import WFA0Powers

/-! §4.2. A scalar local estimate for powers of an elliptic resolvent
gives an operator-norm jet of point evaluations. The representative
in a scalar Sobolev estimate may depend on the source. Linearity of
the representatives is recovered from uniqueness. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

abbrev Der (i : ℕ) := Plane [×i]→L[ℝ] ℂ
abbrev Probe (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (i : ℕ) :=
  H →L[ℝ] Der i

def link (i : ℕ) : Der (i+1) ≃ₗᵢ[ℝ] (Plane →L[ℝ] Der i) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Plane) ℂ

local instance realSourceEvaluation (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
structure Scalar (A : H →L[ℂ] State) (n : ℕ) where
  value : H → Plane → ℂ
  represents : ∀ f, ⇑(A f) =ᵐ[volume] value f
  regular : ∀ f, ContDiff ℝ (n:ℕ) (value f)
  interior : ∀ x, ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ y ∈ closedBall x d,
    ∀ i ≤ n, ∀ f, ‖iteratedFDeriv ℝ i (value f) y‖ ≤ C*‖f‖

variable {A : H →L[ℂ] State} {n : ℕ}

theorem Scalar.add (s : Scalar A n) (f g : H) :
    s.value (f+g) = s.value f + s.value g := by
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ (s.regular (f+g)).continuous
    ((s.regular f).continuous.add (s.regular g).continuous)
  have ht := s.represents (f+g)
  rw [map_add] at ht
  filter_upwards [ht,Lp.coeFn_add (A f) (A g),s.represents f,s.represents g] with x hx hy hz hw
  rw [← hx,hy,Pi.add_apply,Pi.add_apply,hz,hw]

theorem Scalar.scale (s : Scalar A n) (c : ℂ) (f : H) :
    s.value (c • f) = c • s.value f := by
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ (s.regular (c • f)).continuous
    ((s.regular f).continuous.const_smul c)
  have ht := s.represents (c • f)
  rw [map_smul] at ht
  filter_upwards [ht,Lp.coeFn_smul c (A f),s.represents f] with x hx hy hz
  rw [← hx,hy,Pi.smul_apply,Pi.smul_apply,hz]

theorem Scalar.linear (s : Scalar A n) (c : ℝ) (f : H) :
    s.value (c • f) = c • s.value f := by
  rw [← algebraMap_smul ℂ c f,s.scale,algebraMap_smul]

theorem Scalar.bound (s : Scalar A n) (i : ℕ) (hi : i ≤ n) (x : Plane) :
    ∃ C : ℝ, ∀ f, ‖iteratedFDeriv ℝ i (s.value f) x‖ ≤ C*‖f‖ := by
  obtain ⟨d,C,hd,_,h⟩ := s.interior x
  exact ⟨C,h x (mem_closedBall_self hd.le) i hi⟩

theorem Scalar.smooth (s : Scalar A n) {i : ℕ} (hi : i ≤ n) (f : H) :
    ContDiff ℝ i (s.value f) := (s.regular f).of_le (by exact_mod_cast hi)

def sample (s : Scalar A n) (i : ℕ) (hi : i ≤ n) (x : Plane) : Probe H i := by
  let L : H →ₗ[ℝ] Der i :=
    { toFun := fun f => iteratedFDeriv ℝ i (s.value f) x
      map_add' := by
        intro f g
        rw [s.add,iteratedFDeriv_add (s.smooth hi f) (s.smooth hi g),Pi.add_apply]
      map_smul' := by
        intro c f
        rw [s.linear]
        change iteratedFDeriv ℝ i (fun y => c • s.value f y) x = _
        rw [iteratedFDeriv_const_smul_apply' (s.smooth hi f).contDiffAt] <;> rfl }
  exact L.mkContinuous (s.bound i hi x).choose (s.bound i hi x).choose_spec

theorem sample_eq (s : Scalar A n) (i : ℕ) (hi : i ≤ n) (x : Plane) (f : H) :
    sample s i hi x f = iteratedFDeriv ℝ i (s.value f) x := rfl

local instance probeGroup (i : ℕ) : NormedAddCommGroup (Probe H i) := inferInstance
local instance probeSpace (i : ℕ) : NormedSpace ℝ (Probe H i) := inferInstance

def join (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (i : ℕ) : Probe H (i+1) →L[ℝ] Plane →L[ℝ] Probe H i :=
  let L : Probe H (i+1) →ₗ[ℝ] Plane →L[ℝ] Probe H i :=
    { toFun := fun f => (((link i).toContinuousLinearEquiv.toContinuousLinearMap).comp f).flip
      map_add' := by intros; ext1 v; ext1 w; simp
      map_smul' := by intros; ext1 v; ext1 w; simp }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖link i (f u) x‖ ≤ _
    apply ((link i (f u)).le_opNorm x).trans
    rw [LinearIsometryEquiv.norm_map,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (f.le_opNorm _) (norm_nonneg _))

theorem join_norm (i : ℕ) : ‖join H i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖link i (f u) x‖ ≤ _
  apply ((link i (f u)).le_opNorm x).trans
  rw [LinearIsometryEquiv.norm_map,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (f.le_opNorm _) (norm_nonneg _)

theorem scalar_diff (s : Scalar A n) (i : ℕ) (hi : i < n) (f : H) (x : Plane) :
    HasFDerivAt (fun y => sample s i hi.le y f) (link i (sample s (i+1) hi x f)) x := by
  simp only [sample_eq]
  exact ((contDiff_nat_iff_continuous_differentiable.mp (s.regular f)).2 i hi x).hasFDerivAt

#print axioms scalar_diff
end Helmholtz.Main.Evaluation
end

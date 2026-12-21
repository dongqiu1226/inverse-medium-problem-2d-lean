import InxKernelHS

/-!
Paper 1447–1473 with the physical coefficients. Material indices are
real functions equal to one outside B₁. Their uniform contrast bound
controls multiplication, while the error uses the exact L² distance.
The input volume resolvent is tested on every spatial source.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.AngularHS

abbrev Bulk := Field unitDisk
abbrev MapB := EndField unitDisk

def material (n : Plane → ℝ) (x : Plane) : ℂ := ((n x - 1:ℝ):ℂ)

def MaterialBound (M : ℝ) (n : Plane → ℝ) : Prop :=
  Measurable n ∧ (∀ x, |n x - 1| ≤ M) ∧ ∀ x, x ∉ ballOne → n x = 1

def Values (n : Plane → ℝ) (a : Bulk) : Prop :=
  ∀ᵐ x ∂unitDisk, a x = material n x

theorem material_operator {M : ℝ} (hm₀ : 0 ≤ M)
    {n : Plane → ℝ} (hn : MaterialBound M n) :
    ∃ (a : Bulk) (A : MapB), Values n a ∧ barField a = a ∧
      Multiplies a A ∧ ‖A‖ ≤ M := by
  let q := material n
  have hq : Measurable q := by
    have hn₀ := hn.1
    unfold q material
    fun_prop
  have hb₀ (x : Plane) : ‖q x‖ ≤ M := by
    rw [show q x = ((n x-1:ℝ):ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hn.2.1 x
  have ha : MemLp q 2 unitDisk :=
    MemLp.of_bound hq.aestronglyMeasurable M (Eventually.of_forall hb₀)
  let a := ha.toLp q
  have hx : Values n a := ha.coeFn_toLp
  have hr : barField a = a := by
    apply Lp.ext
    filter_upwards [hx,bar_point a] with x hv hc
    simp [hc,hv,material]
  have hpoint (v : Field unitDisk) (x : Plane) :
      ‖q x * v x‖ ≤ ‖(M:ℂ) * v x‖ := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hm₀]
    exact mul_le_mul_of_nonneg_right (hb₀ x) (norm_nonneg _)
  have hm (v : Field unitDisk) : MemLp (fun x ↦ q x * v x) 2 unitDisk := by
    have hu := Lp.memLp ((M:ℂ) • v)
    refine hu.mono (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
    filter_upwards [Lp.coeFn_smul (M:ℂ) v] with x hx
    rw [hx]
    exact hpoint v x
  let P (v : Field unitDisk) : Field unitDisk := (hm v).toLp _
  have hp (v : Field unitDisk) : ∀ᵐ x ∂unitDisk, P v x = q x * v x := (hm v).coeFn_toLp
  let L : Field unitDisk →ₗ[ℂ] Field unitDisk := {
    toFun := P
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [hp (v+w),Lp.coeFn_add v w,hp v,hp w,Lp.coeFn_add (P v) (P w)]
        with x hx ht hv hw hs
      simp only [hx,ht,hs,Pi.add_apply,hv,hw,mul_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hp (c • v),Lp.coeFn_smul c v,hp v,Lp.coeFn_smul c (P v)]
        with x hx ht hv hs
      change P (c • v) x = (c • P v) x
      simp only [hx,ht,hs,Pi.smul_apply,hv,smul_eq_mul]
      <;> ring }
  have hb (v : Field unitDisk) : ‖L v‖ ≤ M * ‖v‖ := by
    have hv : ‖P v‖ ≤ ‖(M:ℂ) • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hp v,Lp.coeFn_smul (M:ℂ) v] with x hx hs
      rw [hx,hs]
      exact hpoint v x
    simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hm₀] using! hv
  refine ⟨a,L.mkContinuous M hb,hx,hr,?_,?_⟩
  · intro v
    filter_upwards [hp v,hx] with z hz ha'
    change P v z = a z * v z
    rw [hz,ha'] <;> rfl
  · exact (L.mkContinuous M hb).opNorm_le_bound hm₀ hb

def contrastL2 (n m : Plane → ℝ) :=
  Real.sqrt (∫ x : Plane, (n x-m x)^2)

theorem actual_distance {M : ℝ} {n m : Plane → ℝ}
    (hn : MaterialBound M n) (hm : MaterialBound M m)
    {a b : Bulk} (ha : Values n a) (hb : Values m b) :
    ‖a-b‖ = contrastL2 n m := by
  have hd : (∫ x : Plane, (n x-m x)^2) = ∫ x, ‖(a-b) x‖^2 ∂unitDisk := by
    have h₀ : ∀ x ∉ ballOne, (n x-m x)^2 = 0 := by
      intro x hx
      rw [hn.2.2 x hx,hm.2.2 x hx,sub_self]
      norm_num
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₀]
    refine integral_congr_ae ?_
    filter_upwards [ha,hb,Lp.coeFn_sub a b] with z hz hw hs
    rw [hs,Pi.sub_apply,hz,hw,material,material,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (a-b))).mp
    (Lp.memLp (a-b))
  have he : ((∫ x, ‖(a-b) x‖^2 ∂unitDisk : ℝ) : ℂ) =
      ∫ x, ((‖(a-b) x‖^2 : ℝ) : ℂ) ∂unitDisk := by
    first
    | exact (Complex.ofRealCLM.integral_comp_comm hi).symm
    | exact Complex.ofRealCLM.integral_comp_comm hi
  have hnorm : ‖a-b‖^2 = ∫ x, ‖(a-b) x‖^2 ∂unitDisk := by
    apply Complex.ofReal_injective
    rw [he,norm_sq_as_inner,MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (norm_sq_as_inner _).symm)
  rw [contrastL2,hd,← hnorm,Real.sqrt_sq (norm_nonneg _)]

def OutgoingVolume (H : Profile) (k : ℝ) (n : Plane → ℝ) (R : MapB) : Prop :=
  ∀ f : Bulk, ∀ᵐ z ∂unitDisk, (k:ℂ)^2 * R f z =
    ∫ y, green H k ‖z-y‖ * (f y + (k:ℂ)^2 * (material n y * R f y)) ∂unitDisk

def Resolves (k : ℝ) (G A R : MapB) : Prop :=
  ∀ f, R f = G (f + (k:ℂ)^2 • A (R f))

theorem resolve_kernel {k : ℝ} (hk : 0 < k) {H : Profile} {n : Plane → ℝ}
    {a : Bulk} {G A R : MapB} (hf : FreeGreen H k G) (ha : Values n a)
    (hm : Multiplies a A) (hr : OutgoingVolume H k n R) : Resolves k G A R := by
  intro f
  apply Lp.ext
  filter_upwards [hr f,hf (f + (k:ℂ)^2 • A (R f))] with z hz hg
  apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0))
  rw [hz,hg]
  refine integral_congr_ae ?_
  filter_upwards [ha,hm (R f),Lp.coeFn_smul ((k:ℂ)^2) (A (R f)),
    Lp.coeFn_add f ((k:ℂ)^2 • A (R f))] with y hy h₀ hs hh
  rw [hh,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,h₀,hy]

theorem reciprocal_resolvent {k : ℝ} {G A R : MapB}
    (hg : Reciprocal G) (ha : Reciprocal A) (hr : Resolves k G A R) :
    Reciprocal R := by
  intro x y
  let X := x + (k:ℂ)^2 • A (R x)
  let Y := y + (k:ℂ)^2 • A (R y)
  have he : couple X (R y) = couple Y (R x) := by
    calc
      _ = couple X (G Y) := congrArg (couple X) (hr y)
      _ = couple Y (G X) := hg X Y
      _ = _ := congrArg (couple Y) (hr x).symm
  rw [couple_symm X,couple_symm Y] at he
  unfold X Y at he
  rw [couple_add,couple_add,couple_scale,couple_scale,ha (R y) (R x),
    couple_symm (R y) x,couple_symm (R x) y] at he
  exact add_right_cancel he

def correction (k : ℝ) (R A : MapB) : MapB := (k:ℂ)^2 • R.comp A

theorem correction_apply (k : ℝ) (R A : MapB) (x : Bulk) :
    correction k R A x = (k:ℂ)^2 • R (A x) := rfl

theorem recovered_eq {k : ℝ} {G A R : MapB} (hr : Resolves k G A R) :
    VolumeEquation k G A (correction k R A) := by
  intro u
  rw [correction_apply,map_add,map_smul]
  exact congrArg (fun w ↦ (k:ℂ)^2 • w) (hr (A u))

theorem recovered_full {k : ℝ} {G A R : MapB}
    (hg : Reciprocal G) (ha : Reciprocal A) (hr : Resolves k G A R) :
    full G (correction k R A) = R := by
  have hr' := reciprocal_resolvent hg ha hr
  apply ContinuousLinearMap.ext
  intro x
  apply couple_ext
  intro y
  change couple y (G x + (k:ℂ)^2 • R (A (G x))) = couple y (R x)
  calc
    _ = couple x (G (y + (k:ℂ)^2 • A (R y))) := by
      rw [map_add,map_smul,couple_add,couple_add,couple_scale,couple_scale,
        hg y x,hr' y (A (G x)),couple_symm (A (G x)) (R y),ha (R y) (G x),
        couple_symm (G x) (A (R y)),hg (A (R y)) x]
    _ = couple x (R y) := congrArg (couple x) (hr y).symm
    _ = _ := hr' x y

theorem outgoing_unique {k : ℝ} (hk : 0 < k)
    {H : Profile} (d : Relations H) (h : Nicholson H)
    {M : ℝ} (hm : 0 ≤ M) {n : Plane → ℝ} (hn : MaterialBound M n)
    {R T : MapB} (hr : OutgoingVolume H k n R) (ht : OutgoingVolume H k n T) :
    R = T := by
  obtain ⟨a,A,ha,_,hA,_⟩ := material_operator hm hn
  obtain ⟨G,hG⟩ := unit_free d h hk
  have h₀ := kernel_reciprocal d h hk hG
  have h₁ := symmetric_multiplier hA
  have h₂ := resolve_kernel hk hG ha hA hr
  have h₃ := resolve_kernel hk hG ha hA ht
  apply ContinuousLinearMap.ext
  intro x
  have he : R x - T x = G ((k:ℂ)^2 • A (R x - T x)) := by
    calc
      _ = G (x + (k:ℂ)^2 • A (R x)) - G (x + (k:ℂ)^2 • A (T x)) :=
        congrArg₂ (fun a b ↦ a-b) (h₂ x) (h₃ x)
      _ = _ := by rw [← map_sub,add_sub_add_left_eq_sub,← smul_sub,← map_sub]
  have h₄ (y : Bulk) :
      R (y - (k:ℂ)^2 • A (G y)) = G y := by
    have h₅ := congrArg (fun P : MapB ↦ P y) (recovered_full h₀ h₁ h₂)
    change G y + (k:ℂ)^2 • R (A (G y)) = R y at h₅
    rw [map_sub,map_smul,← h₅,add_sub_cancel_right]
  have hz := h₄ ((k:ℂ)^2 • A (R x - T x))
  rw [← he,sub_self,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

#print axioms material_operator
#print axioms actual_distance
#print axioms resolve_kernel
#print axioms reciprocal_resolvent
#print axioms correction_apply
#print axioms recovered_eq
#print axioms recovered_full
#print axioms outgoing_unique

end Helmholtz.Optimality.AngularParity.Disk.Wide
end

import NextB2Dual

/-! A simultaneous linear representative. Sending each incoming
Lp class to its canonical representative does not give a pointwise
linear map. Project away the subspace of null functions once.
No measurability of the projection as an operator is needed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter
set_option maxHeartbeats 2000000

def nullSpace : Submodule ℝ SpectrumE where
  carrier := {f | f =ᵐ[volume] (0 : SpectrumE)}
  zero_mem' := by
    change (0:SpectrumE) =ᵐ[volume] (0:SpectrumE)
    exact EventuallyEq.rfl
  add_mem' := by
    intro f g hf hg
    change f =ᵐ[volume] (0:SpectrumE) at hf
    change g =ᵐ[volume] (0:SpectrumE) at hg
    change f+g =ᵐ[volume] (0:SpectrumE)
    simpa using hf.add hg
  smul_mem' := by
    intro r f hf
    change f =ᵐ[volume] (0:SpectrumE) at hf
    change r • f =ᵐ[volume] (0:SpectrumE)
    filter_upwards [hf] with x hx
    simp [hx]

def nullId : nullSpace →ₗ[ℝ] nullSpace := LinearMap.id

def projectNull : SpectrumE →ₗ[ℝ] nullSpace :=
  Classical.choose nullId.exists_extend

theorem projectNull_eq (f : nullSpace) : projectNull f.val = f :=
  LinearMap.congr_fun (Classical.choose_spec
    nullId.exists_extend) f

def represent : SpectrumE →ₗ[ℝ] SpectrumE :=
  LinearMap.id - nullSpace.subtype.comp projectNull

theorem represent_ae (f : SpectrumE) : represent f =ᵐ[volume] f := by
  have h : (projectNull f).val =ᵐ[volume] (0:SpectrumE) := (projectNull f).property
  filter_upwards [h] with x hx
  change f x - (projectNull f).val x = f x
  rw [hx,Pi.zero_apply,sub_zero]

theorem represent_congr {f g : SpectrumE} (h : f =ᵐ[volume] g) :
    represent f = represent g := by
  have hz : f-g ∈ nullSpace := by
    change (f-g) =ᵐ[volume] (0:SpectrumE)
    filter_upwards [h] with x hx
    rw [Pi.sub_apply,hx,sub_self,Pi.zero_apply]
  have he : (projectNull (f-g)).val = f-g :=
    congrArg Subtype.val (projectNull_eq ⟨f-g,hz⟩)
  rw [← sub_eq_zero,← map_sub]
  change f-g-(projectNull (f-g)).val = 0
  rw [he,sub_self]

variable {s : Survey} {a : Medium}

theorem pull_int_ae (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (g : InData s.b) :
    ∀ᵐ x ∂diskArea s.b, Integrable (fun θ => g (s.entry a x θ)) circle := by
  let : IsFiniteMeasure (diskArea s.b) := finite_area s.b
  exact ((pull_mem h g).integrable (by norm_num)).prod_right_ae

def rawBack (s : Survey) (a : Medium) (g : InData s.b) :=
  fun x => backC s a g x*outerC s a x

theorem rawBack_eq (s : Survey) (a : Medium) (g : InData s.b) (x : Plane) :
    rawBack s a g x = ((weightOut s a x*angularE s a g x:ℝ):ℂ) := by
  rw [rawBack,backC,outerC,← Complex.ofReal_mul,back,weightOut]
  congr 1
  ring

theorem rawBack_zero (s : Survey) (a : Medium) (g : InData s.b) {x : Plane}
    (hx : s.b ≤ ‖x‖) : rawBack s a g x = 0 := by
  rw [rawBack_eq,weightOut,cut_zero ((mid_lt s).le.trans (s.hb.le.trans hx))]
  simp

theorem rawBack_add (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (u v : InData s.b) :
    rawBack s a (u+v) =ᵐ[volume] rawBack s a u + rawBack s a v := by
  obtain ⟨T,ht⟩ := flight_exists h
  have he : ∀ᵐ x ∂diskArea s.b, angularE s a (u+v) x =
      angularE s a u x + angularE s a v x := by
    filter_upwards [Incoming.Boundary.pull_up ht le_rfl _ (Lp.coeFn_add u v),
      pull_int_ae h u,pull_int_ae h v] with x hx hu hv
    unfold angularE
    rw [← integral_add hu hv]
    exact integral_congr_ae hx
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
  by_cases h : x ∈ Metric.ball (0:Plane) s.b
  · rw [Pi.add_apply,rawBack_eq,rawBack_eq,rawBack_eq,hx h,mul_add,Complex.ofReal_add]
  have hn : s.b ≤ ‖x‖ := by simpa [Metric.mem_ball] using h
  rw [Pi.add_apply,rawBack_zero _ _ _ hn,rawBack_zero _ _ _ hn,rawBack_zero _ _ _ hn,
    zero_add]

theorem rawBack_smul (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (r : ℝ) (u : InData s.b) :
    rawBack s a (r • u) =ᵐ[volume] r • rawBack s a u := by
  obtain ⟨T,ht⟩ := flight_exists h
  have he : ∀ᵐ x ∂diskArea s.b, angularE s a (r • u) x = r*angularE s a u x := by
    filter_upwards [Incoming.Boundary.pull_up ht le_rfl _ (Lp.coeFn_smul r u)] with x hx
    unfold angularE
    rw [← integral_const_mul]
    exact integral_congr_ae hx
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp he] with x hx
  by_cases h : x ∈ Metric.ball (0:Plane) s.b
  · rw [Pi.smul_apply,rawBack_eq,rawBack_eq,hx h,Complex.real_smul,
      ← Complex.ofReal_mul,mul_left_comm]
  have hn : s.b ≤ ‖x‖ := by simpa [Metric.mem_ball] using h
  rw [Pi.smul_apply,rawBack_zero _ _ _ hn,rawBack_zero _ _ _ hn,smul_zero]

def liftBack (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) : InData s.b →ₗ[ℝ] SpectrumE where
  toFun g := represent (rawBack s a g)
  map_add' u v := (represent_congr (rawBack_add h u v)).trans (map_add _ _ _)
  map_smul' r u := (represent_congr (rawBack_smul h r u)).trans (map_smul _ _ _)

theorem liftBack_ae (h : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) (g : InData s.b) :
    liftBack h g =ᵐ[volume] rawBack s a g := represent_ae _

end Helmholtz.Simple.Upper.HalfOrder
end

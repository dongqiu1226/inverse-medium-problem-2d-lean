import FinishDCross

/-! The two angular variables in Lemma 4.6. A complex multiplier
contributes a minus sign in each of the two angular rows of M.
Join the rows before taking the operator norm, keeping the actual
Bochner representatives for the full product kernel. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ComplexConjugate InnerProduct Real Topology
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.AngularRows (Represents)
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 2048

variable {χ : ℝ → ℝ} {a b h C : ℝ} {X Y W : FieldPair}
    {r s t : ResolvingRows} {K L : SpatialKernel} {P Q : LongChain.Op}

theorem left_tensor (u v w : CircleL2) :
    tensorVector (u - Complex.I • v) w =
      tensorVector u w - Complex.I • tensorVector v w := by
  have test (x y : CircleL2) :
      inner ℂ (tensorVector x y) (tensorVector (u - Complex.I • v) w -
        (tensorVector u w - Complex.I • tensorVector v w)) = 0 := by
    simp only [inner_sub_right,inner_smul_right,tensor_inner]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_left,inner_smul_left,test,test,test]
  simp

theorem right_tensor (u v w : CircleL2) :
    tensorVector w (u - Complex.I • v) =
      tensorVector w u - Complex.I • tensorVector w v := by
  have test (x y : CircleL2) :
      inner ℂ (tensorVector x y) (tensorVector w (u - Complex.I • v) -
        (tensorVector w u - Complex.I • tensorVector w v)) = 0 := by
    simp only [inner_sub_right,inner_smul_right,tensor_inner]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_left,inner_smul_left,test,test,test]
  simp

def Combined (χ : ℝ → ℝ) (X Y W : FieldPair) :=
  ∀ z, bandProfile χ W z = bandProfile χ X z - Complex.I • bandProfile χ Y z

theorem first : Combined χ (r,t) (s,t) (rowJoin r s,t) := by
  intro z
  simp only [bandProfile,angularPair,rowJoin,left_tensor,smul_sub]
  rw [smul_comm _ Complex.I,smul_comm _ Complex.I]

theorem second : Combined χ (t,r) (t,s) (t,rowJoin r s) := by
  intro z
  simp only [bandProfile,angularPair,rowJoin,right_tensor,smul_sub]
  rw [smul_comm _ Complex.I,smul_comm _ Complex.I]

def MeasuredAt (a b h C : ℝ) (χ : ℝ → ℝ) (X : FieldPair) :=
  ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ X M ∧ ‖M‖ ≤ C*h

theorem MeasuredAt.double (hx : MeasuredAt a b h C χ X) :
    MeasuredAt a b h (C+C) χ X := by
  obtain ⟨M,hm,hc⟩ := hx
  refine ⟨M,hm,?_⟩
  rw [add_mul]
  exact hc.trans (le_add_of_nonneg_right ((norm_nonneg M).trans hc))

theorem MeasuredAt.combine (hx : MeasuredAt a b h C χ X) (hy : MeasuredAt a b h C χ Y)
    (hz : Combined χ X Y W) : MeasuredAt a b h (C+C) χ W := by
  obtain ⟨M,⟨R,hr,he⟩,hm⟩ := hx
  obtain ⟨N,⟨S,hs,hf⟩,hn⟩ := hy
  let V := adjoint M - (conj Complex.I) • adjoint N
  refine ⟨adjoint V,⟨fun x => R x - Complex.I • S x,?_,?_⟩,?_⟩
  · rw [adjoint_adjoint]
    intro u
    filter_upwards [hr u,hs u,Lp.coeFn_sub ((adjoint M) u)
      (conj Complex.I • (adjoint N) u),Lp.coeFn_smul (conj Complex.I) ((adjoint N) u)]
      with x hx hy h₁ h₂
    rw [show V u = adjoint M u - conj Complex.I • adjoint N u from rfl,
      h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,hx,hy,inner_sub_left,inner_smul_left]
  · intro x
    filter_upwards [he x,hf x,Lp.coeFn_sub (R x) (Complex.I • S x),
      Lp.coeFn_smul Complex.I (S x)] with E h₁ h₂ h₃ h₄
    rw [h₃,Pi.sub_apply,h₄,Pi.smul_apply,h₁,h₂,hz]
  rw [LinearIsometryEquiv.norm_map,add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_conj,Complex.norm_I,one_mul,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact add_le_add hm hn

/-- Keep separate bounds on both measurements and on the exact short
operator. This avoids losing powers of h when complexifying both ends. -/
structure Entry (a b h C : ℝ) (χ : ℝ → ℝ) (X Y : FieldPair)
    (Q : LongChain.Op) (K : SpatialKernel) : Prop where
  out : MeasuredAt a b h C χ X
  inp : MeasuredAt a b h C χ Y
  act : kernelAction Q K
  bound : ‖Q‖ ≤ C

def splice {E : Type*} [Sub E] [SMul ℂ E] (z : ℂ) (p q : E) := p - z • q

theorem splice_act {z : ℂ} (hp : kernelAction P K) (hq : kernelAction Q L) :
    kernelAction (splice z P Q) (splice z K L) :=
  subtract_kernel hp (scale_kernel hq z)

theorem splice_bound {z : ℂ} (hz : ‖z‖ = 1) (hp : ‖P‖ ≤ C) (hq : ‖Q‖ ≤ C) :
    ‖splice z P Q‖ ≤ C+C := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,hz,one_mul]
  exact add_le_add hp hq

theorem Entry.left {U : FieldPair} (hp : Entry a b h C χ X U P K)
    (hq : Entry a b h C χ Y U Q L) (hw : Combined χ X Y W) :
    Entry a b h (C+C) χ W U (splice (-Complex.I) P Q) (splice (-Complex.I) K L) :=
  ⟨hp.out.combine hq.out hw,hp.inp.double,splice_act hp.act hq.act,
    splice_bound (by rw [norm_neg,Complex.norm_I]) hp.bound hq.bound⟩

theorem Entry.right {U : FieldPair} (hp : Entry a b h C χ U X P K)
    (hq : Entry a b h C χ U Y Q L) (hw : Combined χ X Y W) :
    Entry a b h (C+C) χ U W (splice Complex.I P Q) (splice Complex.I K L) :=
  ⟨hp.out.double,hp.inp.combine hq.inp hw,splice_act hp.act hq.act,
    splice_bound Complex.norm_I hp.bound hq.bound⟩

def Estimate (a b h D : ℝ) (χ : ℝ → ℝ) (X Y : FieldPair)
    (Q : LongChain.Op) (K : SpatialKernel) :=
  ∃ M N : Signal →L[ℂ] BandData a b,
    measuresRows χ X M ∧ measuresRows χ Y N ∧ ‖M‖ ≤ D*h ∧ ‖N‖ ≤ D*h ∧
    kernelAction (gramOperator h M N) (productKernel a b h χ X Y) ∧
    kernelAction (gramOperator h M N - Q) (fun x y => productKernel a b h χ X Y x y - K x y) ∧
    ‖gramOperator h M N‖ + ‖gramOperator h M N - Q‖ ≤ D

def price (C : ℝ) := 2*C*C+C

theorem Entry.estimate (e : Entry a b h C χ X Y Q K) (hh : 0 < h) :
    Estimate a b h (price C) χ X Y Q K := by
  obtain ⟨M,hm,ho⟩ := e.out
  obtain ⟨N,hn,hi⟩ := e.inp
  have hC := (norm_nonneg Q).trans e.bound
  have hs : C*h ≤ (4*π*h)*C := by
    rw [mul_assoc,mul_comm h C]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
  have hp : C*h ≤ price C*h := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2*C*C)) hh.le
  have hg := gram_acts hh hm hn
  exact ⟨M,N,hm,hn,ho.trans hp,hi.trans hp,hg,subtract_kernel hg e.act,
    (cross_norm hh hC hC hm hn hg (ho.trans hs) (hi.trans hs) e.bound).2⟩

#print axioms MeasuredAt.combine
#print axioms Entry.estimate
end Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
end

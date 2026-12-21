import HourAAuxiliary

/-!
The operator calculus in the proof of Proposition 4.1. The L¹ masses
of the two majorants are uniform, respectively of order one and h.
Only the pointwise ceiling J is allowed to diverge at small h.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter LongChain
open EscapeGraph (integralRep)

structure Envelope (h C : ℝ) where
  p : Plane → ℝ
  q : Plane → ℝ
  J : ℝ
  jpos : 0 ≤ J
  cont : Continuous p
  cont' : Continuous q
  pos : ∀ u, 0 ≤ p u
  first : ∀ u, ‖u‖ * p u ≤ q u
  ceiling : ∀ u, p u ≤ J
  ceiling' : ∀ u, q u ≤ J
  finite : Integrable p
  finite' : Integrable q
  mass : (∫ u, p u) ≤ C
  mass' : (∫ u, q u) ≤ C*h

variable {h C : ℝ}

theorem Envelope.nonneg (E : Envelope h C) (u : Plane) : 0 ≤ E.q u :=
  (mul_nonneg (norm_nonneg _) (E.pos u)).trans (E.first u)

def ActsBy (W : Op) (w : Plane → ℂ) : Prop :=
  ∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane), W f x = w x * f x

theorem ActsBy.bound {W : Op} {w : Plane → ℂ} (hw : ActsBy W w)
    (hc : 0 ≤ C) (hb : ∀ x, ‖w x‖ ≤ C) : ‖W‖ ≤ C := by
  refine W.opNorm_le_bound hc ?_
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

theorem Envelope.bound (E : Envelope h C) (hc : 0 < C)
    {T : Op} {K : Plane → Plane → ℂ}
    (hk : Continuous (Function.uncurry K)) (ht : integralRep T K)
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y)) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hc.le ?_
  intro v
  exact difference_schur K hk E.p E.finite hp hc E.mass v (T v)
    ((ht v).mono fun _ hx => hx.2)

/-- The commutator loss follows from the first absolute moment and the
Lipschitz bound, including on nonintegrable L² inputs. -/
theorem Envelope.commutator (E : Envelope h C) (hc : 0 < C) (hh : 0 < h)
    {P W : Op} {K : Plane → Plane → ℂ} {w : Plane → ℂ}
    (hk : Continuous (Function.uncurry K)) (ht : integralRep P K)
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y))
    (hw : ActsBy W w) (hwc : Continuous w)
    (lip : ∀ x y, ‖w y - w x‖ ≤ C*‖x-y‖) :
    ‖P.comp W - W.comp P‖ ≤ C^2*h := by
  let L := fun x y => K x y * (w y-w x)
  have hl : Continuous (Function.uncurry L) := hk.mul
    ((hwc.comp continuous_snd).sub (hwc.comp continuous_fst))
  have hm (x y : Plane) : ‖L x y‖ ≤ C*E.q (x-y) := by
    unfold L
    rw [norm_mul]
    calc
      _ ≤ E.p (x-y) * (C*‖x-y‖) :=
        mul_le_mul (hp _ _) (lip _ _) (norm_nonneg _) (E.pos _)
      _ = C*(‖x-y‖*E.p (x-y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (E.first _) hc.le
  have hm' : (∫ u, C*E.q u) ≤ C^2*h := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left E.mass' hc.le).trans_eq (by ring)
  refine (P.comp W - W.comp P).opNorm_le_bound (by positivity) ?_
  intro v
  refine difference_schur L hl _ (E.finite'.const_mul C) hm (by positivity)
    hm' v _ ?_
  filter_upwards [Lp.coeFn_sub (P.comp W v) (W.comp P v),ht (W v),hw (P v),ht v]
    with x hx hy hz hu
  rw [ContinuousLinearMap.sub_apply,hx,Pi.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hy.2,hz,hu.2,← integral_const_mul,← integral_sub hy.1 (hu.1.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hw v] with y hwy
  rw [hwy]
  unfold L
  ring

/-- The overlap between the shell and the complement of the spatial
plateau has a first-order gain. This is stronger than the order 3/4
required in the finite recursion. -/
theorem Envelope.spatial (E : Envelope h C) (hc : 0 < C) (hh : 0 < h)
    {T V : Op} {K : Plane → Plane → ℂ} {θ : Plane → ℂ}
    (hk : Continuous (Function.uncurry K)) (ht : integralRep T K)
    (hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y))
    (htheta : ActsBy V θ) (hθ : Continuous θ)
    (hb : ∀ x, ‖1-θ x‖ ≤ 1) (hone : ∀ x, ‖x‖ ≤ 4/3 → θ x = 1)
    {v : Signal} (hv : realTest v) :
    ‖T v - V (T v)‖ ≤ 57*C*h*‖v‖ := by
  let ψ : Plane → ℝ := fun y => min 1 (max 0 (25-19*‖y‖))
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hψ₀ (y : Plane) : 0 ≤ ψ y := le_min zero_le_one (le_max_left _ _)
  have hψ₁ (y : Plane) : ψ y ≤ 1 := min_le_left _ _
  have hψeq (y : Plane) (hy : ‖y‖ ≤ 5/4) : ψ y = 1 := by
    unfold ψ
    exact min_eq_left (le_trans (by linarith : 1 ≤ 25-19*‖y‖) (le_max_right _ _))
  let L := fun x y => (1-θ x)*K x y*(ψ y:ℂ)
  have hl : Continuous (Function.uncurry L) :=
    ((continuous_const.sub (hθ.comp continuous_fst)).mul hk).mul
      (Complex.continuous_ofReal.comp (hψ.comp continuous_snd))
  have hm (x y : Plane) : ‖L x y‖ ≤ 57*E.q (x-y) := by
    by_cases hx : ‖x‖ ≤ 4/3
    · unfold L
      rw [hone x hx,sub_self,zero_mul,zero_mul,norm_zero]
      exact mul_nonneg (by norm_num) (E.nonneg _)
    by_cases hy : 25/19 ≤ ‖y‖
    · have hz : ψ y = 0 := by
        unfold ψ
        rw [max_eq_left (by linarith : 25-19*‖y‖ ≤ 0),min_eq_right zero_le_one]
      unfold L
      simp only [hz,Complex.ofReal_zero,mul_zero,norm_zero]
      exact mul_nonneg (by norm_num) (E.nonneg _)
    have hd : 1 ≤ 57*‖x-y‖ := by linarith [norm_sub_norm_le x y]
    unfold L
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (hψ₀ y)]
    calc
      _ ≤ E.p (x-y) := (mul_le_of_le_one_right (by positivity) (hψ₁ y)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans (hp x y))
      _ ≤ (57*‖x-y‖)*E.p (x-y) := le_mul_of_one_le_left (E.pos _) hd
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (E.first _) (by norm_num)
  have hm' : (∫ u, 57*E.q u) ≤ 57*C*h := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left E.mass' (by norm_num : (0:ℝ) ≤ 57)).trans_eq (by ring)
  refine difference_schur L hl _ (E.finite'.const_mul 57) hm (by positivity) hm' v _ ?_
  filter_upwards [Lp.coeFn_sub (T v) (V (T v)),htheta (T v),ht v] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz.2,← integral_const_mul,← integral_sub hz.1 (hz.1.const_mul _)]
  apply integral_congr_ae
  filter_upwards [hv.2.2] with y hyy
  unfold L
  rcases le_total ‖y‖ (5/4) with h|h
  · rw [hψeq y h,Complex.ofReal_one]; ring
  · simp [hyy h]

/-- The scalar majorant for the error of left composition. Two first
moments are needed, one at each of the integration distances. -/
def Envelope.loss (E : Envelope h C) (t : Plane) :=
  2*C*(∫ u, E.q u * E.p (t-u)) + C*(∫ u, E.p u * E.q (t-u))

theorem Envelope.loss_mass (E : Envelope h C) (hh : 0 < h) (hc : 0 < C) :
    Integrable E.loss ∧ (∫ t, E.loss t) ≤ 3*C^3*h := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi : Integrable (fun t => ∫ u, E.q u * E.p (t-u)) :=
    E.finite'.integrable_convolution L E.finite
  have hj : Integrable (fun t => ∫ u, E.p u * E.q (t-u)) :=
    E.finite.integrable_convolution L E.finite'
  have hi' : (∫ t, ∫ u, E.q u * E.p (t-u)) = (∫ u, E.q u)*(∫ u, E.p u) :=
    integral_convolution L E.finite' E.finite
  have hj' : (∫ t, ∫ u, E.p u * E.q (t-u)) = (∫ u, E.p u)*(∫ u, E.q u) :=
    integral_convolution L E.finite E.finite'
  refine ⟨(hi.const_mul (2*C)).add (hj.const_mul C),?_⟩
  unfold loss
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    hi',hj']
  have hp : 0 ≤ ∫ u, E.p u := integral_nonneg (fun u => E.pos u)
  have hq : 0 ≤ ∫ u, E.q u := integral_nonneg (fun u => E.nonneg u)
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul E.mass' E.mass hp (by positivity))
      (by positivity : 0 ≤ 2*C))
    (mul_le_mul_of_nonneg_left (mul_le_mul E.mass E.mass' hq hc.le) hc.le)).trans_eq (by ring)

theorem Envelope.loss_formula (E : Envelope h C) (t : Plane) :
    Integrable (fun u => 2*C*(E.q u * E.p (t-u)) + C*(E.p u * E.q (t-u))) ∧
    E.loss t = ∫ u, 2*C*(E.q u * E.p (t-u)) + C*(E.p u * E.q (t-u)) := by
  have hi : Integrable (fun u => E.q u * E.p (t-u)) := by
    refine (E.finite'.mul_const E.J).mono_nonneg
      (E.cont'.mul (E.cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (E.nonneg _) (E.pos _)) ?_
    filter_upwards with u
    exact mul_le_mul_of_nonneg_left (E.ceiling _) (E.nonneg _)
  have hj : Integrable (fun u => E.p u * E.q (t-u)) := by
    refine (E.finite.mul_const E.J).mono_nonneg
      (E.cont.mul (E.cont'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (E.pos _) (E.nonneg _)) ?_
    filter_upwards with u
    exact mul_le_mul_of_nonneg_left (E.ceiling' _) (E.pos _)
  refine ⟨(hi.const_mul _).add (hj.const_mul _),?_⟩
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  rfl

/-- A common envelope for two position-dependent convolution kernels.
The derivative estimate is only in the left spatial variable. -/
structure Profiles (E : Envelope h C) where
  d : Plane → Plane → ℂ
  a : Plane → Plane → ℂ
  w : Plane → ℂ
  dc : Continuous (Function.uncurry d)
  ac : Continuous (Function.uncurry a)
  wc : Continuous w
  db : ∀ x u, ‖d x u‖ ≤ E.p u
  ab : ∀ x u, ‖a x u‖ ≤ E.p u
  wb : ∀ x, ‖w x‖ ≤ C
  da : ∀ x y u, ‖a y u - a x u‖ ≤ ‖x-y‖*E.p u
  dw : ∀ x y, ‖w y - w x‖ ≤ C*‖x-y‖

namespace Profiles

variable {E : Envelope h C} (A : Profiles E)

def difference (x y u : Plane) :=
  A.d x u * (A.a (x-u) (x-u-y) * A.w y - A.a x (x-u-y) * A.w x)

def errorKernel (x y : Plane) := ∫ u, A.difference x y u

theorem difference_rough (x y u : Plane) :
    ‖A.difference x y u‖ ≤ E.p u * (E.J*C + E.J*C) := by
  have hk (v : Plane) : ‖A.a v (x-u-y)‖ ≤ E.J := (A.ab _ _).trans (E.ceiling _)
  unfold difference
  rw [norm_mul]
  refine mul_le_mul (A.db _ _) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (E.pos _)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (hk _) (A.wb _) (norm_nonneg _) E.jpos)
    (mul_le_mul (hk _) (A.wb _) (norm_nonneg _) E.jpos)

theorem difference_fine (hc : 0 < C) (x y u : Plane) :
    ‖A.difference x y u‖ ≤
      2*C*(E.q u * E.p (x-y-u)) + C*(E.p u * E.q (x-y-u)) := by
  let t := x-u-y
  have ht : x-y-u = t := by unfold t; abel
  have hsub : ‖x-y‖ ≤ ‖u‖ + ‖t‖ := by
    have hs : u+t = x-y := by unfold t; abel
    simpa only [hs] using norm_add_le u t
  have he : A.a (x-u) t * A.w y - A.a x t * A.w x =
      (A.a (x-u) t - A.a x t)*A.w y + A.a x t*(A.w y-A.w x) := by ring
  have h₁ : ‖A.a (x-u) t - A.a x t‖ ≤ ‖u‖*E.p t := by
    simpa using A.da x (x-u) t
  have h₂ : ‖A.w y-A.w x‖ ≤ C*(‖u‖+‖t‖) :=
    (A.dw x y).trans (mul_le_mul_of_nonneg_left hsub hc.le)
  rw [ht]
  change ‖A.d x u * (A.a (x-u) t * A.w y - A.a x t * A.w x)‖ ≤ _
  rw [norm_mul,he]
  have ht' := E.pos t
  calc
    _ ≤ E.p u * (‖u‖*E.p t*C + E.p t*(C*(‖u‖+‖t‖))) := by
      refine mul_le_mul (A.db _ _) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (E.pos _)
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul h₁ (A.wb y) (norm_nonneg _) (by positivity))
        (mul_le_mul (A.ab _ _) h₂ (norm_nonneg _) ht')
    _ = 2*C*((‖u‖*E.p u)*E.p t) + C*(E.p u*(‖t‖*E.p t)) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (E.first u) ht') (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (E.first t) (E.pos u)) hc.le)

theorem error_bound (hc : 0 < C) (x y : Plane) :
    ‖A.errorKernel x y‖ ≤ E.loss (x-y) := by
  obtain ⟨hi,he⟩ := E.loss_formula (x-y)
  rw [he]
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall (A.difference_fine hc x y))

theorem difference_cont :
    Continuous (fun p : (Plane × Plane) × Plane => A.difference p.1.1 p.1.2 p.2) := by
  have hd := A.dc
  have ha := A.ac
  have hw := A.wc
  unfold difference
  exact (hd.comp (by fun_prop : Continuous (fun p : (Plane × Plane) × Plane => (p.1.1,p.2)))).mul
    (((ha.comp (by fun_prop : Continuous (fun p : (Plane × Plane) × Plane =>
      (p.1.1-p.2,p.1.1-p.2-p.1.2)))).mul (hw.comp (by fun_prop : Continuous
      (fun p : (Plane × Plane) × Plane => p.1.2)))).sub
    ((ha.comp (by fun_prop : Continuous (fun p : (Plane × Plane) × Plane =>
      (p.1.1,p.1.1-p.2-p.1.2)))).mul (hw.comp (by fun_prop : Continuous
      (fun p : (Plane × Plane) × Plane => p.1.1)))))

theorem error_cont : Continuous (Function.uncurry A.errorKernel) := by
  exact continuous_of_dominated
    (F := fun p : Plane × Plane => A.difference p.1 p.2)
    (fun p => (A.difference_cont.comp
      ((continuous_const (y := p)).prodMk continuous_id)).aestronglyMeasurable)
    (fun p => Eventually.of_forall (A.difference_rough p.1 p.2))
    (E.finite.mul_const (E.J*C+E.J*C))
    (Eventually.of_forall fun u => A.difference_cont.comp
      (continuous_id.prodMk (continuous_const (y := u))))

end Profiles
end Helmholtz.Nontrapping.ShellGain
end

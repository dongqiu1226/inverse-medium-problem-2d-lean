import WFC1FinishSchwartz

/-! [Z], Chapter 4. Specify the full-space Weyl action on Schwartz
functions and its restriction to a disk. The adjoint is proved from
the real symbol and the symmetry of the Wigner pairing. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff SchwartzMap
namespace Helmholtz.Instability.P1HS.Cone.SchwartzDisk
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

def crossTerm (f g : Wave) (z y : ℂ) :=
  conj (f (z - (2:ℝ)⁻¹ • y)) * g (z + (2:ℝ)⁻¹ • y)

def crossWigner (f g : Wave) (z : ℂ) (t : ℝ) (ξ : ℂ) :=
  oscillatory t (crossTerm f g z) ξ

theorem cross_conj (f g : Wave) (z : ℂ) (t : ℝ) (ξ : ℂ) :
    conj (crossWigner f g z t ξ) = crossWigner g f z t ξ := by
  rw [crossWigner,crossWigner,oscillatory,oscillatory,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [plane,osc,crossTerm]
  simp only [map_mul,starRingEnd_self_apply,smul_neg,sub_neg_eq_add,← sub_eq_add_neg,
    ← Complex.exp_conj,Complex.conj_ofReal,inner_neg_left]
  simp [neg_div,mul_comm]
  left
  congr 1
  ring

theorem pair_conj (f g : Wave) : conj (pair f g) = pair g f := by
  rw [pair,pair,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp [mul_comm])

/-- The Weyl convention on the whole plane. Real symbols have a
Hermitian pairing, a property derived below. -/
structure PlaneConvention (R : Action) : Prop where
  wigner : ∀ t : ℝ, 0 < t → ∀ a, Class orderTwo a → ∀ f g : Wave,
    pair f (R t a g) =
      (((2*π*t:ℝ)^2)⁻¹:ℝ) • ∫ z, ∫ ξ, (a (z,ξ):ℂ) * crossWigner f g z t ξ
  free : ∀ t : ℝ, 0 < t → ∀ g : Wave, ∀ z,
    R t kineticSymbol g z = kinetic t g z
  position : ∀ t : ℝ, 0 < t → ∀ v : ℂ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    ∀ g : Wave, ∀ z, R t (fun p => v p.1) g z = (v z:ℂ) * g z

/-- The column of a product is restricted only after the
composition on the whole plane. -/
structure Compression (R : Action) (A : Op ℂ DiskOp) (P D : CompOp ℂ DiskOp) : Prop where
  single : ∀ t : ℝ, 0 < t → ∀ a, Class (fun _ => 1) a → ∀ f : CompactTest,
    realOp A t a (insertTest f) = cut (R t a (asTest f))
  double : ∀ t : ℝ, 0 < t → ∀ a b, Class orderMinusTwo a → Class orderTwo b →
    ∀ f : CompactTest,
      P t b a (insertTest f) = cut (R t b (R t a (asTest f))) ∧
      D t a b (insertTest f) = cut (R t a (R t b (asTest f)))

def Realization (A : Op ℂ DiskOp) (P D : CompOp ℂ DiskOp) :=
  ∃ R : Action, PlaneConvention R ∧ Compression R A P D

variable {A : Op ℂ DiskOp} {P D : CompOp ℂ DiskOp} {R : Action}
    {t : ℝ} {a b : Slice ℂ}

theorem PlaneConvention.symmetric (c : PlaneConvention R) (ht : 0 < t)
    (ha : Class orderTwo a) (f g : Wave) : pair (R t a f) g = pair f (R t a g) := by
  rw [← pair_conj,c.wigner _ ht _ ha,c.wigner _ ht _ ha,Complex.real_smul,
    Complex.real_smul,map_mul,Complex.conj_ofReal,← integral_conj]
  simp_rw [← integral_conj,map_mul,Complex.conj_ofReal,cross_conj]

theorem Realization.uncut (h : Realization A P D) : UncutPairing A := by
  obtain ⟨S,c,r⟩ := h
  intro s hs q hq f g
  rw [r.single _ hs _ hq,pairing,c.wigner _ hs _ (order_two hq)] <;> rfl

theorem compressed_dual (c : PlaneConvention R) (r : Compression R A P D) (ht : 0 < t)
    (ha : Class orderMinusTwo a) (hb : Class orderTwo b) :
    (D t a b)† = P t b a := by
  apply ContinuousLinearMap.ext
  refine congrFun (test_dense.equalizer ((D t a b)†).continuous (P t b a).continuous ?_)
  funext g
  apply test_eq test_dense
  intro f
  simp only [Function.comp_apply]
  rw [adjoint_inner_right,(r.double t ht a b ha hb f).2,(r.double t ht a b ha hb g).1,
    pairing_left,pairing,c.symmetric ht (order_two (order_zero ha)),c.symmetric ht hb]

#print axioms Realization.uncut
#print axioms compressed_dual
end Helmholtz.Instability.P1HS.Cone.SchwartzDisk
end

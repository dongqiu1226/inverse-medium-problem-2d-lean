import HourACompose

/-!
Section 4. Combine a finite collection of short and long branches at
one scale. The operators D, W and L are parameters since their uniform
locality is used when the scale and the patch vary. The intermediate
short and principal operators may be chosen separately for every scale.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Set LongChain
open EscapeGraph (integralRep IndexedOffGraph Triple)
open scoped ContDiff

variable {n : ℕ} {a b h C : ℝ}

/-- The splitting is expressed by subtraction. The long branch L is
the piece with the spatial restrictions inserted. Consequently the
short error also includes the negligible complementary part. -/
structure PatchSlice (T P D W : Op) (L : Fin n → Op) (h C : ℝ) where
  env : Envelope h C
  Z : Profiles env
  t : Plane → ℂ
  θ : Plane → ℂ
  p : Plane → Plane → ℂ
  V : Op
  full : Fin n → Op
  principal : Fin n → Op
  drep : integralRep D (fun x y => Z.d x (x-y))
  wrep : ActsBy W Z.w
  trep : integralRep T (fun x y => t (x-y))
  vrep : ActsBy V θ
  prep : integralRep P p
  qrep : integralRep (∑ j, principal j) (fun x y => Z.a x (x-y))
  elliptic : Z.SymbolInverse t θ
  tc : Continuous t
  tp : ∀ u, ‖t u‖ ≤ env.p u
  pc : Continuous (Function.uncurry p)
  pp : ∀ x y, ‖p x y‖ ≤ env.p (x-y)
  θc : Continuous θ
  θb : ∀ x, ‖1-θ x‖ ≤ 1
  θone : ∀ x, ‖x‖ ≤ 4/3 → θ x = 1
  short : ∀ j, ‖(full j-L j)-principal j‖ ≤ C*h^(3/4:ℝ)
  bounded : ∀ j, ‖L j‖ ≤ C
  localize : ∀ j, ‖L j - (L j).comp P‖ ≤ C*h

def returnOp (D W : Op) (L : Fin n → Op) :=
  D.comp ((∑ j, L j).comp W)

def patchB (C : ℝ) (n : ℕ) := 1 + C + (n:ℝ)*C + C^2

def patchK (C : ℝ) (n : ℕ) :=
  2*(patchB C n)^3 + (n:ℝ)*C^2 + (57*C + 3*C^3 + (n:ℝ)*C^3)

theorem patchB_pos (hc : 0 < C) (n : ℕ) : 0 < patchB C n := by
  unfold patchB
  positivity

theorem patchK_pos (hc : 0 < C) (n : ℕ) : 0 < patchK C n := by
  have := patchB_pos hc n
  unfold patchK
  positivity

theorem uniform_sum {X : Type*} [NormedAddCommGroup X]
    (f : Fin n → X) {B : ℝ} (hf : ∀ j, ‖f j‖ ≤ B) :
    ‖∑ j, f j‖ ≤ (n:ℝ)*B := by
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j))

namespace PatchSlice
variable {T P D W : Op} {L : Fin n → Op} (s : PatchSlice T P D W L h C)

def Measured (ev : Signal → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ j v, realTest v →
    ‖s.full j (W v)‖ ≤ C*Real.sqrt h*(window (ev v) a b h + qNorm v)

include s in
theorem d_bound (hc : 0 < C) : ‖D‖ ≤ C :=
  s.env.bound hc (K := fun x y => s.Z.d x (x-y)) (s.Z.dc.comp (by fun_prop :
    Continuous (fun p : Plane × Plane => (p.1,p.1-p.2)))) s.drep
    (fun x y => s.Z.db x (x-y))

include s in
theorem w_bound (hc : 0 < C) : ‖W‖ ≤ C := s.wrep.bound hc.le s.Z.wb

include s in
theorem return_bounds (hc : 0 < C) (hh : 0 < h) :
    ‖returnOp D W L‖ ≤ patchK C n ∧
      ‖returnOp D W L - (returnOp D W L).comp P‖ ≤ patchK C n*h := by
  let B := patchB C n
  let U := ∑ j, L j
  have hb : 0 < B := patchB_pos hc n
  have hbc : C ≤ B := by unfold B patchB; linarith [sq_nonneg C,show 0 ≤ (n:ℝ)*C by positivity]
  have hbn : (n:ℝ)*C ≤ B := by unfold B patchB; linarith [sq_nonneg C]
  have hbs : C^2 ≤ B := by unfold B patchB; linarith [show 0 ≤ (n:ℝ)*C by positivity]
  have hk : 2*B^3 ≤ patchK C n := by
    unfold patchK
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hd := (s.d_bound hc).trans hbc
  have hw := (s.w_bound hc).trans hbc
  have hu : ‖U‖ ≤ B := (uniform_sum L s.bounded).trans hbn
  have hcom := (s.env.commutator hc hh s.pc s.prep s.pp s.wrep s.Z.wc s.Z.dw).trans
    (mul_le_mul_of_nonneg_right hbs hh.le)
  have hlin : U - U.comp P = ∑ j, (L j - (L j).comp P) := by
    ext v : 1
    simp only [U,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib]
  have hl : ‖U - U.comp P‖ ≤ B*h := by
    rw [hlin]
    refine (uniform_sum _ s.localize).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbn hh.le
  refine ⟨?_,(localization_loss D U W P hh.le hb.le hd hu hw hl hcom).trans
    (mul_le_mul_of_nonneg_right hk hh.le)⟩
  have hw' := (U.opNorm_comp_le W).trans (mul_le_mul hu hw (norm_nonneg _) hb.le)
  exact (D.opNorm_comp_le _).trans ((mul_le_mul hd hw' (norm_nonneg _) hb.le).trans
    ((show B*(B*B) ≤ 2*B^3 by nlinarith [pow_pos hb 3]).trans hk))

include s in
theorem short_bound (hc : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    {v : Signal} (hv : realTest v) :
    ‖T v - D (∑ j, (s.full j - L j) (W v))‖ ≤ patchK C n*h^(3/4:ℝ)*‖v‖ := by
  let Q := ∑ j, s.principal j
  let F := ∑ j, (s.full j-L j) (W v)
  let Y := D (Q (W v))
  have hsp := s.env.spatial hc hh (K := fun x y => s.t (x-y)) (s.tc.comp (continuous_fst.sub continuous_snd))
    s.trep (fun x y => s.tp (x-y)) s.vrep s.θc s.θb s.θone hv
  have hcomp := s.Z.composition hc hh s.drep s.qrep s.wrep s.trep s.vrep s.elliptic hv
  have hw := (W.le_opNorm v).trans (mul_le_mul_of_nonneg_right (s.w_bound hc) (norm_nonneg _))
  have hdif : F - Q (W v) = (∑ j, ((s.full j-L j)-s.principal j)) (W v) := by
    simp only [F,Q,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply,
      Finset.sum_sub_distrib]
  have hbranch : ‖D F-Y‖ ≤ (n:ℝ)*C^3*h^(3/4:ℝ)*‖v‖ := by
    unfold Y
    rw [← map_sub,hdif]
    have hn := uniform_sum _ s.short
    refine (D.le_opNorm _).trans ?_
    exact (mul_le_mul (s.d_bound hc) (((∑ j, ((s.full j-L j)-s.principal j)).le_opNorm
      (W v)).trans (mul_le_mul hn hw (norm_nonneg _) (by positivity)))
        (norm_nonneg _) hc.le).trans_eq (by ring)
  have hexp : h ≤ h^(3/4:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh hu (by norm_num : (3/4:ℝ) ≤ 1)
  have hfirst : ‖T v-Y‖ ≤ (57*C+3*C^3)*h^(3/4:ℝ)*‖v‖ := by
    have hc' : ‖s.V (T v)-Y‖ ≤ 3*C^3*h*‖v‖ := by rw [norm_sub_rev]; exact hcomp
    refine (norm_sub_le_norm_sub_add_norm_sub (T v) (s.V (T v)) Y).trans
      ((add_le_add hsp hc').trans ?_)
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
      (norm_nonneg _)
  have hk : 57*C+3*C^3+(n:ℝ)*C^3 ≤ patchK C n :=
    le_add_of_nonneg_left (by have := patchB_pos hc n; positivity)
  rw [norm_sub_rev] at hbranch
  refine (norm_sub_le_norm_sub_add_norm_sub (T v) Y (D F)).trans
    ((add_le_add hfirst hbranch).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (norm_nonneg _)

theorem forcing {ev : Signal → ℝ → ℝ}
    (hm : s.Measured ev a b) (hc : 0 < C) (hh : 0 < h) (hu : h ≤ 1)
    {v : Signal} (hv : realTest v) :
    ∃ G E : Signal, T v = G - returnOp D W L v + E ∧
      ‖G‖ ≤ patchK C n*Real.sqrt h*(window (ev v) a b h + qNorm v) ∧
      ‖E‖ ≤ patchK C n*h^(3/4:ℝ)*‖v‖ := by
  refine ⟨D (∑ j, s.full j (W v)),T v-D (∑ j, (s.full j-L j) (W v)),?_,?_,
    s.short_bound hc hh hu hv⟩
  · simp only [returnOp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib,map_sub]
    abel
  · have hq := (norm_nonneg _).trans (qMass_norm v hv.1)
    have hwin := add_nonneg (window_nonneg (ev v) a b h) hq
    have hB := patchB_pos hc n
    have hk : (n:ℝ)*C^2 ≤ patchK C n := by
      unfold patchK
      exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
    refine (D.le_opNorm _).trans ((mul_le_mul (s.d_bound hc)
      (uniform_sum _ (fun j => hm j v hv)) (norm_nonneg _) hc.le).trans ?_)
    calc
      _ = (n:ℝ)*C^2*Real.sqrt h*(window (ev v) a b h + qNorm v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
        (Real.sqrt_nonneg _)) hwin
end PatchSlice

variable {I κ : Type*} [PseudoMetricSpace κ] {d : ℝ}
  {T P : ℝ → Op} {D W : I → ℝ → Op} {L : I → ℝ → Fin n → Op}
  {ev : I → Signal → ℝ → ℝ}

def PatchFamily (T P : ℝ → Op) (D W : I → ℝ → Op) (L : I → ℝ → Fin n → Op)
    (ev : I → Signal → ℝ → ℝ) (a b C d : ℝ) : Prop :=
  ∀ i h, 0 < h → h < d → ∃ s : PatchSlice (T h) (P h) (D i h) (W i h) (L i h) h C,
    s.Measured (ev i) a b

theorem PatchFamily.equation (f : PatchFamily T P D W L ev a b C d) (hc : 0 < C) :
    PatchEquation T P (fun i h => returnOp (D i h) (W i h) (L i h)) ev a b (patchK C n)
      (min d 1) := by
  constructor
  · intro i h hh hs
    obtain ⟨s,_⟩ := f i h hh (lt_min_iff.mp hs).1
    exact s.return_bounds hc hh
  · intro i v hv h hh hs
    obtain ⟨ht,hu⟩ := lt_min_iff.mp hs
    obtain ⟨s,hm⟩ := f i h hh ht
    exact s.forcing hm hc hh hu.le hv

theorem auxiliary_from_patches {near : MediumPair → Prop} {U : AngularFamily}
    (code : Subtype near → κ) (G : Set (Triple κ)) (hk : IsCompact G)
    (w : κ → Plane → ℝ) (hw : Continuous (Function.uncurry w))
    {l r γ : ℝ} (hγ : 0 < γ)
    (bounds : ∀ i x, w i x ∈ Icc l r) (rise : ∀ p ∈ G, 4*γ ≤ EscapeGraph.gain w p)
    {ℓ : ℝ → ℂ} {φ : Plane → ℂ}
    (hT : SymbolOf T (fun ξ => ℓ ‖ξ‖)) (hℓ : AnnularShell ℓ)
    (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ) (hφ₀ : (0:Plane) ∉ tsupport φ)
    (hP : SymbolOf P φ)
    {D W : Subtype near → ℝ → Op} {L : Subtype near → ℝ → Fin n → Op}
    (ha : 0 < a) (hab : a < b) (hc : 0 < C) (hd : 0 < d)
    (f : PatchFamily T P D W L (fun i => U.error i.val) a b C d)
    (off : IndexedOffGraph (q := 1) code G
      (fun i h _ => returnOp (D i h) (W i h) (L i h))) :
    ∃ A B H d₀ : ℝ, 0 < A ∧ A < B ∧ 0 < H ∧ 0 < d₀ ∧
      Auxiliary T (fun i v => near i ∧ realTest v) qNorm U.error A B H d₀ := by
  obtain ⟨A,B,H,d₀,hA,hB,hH,hd₀,haux⟩ :=
    auxiliary_from_graph code G hk w hw hγ bounds rise hT hℓ hφ hφk hφ₀ hP ha hab
      (patchK_pos hc n).le (by positivity : 0 < min d 1) (f.equation hc) off
  exact ⟨A,B,H,d₀,hA,hB,hH,hd₀,fun i v hv => haux ⟨i,hv.1⟩ v hv.2⟩

end Helmholtz.Nontrapping.ShellGain
end

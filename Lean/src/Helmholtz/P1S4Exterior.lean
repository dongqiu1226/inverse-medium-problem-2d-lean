import Helmholtz.P1S4SymbolClosure
import Helmholtz.P1S4TimeSymbol
import Helmholtz.P1S4InnerProducts

/-! Lemma 4.2, C. The Hamiltonian of the bounded clock q((1+p)⁻¹)
has globally bounded velocity even without a momentum restriction.
Its bound is uniform along every admissible smoothing. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff Gradient
namespace Helmholtz.P1S4Exterior

variable {χ : ℝ → ℝ}

def profile (p : Program χ) (r : ℝ) := (p.q r).re

def reciprocal (m : Plane → ℝ) (z : Pair) :=
  m z.1 / (m z.1 + ‖z.2‖^2)

def clockField (p : Program χ) (m : Plane → ℝ) (z : Pair) :=
  let r := reciprocal m z
  (-deriv (profile p) r) • (r^2 • Hamilton m z)

theorem reciprocal_range {m : Plane → ℝ} {z : Pair} (hm : 0 < m z.1) :
    reciprocal m z ∈ Icc 0 1 := by
  unfold reciprocal
  exact ⟨by positivity,div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)⟩

theorem uniform_hamilton {m : Plane → ℝ} {z : Pair} {c A : ℝ}
    (hc : 0 < c) (hm : c ≤ m z.1) (hA : 0 < A) (ha : ‖gradient m z.1‖ ≤ A) :
    ‖(reciprocal m z)^2 • Hamilton m z‖ ≤ 1+c⁻¹+c⁻¹*A := by
  let u := ‖z.2‖
  let v := m z.1
  let r := reciprocal m z
  have hv : 0 < v := hc.trans_le hm
  have hu : 0 ≤ u := norm_nonneg _
  have hd : 0 < v+u^2 := by positivity
  have h₁ : (v+u^2)⁻¹ ≤ c⁻¹ :=
    (inv_le_inv₀ hd hc).mpr (hm.trans (le_add_of_nonneg_right (sq_nonneg _)))
  have h₂ : 2*u / (v+u^2) ≤ 1+c⁻¹ := by
    have h₃ : 2*u ≤ v+u^2+1 := by nlinarith [sq_nonneg (u-1)]
    refine (div_le_div_of_nonneg_right h₃ hd.le).trans ?_
    rw [add_div,div_self hd.ne',one_div]
    exact add_le_add le_rfl h₁
  have h₃ : u^2/(v+u^2)^2 ≤ c⁻¹ := by
    apply le_trans _ h₁
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) hd,one_mul,sq (v+u^2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hv.le) hd.le
  have hp := reciprocal_range (m:=m) (z:=z) hv
  rw [Hamilton,Prod.norm_def]
  simp only [Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  apply max_le
  · rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2/v)]
    change r^2 * (2/v * u) ≤ _
    rw [show r^2 * (2/v * u) = r * (2*u / (v+u^2)) by
      change (v/(v+u^2))^2 * (2/v*u) = v/(v+u^2) * (2*u / (v+u^2))
      field_simp]
    exact ((mul_le_of_le_one_left (by positivity) hp.2).trans h₂).trans
      (le_add_of_nonneg_right (by positivity))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ u^2/v^2)]
  change r^2 * (u^2/v^2 * ‖gradient m z.1‖) ≤ _
  rw [← mul_assoc,show r^2 * (u^2/v^2) = u^2/(v+u^2)^2 by
    change (v/(v+u^2))^2 * (u^2/v^2) = _
    field_simp]
  exact (mul_le_mul h₃ ha (norm_nonneg _) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem clock_speed {m : ℝ → Plane → ℝ} (hm : Smoothing m) (p : Program χ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, 2*‖clockField p (m h) z‖ ≤ b := by
  have hs : ContDiff ℝ 1 (profile p) := Complex.reCLM.contDiff.comp (p.q.smooth _)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hs.continuous_deriv_one.continuousOn
  obtain ⟨c,_,hc,_,h₁⟩ := hm.1
  obtain ⟨A,hA,h₂⟩ := hm.2.2 1 le_rfl
  refine ⟨2*((|C|+1)*(1+c⁻¹+c⁻¹*A)),by positivity,?_⟩
  filter_upwards [h₁,h₂] with h hh hd z
  have hg : ‖gradient (m h) z.1‖ ≤ A := by
    unfold gradient
    rw [LinearIsometryEquiv.norm_map]
    simpa [norm_iteratedFDeriv_one] using hd z.1
  have hz := (hh.2 z.1).1
  have hj := reciprocal_range (m:=m h) (z:=z) (hc.trans_le hz)
  simp only [clockField]
  rw [norm_smul,norm_neg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((hC _ hj).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    (uniform_hamilton hc hz hA hg) (norm_nonneg _) (by positivity)) (by norm_num)

theorem active {m : Plane → ℝ} {z : Pair} (p : Program χ) (hm : 0 < m z.1)
    (ha : ∀ᶠ u in 𝓝 (‖z.2‖^2 / m z.1), u ∈ tsupport p.η) :
    clockField p m z = Hamilton m z := by
  let r := reciprocal m z
  have hr : 0 < r := by unfold r reciprocal; positivity
  have ht : Tendsto (fun y : ℝ => y⁻¹-1) (𝓝 r) (𝓝 (‖z.2‖^2/m z.1)) := by
    have hu : r⁻¹-1 = ‖z.2‖^2/m z.1 := by unfold r reciprocal; rw [inv_div]; field_simp; ring
    rw [←hu]
    exact ((hasDerivAt_inv hr.ne').sub_const 1).continuousAt
  have he : profile p =ᶠ[𝓝 r] fun y => y⁻¹-1 := by
    filter_upwards [ht.eventually ha] with y hy
    rw [profile,p.active _ hy,Complex.ofReal_re]
  change (-deriv (profile p) r) • (r^2 • Hamilton m z) = _
  rw [he.deriv_eq,((hasDerivAt_inv hr.ne').sub_const 1).deriv,neg_neg,
    inv_smul_smul₀ (pow_ne_zero 2 hr.ne')]

#print axioms active
#print axioms reciprocal_range
#print axioms uniform_hamilton
#print axioms clock_speed
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. An expanding exterior wall obtained by
reversing the order and time of the interior walls. The velocity
in this calculation is that of a compact spectral clock. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Principal
open scoped ContDiff
namespace Helmholtz.P1S4Exterior

theorem reverse_square {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hb : ∀ s, f s ∈ Icc (0:ℝ) 1) (hd : deriv (fun s => f s ^ 2) 0 ≤ 0) :
    deriv (fun s => (1-f (-s))^2) 0 ≤ 0 := by
  have ht : deriv f 0 ≤ 0 := by
    rcases (hb 0).1.eq_or_lt with h|h
    · have he : IsLocalMin f 0 := Eventually.of_forall fun s => h.ge.trans (hb s).1
      exact he.deriv_eq_zero.le
    have hu := hf.hasDerivAt.pow 2
    change deriv (f^2) 0 ≤ 0 at hd
    rw [hu.deriv] at hd
    exact nonpos_of_mul_nonpos_right hd (by positivity)
  have h₁ : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by rw [neg_zero]; exact hf.hasDerivAt
  have h₂ : HasDerivAt (fun s => f (-s)) (-deriv f 0) 0 := by
    simpa only [Function.comp_def,mul_neg,mul_one] using!
      h₁.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have h₃ := (h₂.const_sub 1).pow 2
  change deriv ((fun s => 1-f (-s))^2) 0 ≤ 0
  rw [h₃.deriv,neg_neg,neg_zero]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (hb _).2) _)) ht

def disk (R b T : ℝ) (N i : ℕ) (s : ℝ) :=
  shell 0 0 R b T N (N-i) (T-s)

def outside (R b T : ℝ) (N i : ℕ) (s : ℝ) (z : Pair) :=
  1 - disk R b T N i s z

variable {R b T s : ℝ} {N i : ℕ} {z W : Pair}

theorem backwards (hs : s ∈ Icc 0 T) : T-s ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem sign (hR : 0 < R) (hs : s ∈ Icc 0 T) (hw : 2*‖W‖ ≤ b) (N i : ℕ) :
    directional (outside R b T N i) s z W ≤ 0 := by
  let a := shell (0:Pair) 0 R b T N (N-i)
  let f := fun u : ℝ => a (T-s+u) (z+u • (-W))
  have ha : ContDiff ℝ ∞ (Function.uncurry a) := ball_smooth _ _ _ _ _ _
  have hu : ContDiff ℝ ∞ (fun u : ℝ => (T-s+u,z+u • (-W))) := by fun_prop
  have hf : DifferentiableAt ℝ f 0 := ((ha.comp hu).differentiable (by simp)) 0
  have hb : 0 ≤ b := (by positivity : 0 ≤ 2*‖W‖).trans hw
  have hr := (radius_range hR hb (backwards hs) N (N-i)).1
  have hd : directional a (T-s) z (-W) ≤ 0 :=
    decrease ((by positivity : 0 ≤ 2*R).trans hr) (gap_pos hR N) (fun _ => by simpa using hw)
  have hj := reverse_square hf
    (fun u => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) hd
  simpa only [directional,outside,disk,f,a,neg_smul,smul_neg,neg_neg,
    sub_add_eq_sub_sub,sub_eq_add_neg,neg_add,add_assoc] using! hj

theorem target (hR : 0 < R) (hb : 0 ≤ b) (hs : s ∈ Icc 0 T)
    (hz : 3*R+b*T ≤ ‖z‖) (N i : ℕ) : outside R b T N i s z = 1 := by
  unfold outside
  have he : disk R b T N i s z = 0 := by
    by_contra hn
    have hv := (shell_bound hR hb (backwards hs) hn).trans_le
      (radius_range hR hb (backwards hs) N (N-i)).2
    exact hz.not_gt (by simpa [P1S4Principal.center] using hv)
  rw [he,sub_zero]

theorem start (hR : 0 < R) (hz : ‖z‖ ≤ R) (b T : ℝ) (N i : ℕ) :
    outside R b T N i 0 z = 0 := by
  rw [outside,disk,sub_zero,shell_target hR (by simpa using hz),sub_self]

theorem nested (hR : 0 < R) (hb : 0 ≤ b) (hs : s ∈ Icc 0 T) (hi : i < N)
    (hz : outside R b T N (i+1) s z ≠ 0) : outside R b T N i s z = 1 := by
  unfold outside
  have he : disk R b T N i s z = 0 := by
    by_contra hn
    unfold disk at hn
    rw [show N-i = N-(i+1)+1 by omega] at hn
    have h₁ := shell_nested hR hb (backwards hs) (show N-(i+1) < N by omega) hn
    exact hz (by rw [outside,disk,h₁,sub_self])
  rw [he,sub_zero]

#print axioms reverse_square
#print axioms backwards
#print axioms sign
#print axioms target
#print axioms start
#print axioms nested
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. Exact exterior observable and its derivative.
The identity part contributes zero. Both minus signs in the
operator derivative cancel under time reversal. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Principal
open Helmholtz.P1S4Moving Helmholtz.P1S4Test
open scoped InnerProduct
namespace Helmholtz.P1S4Exterior

def observable (h R b T : ℝ) (N i : ℕ) (s : ℝ) :=
  (1:Op) - action h (disk R b T N i s)

def timeJet (h R b T : ℝ) (N i : ℕ) (s : ℝ) :=
  action h (partialTime (shell 0 0 R b T N (N-i)) (T-s))

def energyJet (h R b T : ℝ) (N i : ℕ) (s : ℝ) :=
  let A := observable h R b T N i s
  let J := timeJet h R b T N i s
  J† * A + A† * J

variable {R h : ℝ}

theorem observable_jet (hh : 0 < h) (hR : 0 < R) (b T : ℝ) (N i : ℕ) (s : ℝ) :
    HasDerivAt (observable h R b T N i) (timeJet h R b T N i s) s := by
  let a := shell (0:Pair) 0 R b T N (N-i)
  obtain ⟨M,hm,hk⟩ := ball_limited 0 0 T (base R N (N-i)) b (T-s) (gap_pos hR N)
  have ha := action_derivative (a:=a) (ball_smooth _ _ _ _ _ _) hm hh hk
  have ht : HasDerivAt (fun u => T-u) (-1) s := (hasDerivAt_id' s).const_sub T
  simpa only [Function.comp_def,neg_smul,one_smul,neg_neg,observable,timeJet,disk,a] using!
    (ha.scomp s ht).const_sub (1:Op)

theorem exterior_gram (hh : 0 < h) (hR : 0 < R) (b T : ℝ) (N i : ℕ) (s : ℝ) :
    HasDerivAt (fun u => gram (observable h R b T N i u)) (energyJet h R b T N i s) s := by
  let : StarModule ℝ Op :=
    ⟨fun r A => by
      rw [star_trivial r,← algebraMap_smul ℂ r,← algebraMap_smul ℂ r,star_smul]
      simp⟩
  have hd := observable_jet hh hR b T N i s
  simpa only [gram,energyJet,star_eq_adjoint,Pi.mul_def] using! hd.star.mul hd

#print axioms observable_jet
#print axioms exterior_gram
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. The fixed terminal exterior cutoff and
the uniform norm of every expanding exterior observable. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Principal
open Helmholtz.P1S4Moving Helmholtz.P1S4Test
namespace Helmholtz.P1S4Exterior

def window (R b T : ℝ) := disk (3*R+b*T) 0 0 0 0 0
def exterior (h R b T : ℝ) := (1:Op) - action h (window R b T)

variable {R b T s : ℝ} {N i : ℕ} {z : Pair}

theorem covers (hR : 0 < R) (hb : 0 ≤ b) (hs : s ∈ Icc 0 T)
    (hz : disk R b T N i s z ≠ 0) : window R b T z = 1 := by
  have ht : 0 ≤ T := hs.1.trans hs.2
  have he := (shell_bound hR hb (backwards hs) hz).le.trans
    (radius_range hR hb (backwards hs) N (N-i)).2
  have hz' : ‖z-(0:Pair)‖ ≤ 3*R+b*T := by simpa [P1S4Principal.center] using he
  rw [window,disk,sub_zero]
  exact shell_target (by positivity : 0 < 3*R+b*T) hz' 0 0 0 0 0

theorem observable_bound (hR : 0 < R) (b T : ℝ) (N i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc 0 T, ∀ h > 0, ‖observable h R b T N i s‖ ≤ C := by
  let K := ({(0,0)} : Set (Pair × Pair)) ×ˢ Icc (-T) 0
  have hk : IsCompact K := isCompact_singleton.prod isCompact_Icc
  obtain ⟨D,hD,hu⟩ := compact_moving hk (base R N (N-i)) b (gap_pos hR N)
  refine ⟨‖(1:Op)‖+D,by positivity,?_⟩
  intro s hs h hh
  let p : Position := ((0,0),-s)
  have hp : p ∈ K := ⟨rfl,neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩
  have he : disk R b T N i s = moving (base R N (N-i)) b (P1S4Principal.gap R N) p := by
    funext z
    simp only [disk,shell,moving,p,P1S4Principal.ball,argument,P1S4Principal.radius,
      P1S4Principal.center,sub_sub_cancel,smul_zero,add_zero,zero_sub,neg_neg]
  rw [observable,he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hu p hp h hh))

theorem exterior_bound (hR : 0 < R) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ‖exterior h R b T‖ ≤ C := by
  obtain ⟨D,hD,hu⟩ := observable_bound (by positivity : 0 < 3*R+b*T) 0 0 0 0
  exact ⟨D,hD,hu 0 ⟨le_rfl,le_rfl⟩⟩

#print axioms covers
#print axioms observable_bound
#print axioms exterior_bound
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. Exterior localization from static products,
the commutator and a Gårding inequality for a signed clock field.
No separate spacetime estimate is assumed. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Principal
open Helmholtz.P1S4Moving Helmholtz.P1S4Test Helmholtz.P1S4TubeOps
open scoped InnerProduct
namespace Helmholtz.P1S4Exterior

def variation (Q : Op) (t h R b T : ℝ) (N i : ℕ) (s : ℝ) :=
  drift (gram (observable h R b T N i s)) (energyJet h R b T N i s)
    (generator Q (speed h t))

def symbol (R b T : ℝ) (N i : ℕ) (W : Pair → Pair) (t s : ℝ) :=
  principal (outside R b T N i) W t s

structure Estimates (Y Q : Op) (W : Pair → Pair) (R b T t h C M : ℝ) : Prop where
  initial : ∀ i < order M, (∀ z, ‖z‖ ≤ R → outside R b T (order M) (i+1) 0 z = 0) →
    ‖observable h R b T (order M) (i+1) 0 * Y‖ ≤ C*small h M
  final : ∀ s ∈ Icc 0 T, (∀ z, disk R b T (order M) (order M) s z ≠ 0 → window R b T z = 1) →
    ‖exterior h R b T * action h (disk R b T (order M) (order M) s)‖ ≤ C*h^M
  commutator : ∀ i < order M, ∀ s ∈ Ioo 0 T,
    ‖variation Q t h R b T (order M) (i+1) s -
      action h (symbol R b T (order M) (i+1) W t s)‖ ≤ C*P1S4Moving.gap h/2
  garding : ∀ i < order M, ∀ s ∈ Ioo 0 T,
    (∀ z, symbol R b T (order M) (i+1) W t s z ≤ 0) →
    ∀ u, form (action h (symbol R b T (order M) (i+1) W t s)) u ≤
      C*P1S4Moving.gap h/2 * ‖u‖^2
  nested : ∀ i < order M, ∀ s ∈ Ioo 0 T,
    (∀ z, outside R b T (order M) (i+1) s z ≠ 0 → outside R b T (order M) i s z = 1) →
    let D := variation Q t h R b T (order M) (i+1) s
    let P := observable h R b T (order M) i s
    ‖D - P†*D*P‖ ≤ C*small h M

variable {Y Q : Op} {W : Pair → Pair} {R b T τ t h C M : ℝ}

def Estimates.walls (H : Estimates Y Q W R b T t h C M) (hR : 0 < R) (hb : 0 ≤ b)
    (hh : 0 < h) (hc : 0 ≤ C) (hw : ∀ z, 2*‖W z‖ ≤ b)
    (ho : ∀ s ∈ Icc 0 T, ‖observable h R b T (order M) 0 s‖ ≤ C)
    (ht : τ ∈ Icc 0 T) :
    Walls (exterior h R b T) Y Q (speed h t) τ h C M where
  A := observable h R b T (order M)
  B := fun i => energyJet h R b T (order M) (i+1)
  outer := fun s hs => ho s ⟨hs.1,hs.2.trans ht.2⟩
  inside := by
    rw [observable,mul_sub,mul_one,sub_sub_cancel]
    exact H.final τ ht (fun _ hz => covers hR hb ht hz)
  outside := fun i hi => H.initial i hi (fun _ hz => start hR hz _ _ _ _)
  jet := fun i _ s => exterior_gram hh hR b T (order M) (i+1) s
  localize := by
    intro i hi s hs
    have he : s ∈ Ioo (0:ℝ) T := ⟨hs.1,hs.2.trans_le ht.2⟩
    exact localized_form (mul_nonneg hc (gap_nonneg hh))
      (H.commutator i hi s he)
      (H.garding i hi s he (fun z => sign hR (Ioo_subset_Icc_self he)
        ((mul_le_mul_of_nonneg_left (signed_norm t (W z)) (by norm_num : (0:ℝ) ≤ 2)).trans
          (hw z)) _ _))
      (H.nested i hi s he (fun _ hz => P1S4Exterior.nested hR hb (Ioo_subset_Icc_self he) hi hz))

#print axioms Estimates.walls
end Helmholtz.P1S4Exterior
end

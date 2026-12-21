import Helmholtz.P1S4Motion

/-! Lemma 4.2, C. The principal symbol calculation on the
four-dimensional phase space. The actual topology on Pair
uses the maximum of two norms. The smooth radius uses their
squared sum, and the inequalities below account for the difference. -/
noncomputable section
open Set Filter Topology Metric
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Principal

def lengthSq (z : Pair) := ‖z.1‖^2 + ‖z.2‖^2

theorem lower (z : Pair) : ‖z‖^2 ≤ lengthSq z := by
  rw [Prod.norm_def,lengthSq]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem upper (z : Pair) : lengthSq z ≤ 2*‖z‖^2 := by
  rw [Prod.norm_def,lengthSq,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)

theorem compact_radius {z : Pair} {R : ℝ} (hR : 0 ≤ R) (hz : lengthSq z < R^2) :
    ‖z‖ < R := lt_of_pow_lt_pow_left₀ 2 hR ((lower z).trans_lt hz)

theorem switch_decreases {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0)
    (hv : 0 < f 0 → v ≤ 0) :
    deriv (fun s => Real.smoothTransition (f s) ^ 2) 0 ≤ 0 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n:=1)).differentiable one_ne_zero
  have h := ((hd _).hasDerivAt.comp 0 hf).pow 2
  change deriv ((Real.smoothTransition ∘ f) ^ 2) 0 ≤ 0
  rw [h.deriv]
  by_cases hs : 0 < f 0
  · have hp := Real.smoothTransition.nonneg (f 0)
    have hb := Real.smoothTransition.monotone.deriv_nonneg (x:=f 0)
    simp only [Function.comp_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hb (hv hs))
  simp [Real.smoothTransition.zero_of_nonpos (le_of_not_gt hs)]

def innerSum (z w : Pair) := inner ℝ z.1 w.1 + inner ℝ z.2 w.2

theorem inner_lower (z w : Pair) : -(2*‖z‖*‖w‖) ≤ innerSum z w := by
  have h₁ := (neg_le_neg (abs_real_inner_le_norm z.1 w.1)).trans (neg_abs_le _)
  have h₂ := (neg_le_neg (abs_real_inner_le_norm z.2 w.2)).trans (neg_abs_le _)
  have h₃ : ‖z.1‖*‖w.1‖ ≤ ‖z‖*‖w‖ :=
    mul_le_mul (norm_fst_le z) (norm_fst_le w) (norm_nonneg _) (norm_nonneg _)
  have h₄ : ‖z.2‖*‖w.2‖ ≤ ‖z‖*‖w‖ :=
    mul_le_mul (norm_snd_le z) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _)
  unfold innerSum
  linarith

theorem jet_length {u : ℝ → Pair} {v : Pair} (hu : HasDerivAt u v 0) :
    HasDerivAt (fun s => lengthSq (u s)) (2*innerSum (u 0) v) 0 := by
  rw [innerSum,mul_add]
  have hf : HasDerivAt (fun s => (u s).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt _ hu
  have hs : HasDerivAt (fun s => (u s).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt _ hu
  exact hf.norm_sq.add hs.norm_sq

#print axioms lower
#print axioms upper
#print axioms compact_radius
#print axioms switch_decreases
#print axioms inner_lower
#print axioms jet_length
end Helmholtz.P1S4Principal
end

/-! Lemma 4.2, C. Smooth moving balls with an exactly
controlled principal part on their transition regions. -/
noncomputable section
open Set Filter Topology Metric
open Helmholtz.Data Helmholtz.Interfaces
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Principal

def center (x V : Pair) (τ t : ℝ) := x + (t-τ) • V
def radius (r b τ t : ℝ) := r + b*(τ-t)
def argument (x V : Pair) (τ r b g t : ℝ) (z : Pair) :=
  ((radius r b τ t)^2 - lengthSq (z-center x V τ t))/g
def ball (x V : Pair) (τ r b g t : ℝ) (z : Pair) :=
  Real.smoothTransition (argument x V τ r b g t z)
def directional (a : ℝ → Pair → ℝ) (t : ℝ) (z W : Pair) :=
  deriv (fun s => a (t+s) (z+s • W) ^ 2) 0

variable {x V z W : Pair} {τ r b g t : ℝ}

theorem ball_smooth (x V : Pair) (τ r b g : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (ball x V τ r b g)) := by
  refine (Real.smoothTransition.contDiff (n:=⊤)).comp
    (show ContDiff ℝ ∞ (fun p : ℝ × Pair => argument x V τ r b g p.1 p.2) from ?_)
  unfold argument radius lengthSq center
  exact ((show ContDiff ℝ ∞ (fun p : ℝ × Pair => (r+b*(τ-p.1))^2) by fun_prop).sub
    (((show ContDiff ℝ ∞ (fun p : ℝ × Pair => p.2-(x+(p.1-τ) • V)) by fun_prop).fst.norm_sq ℝ).add
      ((show ContDiff ℝ ∞ (fun p : ℝ × Pair => p.2-(x+(p.1-τ) • V)) by fun_prop).snd.norm_sq ℝ))).div_const g

theorem argument_pos (hg : 0 < g) (h : 0 < argument x V τ r b g t z) :
    lengthSq (z-center x V τ t) < (radius r b τ t)^2 :=
  sub_pos.mp ((div_pos_iff_of_pos_right hg).mp h)

theorem jet_argument (x V z W : Pair) (τ r b g t : ℝ) :
    HasDerivAt (fun s => argument x V τ r b g (t+s) (z+s • W))
      ((-2*radius r b τ t*b - 2*innerSum (z-center x V τ t) (W-V))/g) 0 := by
  have ht : HasDerivAt (fun s => t+s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add t
  have hr : HasDerivAt (fun s => radius r b τ (t+s)) (-b) 0 := by
    simpa only [radius,neg_mul,mul_neg,mul_one] using!
      (((ht.const_sub τ).const_mul b).const_add r)
  have hx : HasDerivAt (fun s => z+s • W - center x V τ (t+s)) (W-V) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const W).const_add z
    simpa only [center,one_smul] using! h.sub (((ht.sub_const τ).smul_const V).const_add x)
  have hd := (((hr.mul hr).sub (jet_length hx)).div_const g)
  simp only [add_zero,zero_smul] at hd
  rw [show -2 * radius r b τ t * b =
    -b * radius r b τ t + radius r b τ t * -b by ring]
  simpa only [argument,sq] using! hd

theorem decrease (hr : 0 ≤ radius r b τ t) (hg : 0 < g)
    (hv : ‖z-center x V τ t‖ < radius r b τ t → 2*‖W-V‖ ≤ b) :
    directional (ball x V τ r b g) t z W ≤ 0 := by
  apply switch_decreases (jet_argument x V z W τ r b g t)
  intro hs
  rw [add_zero,zero_smul,add_zero] at hs
  have hl := compact_radius hr (argument_pos hg hs)
  have hm := mul_le_mul hl.le (hv hl) (by positivity) hr
  have hi := inner_lower (z-center x V τ t) (W-V)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le

#print axioms ball_smooth
#print axioms argument_pos
#print axioms jet_argument
#print axioms decrease
end Helmholtz.P1S4Principal
end

/-! Lemma 4.2, C. The outer reach of the nested cutoffs is
independent of their number, hence independent of the requested
order of the final estimate. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Principal

def spacing (a : ℝ) (N : ℕ) := a/((N:ℝ)+1)
def base (a : ℝ) (N i : ℕ) := 2*a + ((N-i:ℕ):ℝ)*spacing a N
def gap (a : ℝ) (N : ℕ) := a*spacing a N
def shell (x V : Pair) (a b τ : ℝ) (N i : ℕ) :=
  ball x V τ (base a N i) b (gap a N)

variable {x V z : Pair} {a b τ t : ℝ} {N i : ℕ}

theorem spacing_pos (ha : 0 < a) (N : ℕ) : 0 < spacing a N := by
  unfold spacing
  positivity

theorem spacing_le (ha : 0 < a) (N : ℕ) : spacing a N ≤ a :=
  div_le_self ha.le (by simp)

theorem gap_pos (ha : 0 < a) (N : ℕ) : 0 < gap a N := mul_pos ha (spacing_pos ha N)

theorem base_range (ha : 0 < a) (N i : ℕ) : 2*a ≤ base a N i ∧ base a N i ≤ 3*a := by
  have h₁ : ((N-i:ℕ):ℝ) ≤ (N:ℝ)+1 :=
    (Nat.cast_le.mpr (Nat.sub_le N i)).trans (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (spacing_pos ha N).le
  rw [spacing,mul_div_cancel₀ _ (by positivity : (N:ℝ)+1 ≠ 0)] at h₂
  unfold base spacing
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem radius_range (ha : 0 < a) (hb : 0 ≤ b) (ht : t ∈ Icc 0 τ) (N i : ℕ) :
    2*a ≤ radius (base a N i) b τ t ∧ radius (base a N i) b τ t ≤ 3*a+b*τ := by
  obtain ⟨hl,hu⟩ := base_range ha N i
  exact ⟨hl.trans (le_add_of_nonneg_right (mul_nonneg hb (sub_nonneg.mpr ht.2))),
    add_le_add hu (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) hb)⟩

theorem radius_diff (hi : i < N) (a b τ t : ℝ) :
    radius (base a N i) b τ t = radius (base a N (i+1)) b τ t + spacing a N := by
  have h : N-i = N-(i+1)+1 := by omega
  rw [radius,radius,base,base,h,Nat.cast_add,Nat.cast_one]
  ring

theorem shell_bound (ha : 0 < a) (hb : 0 ≤ b) (ht : t ∈ Icc 0 τ)
    (hz : shell x V a b τ N i t z ≠ 0) :
    ‖z-center x V τ t‖ < radius (base a N i) b τ t := by
  have hr := (radius_range ha hb ht N i).1
  apply compact_radius (by linarith : 0 ≤ radius (base a N i) b τ t)
  apply argument_pos (gap_pos ha N)
  exact lt_of_not_ge fun he => hz (Real.smoothTransition.zero_of_nonpos he)

theorem shell_target (ha : 0 < a) (hz : ‖z-x‖ ≤ a) (V : Pair) (b τ : ℝ) (N i : ℕ) :
    shell x V a b τ N i τ z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [argument,le_div_iff₀ (gap_pos ha N),one_mul,center,radius,sub_self,zero_smul,
    add_zero,mul_zero,add_zero]
  have h₁ := (upper (z-x)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by norm_num))
  have h₂ := pow_le_pow_left₀ (by positivity) (base_range ha N i).1 2
  have h₃ := mul_le_mul_of_nonneg_left (spacing_le ha N) ha.le
  unfold gap
  nlinarith

theorem shell_nested (ha : 0 < a) (hb : 0 ≤ b) (ht : t ∈ Icc 0 τ) (hi : i < N)
    (hz : shell x V a b τ N (i+1) t z ≠ 0) : shell x V a b τ N i t z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [argument,le_div_iff₀ (gap_pos ha N),one_mul,radius_diff hi]
  have harg := argument_pos (x:=x) (V:=V) (τ:=τ) (r:=base a N (i+1))
    (b:=b) (t:=t) (z:=z) (gap_pos ha N)
    (lt_of_not_ge fun he => hz (Real.smoothTransition.zero_of_nonpos he))
  have h₁ := mul_le_mul_of_nonneg_right (radius_range ha hb ht N (i+1)).1 (spacing_pos ha N).le
  have h₂ := gap_pos ha N
  unfold gap at h₂ ⊢
  nlinarith [sq_nonneg (spacing a N)]

#print axioms spacing_pos
#print axioms spacing_le
#print axioms gap_pos
#print axioms base_range
#print axioms radius_range
#print axioms radius_diff
#print axioms shell_bound
#print axioms shell_target
#print axioms shell_nested
end Helmholtz.P1S4Principal
end

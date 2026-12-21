import Helmholtz.ScaleIteration

/-!
Section 4, Lemma 4.4 and the ellipticity calculation used in Proposition
4.1. Class C. Work at a fixed spatial base point with masses a,b>0
and actual two-dimensional momenta. The model is p_m(ξ)=|ξ|²/m.
The manuscript normalization and precise lines remain to be checked.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EqualEnergy

open Set

def p (a : ℝ) (x : Plane) : ℝ := ‖x‖^2 / a

def hamNormal (a b : ℝ) (x y : Plane) : Plane :=
  (2/a) • x + (2/b) • y

/-- Exact identity off the level set. The energy defect is multiplied by
the mass difference, even without a small-angle assumption. -/
theorem normal_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Plane) :
    ‖hamNormal a b x y‖^2 =
      4 * (‖x+y‖^2 + (b-a)*(p a x - p b y)) / (a*b) := by
  unfold hamNormal p
  rw [norm_add_sq_real, norm_add_sq_real x y, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  field_simp [ha.ne', hb.ne'] <;> ring

theorem normal_on_level {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x y : Plane} (he : p a x = p b y) :
    ‖hamNormal a b x y‖^2 = 4*‖x+y‖^2/(a*b) := by
  rw [normal_identity ha hb, he, sub_self, mul_zero, add_zero]

/-- Uniform over the full product of the bounded positive mass intervals.
In particular antiparallel directions cannot produce critical points
on an output shell separated from the zero frequency. -/
theorem uniform_normal {a b M r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haM : a ≤ M) (hbM : b ≤ M) (hr : 0 < r)
    {x y : Plane} (he : p a x = p b y) (hz : r ≤ ‖x+y‖) :
    0 < 2*r/M ∧ 2*r/M ≤ ‖hamNormal a b x y‖ := by
  have hM := ha.trans_le haM
  refine ⟨by positivity, (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_⟩
  rw [normal_on_level ha hb he, div_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num]
  refine div_le_div₀ (by positivity) ?_ (mul_pos ha hb) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hz 2) (by norm_num)
  · simpa only [sq] using mul_le_mul haM hbM hb.le hM.le

def perp (z : Plane) : Plane := WithLp.toLp 2 ![-z 1, z 0]

def momentum (z : Plane) (s t : ℝ) : Plane := s • z + t • perp z

def midpoint (z : Plane) : Plane := (1/2 : ℝ) • z

theorem plane_norm (z : Plane) : ‖z‖^2 = (z 0)^2 + (z 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The determinant of the two columns z and perp z is positive for z≠0. -/
theorem frame_det (z : Plane) :
    z 0 * perp z 1 - z 1 * perp z 0 = ‖z‖^2 := by
  rw [plane_norm]
  change z 0 * z 0 - z 1 * (-z 1) = _
  ring

theorem split_norm (z : Plane) (s t : ℝ) :
    ‖momentum z s t‖^2 = (s^2+t^2) * ‖z‖^2 := by
  rw [plane_norm, plane_norm z]
  change (s * z 0 + t * (-z 1))^2 + (s * z 1 + t * z 0)^2 = _
  ring

theorem other_split (z : Plane) (s t : ℝ) :
    z - momentum z s t = momentum z (1-s) (-t) := by
  unfold momentum
  module

theorem distance_mid (z : Plane) (s t : ℝ) :
    ‖momentum z s t - midpoint z‖^2 = ((s-1/2)^2 + t^2) * ‖z‖^2 ∧
    ‖z - momentum z s t - midpoint z‖ = ‖momentum z s t - midpoint z‖ := by
  constructor
  · rw [show momentum z s t - midpoint z = momentum z (s-1/2) t by unfold momentum midpoint; module]
    exact split_norm z _ _
  · rw [show z - momentum z s t - midpoint z = -(momentum z s t - midpoint z) by unfold midpoint; module,
      norm_neg]

def affine (a b s : ℝ) : ℝ := a * (1-s) + b * s

def levelPoly (a b t s : ℝ) : ℝ := b * (s^2+t^2) - a * ((1-s)^2+t^2)

def energyGap (a b : ℝ) (z : Plane) (t s : ℝ) : ℝ :=
  p a (momentum z s t) - p b (z - momentum z s t)

def longSlope (a b : ℝ) (z : Plane) (s : ℝ) : ℝ :=
  ‖z‖^2 * (2*affine a b s) / (a*b)

def coareaWeight (a b s : ℝ) : ℝ := a*b / (2*affine a b s)

theorem gap_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : Plane) (t s : ℝ) :
    energyGap a b z t s = ‖z‖^2 * levelPoly a b t s / (a*b) := by
  unfold energyGap p
  rw [other_split, split_norm, split_norm, neg_sq]
  unfold levelPoly
  field_simp [ha.ne', hb.ne'] <;> ring

/-- Verification of the gradient without a symbolic differentiation rule
for Hamiltonians. This holds in every spatial direction v. -/
theorem momentum_derivative (a b : ℝ) (x y v : Plane) :
    HasDerivAt (fun u : ℝ => p a (x + u • v) - p b (y - u • v))
      (inner ℝ (hamNormal a b x y) v) 0 := by
  have dx : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have dy : HasDerivAt (fun u : ℝ => y - u • v) (-v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub y
  have hd := ((dx.inner ℝ dx).div_const a).sub ((dy.inner ℝ dy).div_const b)
  simp only [real_inner_self_eq_norm_sq, zero_smul, add_zero, sub_zero,
    inner_neg_left, inner_neg_right] at hd
  unfold p hamNormal
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hx : inner ℝ v x = inner ℝ x v := real_inner_comm _ _
  have hy : inner ℝ v y = inner ℝ y v := real_inner_comm _ _
  convert hd using 1 <;> first | rfl | (rw [hx,hy]; ring)

theorem gap_derivative {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : Plane) (t s : ℝ) : HasDerivAt (energyGap a b z t) (longSlope a b z s) s := by
  have h₁ := (((hasDerivAt_id' s).pow 2).add_const (t^2)).const_mul b
  have h₂ := ((((hasDerivAt_id' s).const_sub 1).pow 2).add_const (t^2)).const_mul a
  have he := (((h₁.sub h₂).const_mul (‖z‖^2)).div_const (a*b))
  rw [show energyGap a b z t = fun s => ‖z‖^2 * levelPoly a b t s / (a*b) from
    funext (gap_formula ha hb z t)]
  unfold levelPoly longSlope affine
  convert he using 1 <;> first | rfl | ring

theorem affine_bounds {a b m M s : ℝ} (ha : a ∈ Icc m M)
    (hb : b ∈ Icc m M) (hs : s ∈ Icc (0:ℝ) 1) :
    affine a b s ∈ Icc m M := by
  unfold affine
  have h₁ := sub_nonneg.mpr hs.2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right ha.1 h₁,
      mul_le_mul_of_nonneg_right hb.1 hs.1]
  · nlinarith only [mul_le_mul_of_nonneg_right ha.2 h₁,
      mul_le_mul_of_nonneg_right hb.2 hs.1]

theorem positive_affine {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Icc (0:ℝ) 1) : 0 < affine a b s :=
  (lt_min ha hb).trans_le (affine_bounds
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩ hs).1

theorem weight_bounds {a b m M s : ℝ} (hm : 0 < m) (ha : a ∈ Icc m M)
    (hb : b ∈ Icc m M) (hs : s ∈ Icc (0:ℝ) 1) :
    m/2 ≤ coareaWeight a b s ∧ coareaWeight a b s ≤ M/2 := by
  have ha' := hm.trans_le ha.1
  have hb' := hm.trans_le hb.1
  have hp := positive_affine ha' hb' hs
  have hl := sub_nonneg.mpr hs.2
  unfold coareaWeight
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  unfold affine
  constructor
  · nlinarith only [mul_nonneg (mul_nonneg ha'.le (sub_nonneg.mpr hb.1)) hl,
      mul_nonneg (mul_nonneg hb'.le (sub_nonneg.mpr ha.1)) hs.1]
  · nlinarith only [mul_nonneg (mul_nonneg ha'.le (sub_nonneg.mpr hb.2)) hl,
      mul_nonneg (mul_nonneg hb'.le (sub_nonneg.mpr ha.2)) hs.1]

theorem jacobian_cancel {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Icc (0:ℝ) 1) (z : Plane) :
    coareaWeight a b s * longSlope a b z s = ‖z‖^2 := by
  have hp := positive_affine ha hb hs
  unfold coareaWeight longSlope
  field_simp [ha.ne', hb.ne', hp.ne'] <;> ring


/-- The full secant slope has a positive lower bound on this chart. -/
theorem secant_lower {a b m r s : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    2*m * |s-r| ≤ |levelPoly a b t s - levelPoly a b t r| := by
  have hsec : levelPoly a b t s - levelPoly a b t r =
      (affine a b s + affine a b r) * (s-r) := by unfold levelPoly affine; ring
  have hmin (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : m ≤ affine a b v :=
    (affine_bounds ⟨ha,le_max_left a b⟩ ⟨hb,le_max_right a b⟩ hv).1
  have hlow : 2*m ≤ affine a b s + affine a b r := by
    linarith only [hmin s hs, hmin r hr]
  rw [hsec, abs_mul, abs_of_pos ((by positivity : 0 < 2*m).trans_le hlow)]
  exact mul_le_mul_of_nonneg_right hlow (abs_nonneg _)

theorem endpoints {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) :
    levelPoly a b t 0 ≤ -(m/2) ∧ m/2 ≤ levelPoly a b t 1 := by
  have hsq : t^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hw : |(a-b)*t^2| ≤ m/2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hsq).trans hd
  obtain ⟨hl,hu⟩ := abs_le.mp hw
  unfold levelPoly
  constructor <;> nlinarith

theorem branch_exists {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) :
    ∃ s ∈ Icc (0:ℝ) 1, levelPoly a b t s = 0 := by
  obtain ⟨h₁,h₂⟩ := endpoints hm ha hb hd ht
  have hc : Continuous (levelPoly a b t) := by unfold levelPoly; fun_prop
  exact intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (levelPoly a b t 0) (levelPoly a b t 1) from
      ⟨by linarith, by linarith⟩)

def balanceRoot (a b t : ℝ) : ℝ := by
  classical
  exact if h : ∃ s ∈ Icc (0:ℝ) 1, levelPoly a b t s = 0 then Classical.choose h else 0

theorem root_spec {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) :
    balanceRoot a b t ∈ Icc (0:ℝ) 1 ∧ levelPoly a b t (balanceRoot a b t) = 0 := by
  have he := branch_exists hm ha hb hd ht
  unfold balanceRoot
  rw [dif_pos he]
  exact Classical.choose_spec he

theorem root_unique {a b m t s : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1)
    (hs : s ∈ Icc (0:ℝ) 1) (he : levelPoly a b t s = 0) :
    s = balanceRoot a b t := by
  obtain ⟨hr,h0⟩ := root_spec hm ha hb hd ht
  have hx := secant_lower hm ha hb hr hs t
  rw [he,h0,sub_zero,abs_zero] at hx
  have hn : |s-balanceRoot a b t| ≤ 0 :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact hx) (by positivity : 0 < 2*m)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hn (abs_nonneg _)))

theorem root_lipschitz {a b m t u : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) (hu : |u| ≤ 1) :
    |balanceRoot a b t - balanceRoot a b u| ≤ |t-u| / 2 := by
  obtain ⟨hs,hs₀⟩ := root_spec hm ha hb hd ht
  obtain ⟨hr,hr₀⟩ := root_spec hm ha hb hd hu
  have h := secant_lower hm ha hb hr hs t
  have hid : levelPoly a b t (balanceRoot a b u) =
      levelPoly a b u (balanceRoot a b u) + (b-a)*(t-u)*(t+u) := by unfold levelPoly; ring
  rw [hs₀, hid, hr₀, zero_add, zero_sub, abs_neg, abs_mul, abs_mul, abs_sub_comm b a] at h
  have hsum : |t+u| ≤ 2 := (abs_add_le t u).trans (by linarith)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg (t-u))) hsum
    (abs_nonneg (t+u)) (by positivity)
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [h, hprod]

theorem root_continuous {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) :
    ContinuousOn (balanceRoot a b) (Icc (-1) 1) := by
  apply Metric.continuousOn_iff.mpr
  intro t ht ε he
  refine ⟨ε, he, ?_⟩
  intro u hu hud
  rw [Real.dist_eq] at hud ⊢
  exact (root_lipschitz hm ha hb hd (abs_le.mpr hu) (abs_le.mpr ht)).trans_lt
    (by linarith)

theorem branch_level {a b m t : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (ht : |t| ≤ 1) (z : Plane) :
    p a (momentum z (balanceRoot a b t) t) = p b (z - momentum z (balanceRoot a b t) t) := by
  apply sub_eq_zero.mp
  change energyGap a b z t (balanceRoot a b t) = 0
  rw [gap_formula (hm.trans_le ha) (hm.trans_le hb), (root_spec hm ha hb hd ht).2,
    mul_zero, zero_div]

/-- A common angular patch about z/2 still meets the levelPoly for nearby
masses. No explicit root formula with a singular denominator a-b is used. -/
theorem near_mid {a b m t d R : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ m/2) (hd' : |a-b| ≤ m*d)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (ht : |t| ≤ d)
    {z : Plane} (hz : ‖z‖ ≤ R) :
    ‖momentum z (balanceRoot a b t) t - midpoint z‖ ≤ 2*d*R ∧
    ‖z - momentum z (balanceRoot a b t) t - midpoint z‖ ≤ 2*d*R := by
  let s := balanceRoot a b t
  have hR := (norm_nonneg z).trans hz
  obtain ⟨hs,hbal⟩ := root_spec hm ha hb hd (ht.trans hd₁)
  have his : s ∈ Icc (0:ℝ) 1 := hs
  have heq : 2*a*(s-1/2) = (a-b)*(s^2+t^2) := by
    change levelPoly a b t s = 0 at hbal
    unfold levelPoly at hbal
    nlinarith
  have htsq : t^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hp : s^2+t^2 ≤ 2 := by
    have h := pow_le_pow_left₀ his.1 his.2 2
    have h' := pow_le_pow_left₀ hd₀ hd₁ 2
    linarith
  have hmid : |s-1/2| ≤ d := by
    have hsa := hm.trans_le ha
    have habs := congrArg abs heq
    rw [abs_mul, abs_mul (a-b), abs_of_pos (by positivity : 0 < 2*a),
      abs_of_nonneg (by positivity : 0 ≤ s^2+t^2)] at habs
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*a)
    rw [habs]
    have hmul := mul_le_mul hd' hp (by positivity) (by positivity)
    nlinarith only [hmul, mul_le_mul_of_nonneg_right ha hd₀]
  have hsq : (s-1/2)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmid 2
  obtain ⟨hn, he⟩ := distance_mid z s t
  have bound : ‖momentum z s t - midpoint z‖ ≤ 2*d*R := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hn]
    refine (mul_le_mul (add_le_add hsq htsq)
      (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _) (by positivity)).trans ?_
    nlinarith only [sq_nonneg (d*R)]
  exact ⟨bound, he.trans_le bound⟩

#print axioms normal_identity
#print axioms normal_on_level
#print axioms uniform_normal
#print axioms plane_norm
#print axioms frame_det
#print axioms split_norm
#print axioms other_split
#print axioms distance_mid
#print axioms gap_formula
#print axioms momentum_derivative
#print axioms gap_derivative
#print axioms affine_bounds
#print axioms positive_affine
#print axioms weight_bounds
#print axioms jacobian_cancel
#print axioms secant_lower
#print axioms endpoints
#print axioms branch_exists
#print axioms root_spec
#print axioms root_unique
#print axioms root_lipschitz
#print axioms root_continuous
#print axioms branch_level
#print axioms near_mid

end Helmholtz.Nontrapping.EqualEnergy
end

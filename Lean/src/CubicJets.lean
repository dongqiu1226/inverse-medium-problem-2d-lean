import DirectionalJets

/- Appendix B.1, lines 2893–2903. The linear factors are the actual
coordinate functionals. The constants do not depend on the base point
or direction. The three quadratic cofactors are kept separate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def coord (a : ℝ) : Plane →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 +
    a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0

def ccoord (a : ℝ) : Plane →L[ℝ] ℂ := Complex.ofRealCLM.comp (coord a)

def coordCost (a : ℝ) := 1 + |a| + ‖ccoord a‖

theorem coord_cost_pos (a : ℝ) : 0 < coordCost a := by
  unfold coordCost
  positivity

theorem coordinate_cap (a : ℝ) (n : ℕ) :
    JetCap n (fun z => coordCost a * sizeAt z) (ccoord a) := by
  have hval (z : Plane) : ‖ccoord a z‖ ≤ coordCost a * sizeAt z := by
    change ‖((z 1+a*z 0:ℝ):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    unfold coordCost sizeAt
    nlinarith [abs_nonneg (z 0),abs_nonneg (z 1),abs_nonneg a,norm_nonneg (ccoord a),
      mul_nonneg (abs_nonneg a) (abs_nonneg (z 1)),
      mul_nonneg (norm_nonneg (ccoord a)) (abs_nonneg (z 1)),
      mul_nonneg (norm_nonneg (ccoord a)) (abs_nonneg (z 0))]
  cases n with
  | zero => exact hval
  | succ n =>
    refine ⟨hval,?_⟩
    intro v
    have he : along (ccoord a) v = fun _ => ccoord a v := by
      funext z
      exact DFunLike.congr_fun (ccoord a).hasFDerivAt.fderiv v
    rw [he]
    apply jet_const
    intro z
    unfold charge
    apply ((ccoord a).le_opNorm v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h₀ : ‖ccoord a‖ ≤ coordCost a := by
      unfold coordCost
      linarith [abs_nonneg a]
    have h₁ := size_ge z
    exact h₀.trans ((le_mul_of_one_le_right (coord_cost_pos a).le h₁).trans
      (le_mul_of_one_le_right (mul_nonneg (coord_cost_pos a).le (size_pos z).le)
        (one_le_pow₀ h₁)))

def part (a b d : ℝ) (v z : Plane) :=
  ccoord a v * (ccoord b z * ccoord d z + (-1:ℂ))

def polyDirection (a b d : ℝ) (v z : Plane) :=
  part a b d v z + part b a d v z + part d a b v z

theorem smooth_part (a b d : ℝ) (v : Plane) : ContDiff ℝ ∞ (part a b d v) :=
  contDiff_const.mul (((ccoord b).contDiff.mul (ccoord d).contDiff).add contDiff_const)

theorem smooth_direction (a b d : ℝ) (v : Plane) :
    ContDiff ℝ ∞ (polyDirection a b d v) :=
  ((smooth_part a b d v).add (smooth_part b a d v)).add (smooth_part d a b v)

theorem part_cap (a b d : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, JetCap n
      (fun z => K * sizeAt z ^ 2 * ‖v‖) (part a b d v) := by
  have ha := coord_cost_pos a
  have hb := coord_cost_pos b
  have hd := coord_cost_pos d
  refine ⟨2^n * coordCost a * (2^n * coordCost b * coordCost d + 1),by positivity,?_⟩
  intro v
  have h₁ := jet_mul (ccoord b).contDiff (ccoord d).contDiff
    (coordinate_cap b n) (coordinate_cap d n)
  have h₂ := jet_add ((ccoord b).contDiff.mul (ccoord d).contDiff) contDiff_const h₁
    (jet_const n (-1:ℂ) (W := fun _ => 1) (fun _ => by simp))
  have h₃ : JetCap n (fun _ => coordCost a * ‖v‖) (fun _ => ccoord a v) := by
    apply jet_const
    intro _
    exact ((ccoord a).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by unfold coordCost; linarith [abs_nonneg a]) (norm_nonneg v))
  apply jet_mono (jet_mul contDiff_const
    (((ccoord b).contDiff.mul (ccoord d).contDiff).add contDiff_const) h₃ h₂)
  intro z
  have hR : 1 ≤ sizeAt z ^ 2 := one_le_pow₀ (size_ge z)
  have ht := mul_le_mul_of_nonneg_left hR
    (by positivity : (0:ℝ) ≤ 2^n * (coordCost a * ‖v‖))
  linarith only [ht]

theorem direction_cap (a b d : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, JetCap n
      (fun z => K * sizeAt z ^ 2 * ‖v‖) (polyDirection a b d v) := by
  obtain ⟨A,hA,ha⟩ := part_cap a b d n
  obtain ⟨B,hB,hb⟩ := part_cap b a d n
  obtain ⟨C,hC,hd⟩ := part_cap d a b n
  refine ⟨A+B+C,by positivity,?_⟩
  intro v
  have h := jet_add (smooth_part a b d v) (smooth_part b a d v) (ha v) (hb v)
  apply jet_mono (jet_add ((smooth_part a b d v).add (smooth_part b a d v))
    (smooth_part d a b v) h (hd v))
  intro z
  exact le_of_eq (by ring)

theorem scalar_chain (a b d : ℝ) {F F' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt F (F' t) t) (v : Plane) :
    along (fun z => F (Poles.poly a b d z)) v =
      fun z => F' (Poles.poly a b d z) * polyDirection a b d v z := by
  funext z
  have hu := (coord a).hasFDerivAt (x := z)
  have hv := (coord b).hasFDerivAt (x := z)
  have hw := (coord d).hasFDerivAt (x := z)
  have hp := (((((hu.mul hv).mul hw).sub hu).sub hv).sub hw)
  have h := ((hf (Poles.poly a b d z)).hasFDerivAt.comp z hp).fderiv
  unfold along
  change fderiv ℝ (F ∘ Poles.poly a b d) z v = _
  rw [h]
  change _ = F' (coord a z * coord b z * coord d z - coord a z - coord b z - coord d z) * _
  have ev (x : ℝ) (w : ℂ) : ContinuousLinearMap.toSpanSingleton ℝ w x = x • w := rfl
  have hm : Poles.poly a b d z = coord a z * coord b z * coord d z - coord a z - coord b z - coord d z := rfl
  simp only [ev,hm,Pi.mul_apply,polyDirection,part,ccoord,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,Complex.ofRealCLM_apply,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

/-- Local equality is enough at each point, provided the weight is common.
This avoids taking derivatives of a discontinuous sign. -/
theorem jet_local {n : ℕ} {W : Plane → ℝ} {f : Plane → ℂ}
    (h : ∀ z, ∃ g : Plane → ℂ, f =ᶠ[𝓝 z] g ∧ JetCap n W g) : JetCap n W f := by
  induction n generalizing f W with
  | zero =>
    intro z
    obtain ⟨g,he,hg⟩ := h z
    rw [he.eq_of_nhds]
    exact hg z
  | succ n ih =>
    constructor
    · intro z
      obtain ⟨g,he,hg⟩ := h z
      rw [he.eq_of_nhds]
      exact hg.1 z
    · intro v
      apply ih
      intro z
      obtain ⟨g,he,hg⟩ := h z
      refine ⟨along g v,?_,hg.2 v⟩
      obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp (show {x | f x = g x} ∈ 𝓝 z from he)
      filter_upwards [ho.mem_nhds hz] with y hy
      have h' : f =ᶠ[𝓝 y] g := Filter.mem_of_superset (ho.mem_nhds hy) hU
      exact DFunLike.congr_fun h'.fderiv_eq v

def sheet (l k : ℕ) (q t : ℝ) : ℂ :=
  ((iteratedDeriv k (Poles.principal l) t : ℝ) : ℂ) +
    ((q:ℂ)*Complex.I)*(jet (l+k) t : ℂ)

theorem smooth_real_jet (l k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k (Poles.principal l)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using smooth_principal l
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem smooth_sheet (l k : ℕ) (q : ℝ) : ContDiff ℝ ∞ (sheet l k q) :=
  (Complex.ofRealCLM.contDiff.comp (smooth_real_jet l k)).add
    ((contDiff_const (c := (q:ℂ)*Complex.I)).mul (Complex.ofRealCLM.contDiff.comp (smooth_jet (l+k))))

theorem sheet_diff (l k : ℕ) (q t : ℝ) :
    HasDerivAt (sheet l k q) (sheet l (k+1) q t) t := by
  have h := ((contDiff_infty_iff_deriv.mp (smooth_real_jet l k)).1 t).hasDerivAt
  have h' := (jet_derivative (l+k) t).ofReal_comp.const_mul ((q:ℂ)*Complex.I)
  unfold sheet
  simpa only [Pi.add_def,iteratedDeriv_succ, Nat.add_assoc] using h.ofReal_comp.add h'

theorem sheet_weight (l k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℝ, |q| ≤ Real.pi → ∀ t : ℝ,
      ‖sheet l k q t‖ ≤ A * ((1+|t|)^(l+1))⁻¹ := by
  obtain ⟨A,hA,h⟩ := principal_weighted l k
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    (jet_continuous (l+k)).continuousOn
  refine ⟨A+Real.pi*|B| * 2^(l+1),by positivity,?_⟩
  intro q hq t
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hr : ‖((iteratedDeriv k (Poles.principal l) t : ℝ) : ℂ)‖ * (1+|t|)^(l+1) ≤ A := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ (h t)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (abs_nonneg _)) (by omega)) (abs_nonneg _)
  have hi : ‖((q:ℂ)*Complex.I)*(jet (l+k) t : ℂ)‖ * (1+|t|)^(l+1) ≤
      Real.pi*|B| * 2^(l+1) := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real]
    by_cases ht : t ∈ Ioo (-1:ℝ) 1
    · exact mul_le_mul (mul_le_mul hq
        ((hB t (Ioo_subset_Icc_self ht)).trans (le_abs_self B))
        (norm_nonneg _) Real.pi_pos.le)
        (pow_le_pow_left₀ (by positivity) (by linarith [abs_lt.mpr ht]) _)
        (by positivity) (by positivity)
    · have he : jet (l+k) t = 0 := Poles.jets_zero bump_support (l+k) ht
      rw [he,norm_zero,mul_zero,zero_mul]
      positivity
  unfold sheet
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul]
  exact add_le_add hr hi

def sheetWeight (l : ℕ) (a b d : ℝ) (z : Plane) :=
  ((1+|Poles.poly a b d z|)^(l+1))⁻¹

theorem sheet_weight_pos (l : ℕ) (a b d : ℝ) (z : Plane) :
    0 < sheetWeight l a b d z := by unfold sheetWeight; positivity

theorem sheet_cap (a b d : ℝ) (l n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, |q| ≤ Real.pi →
      JetCap n (fun z => C * sheetWeight l a b d z)
        (fun z => sheet l k q (Poles.poly a b d z)) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨A,hA,h⟩ := sheet_weight l k
    exact ⟨A,hA,fun q hq z => h q hq (Poles.poly a b d z)⟩
  | succ n ih =>
    obtain ⟨A,hA,h⟩ := sheet_weight l k
    obtain ⟨B,hB,hb⟩ := ih (k+1)
    obtain ⟨K,hK,hk⟩ := direction_cap a b d n
    refine ⟨max A (2^n*B*K),hA.trans_le (le_max_left _ _),?_⟩
    intro q hq
    refine ⟨fun z => (h q hq _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sheet_weight_pos l a b d z).le),?_⟩
    intro v
    rw [scalar_chain a b d (sheet_diff l k q) v]
    apply jet_mono (jet_mul ((smooth_sheet l (k+1) q).comp (polynomial_smooth a b d))
      (smooth_direction a b d v) (hb q hq) (hk v))
    intro z
    have hw := sheet_weight_pos l a b d z
    unfold charge
    calc
      _ = (2^n*B*K) * sheetWeight l a b d z * sizeAt z^2 * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le) (sq_nonneg _)) (norm_nonneg _)

/-- Appendix B.1. Even where the derivative changes sign the imaginary
part vanishes in an open neighbourhood, by the quantitative gap. -/
theorem boundary_cap (a b d : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ JetCap n (fun z => C * sheetWeight l a b d z)
      (Poles.boundary l a b d) := by
  obtain ⟨C,hC,h⟩ := sheet_cap a b d l n 0
  refine ⟨C,hC,jet_local ?_⟩
  intro z
  have he (s : Plane) : Poles.boundary l a b d s =
      sheet l 0 (if Poles.slope a b d s < 0 then Real.pi else -Real.pi)
        (Poles.poly a b d s) := by
    apply Complex.ext <;> simp [Poles.boundary, sheet, jet, Complex.mul_re, Complex.mul_im]
  have hs := (slope_continuous a b d).tendsto z
  rcases lt_trichotomy (Poles.slope a b d z) 0 with hn | hz | hp
  · refine ⟨_,?_,h Real.pi (abs_of_pos Real.pi_pos).le⟩
    filter_upwards [hs.eventually (Iio_mem_nhds hn)] with y hy
    rw [he, if_pos (show Poles.slope a b d y < 0 from hy)]
  · have hgap : 1 < |Poles.poly a b d z| := by
      by_contra! hsmall
      have hd : 1 ≤ |Poles.slope a b d z| := (derivative_gap hsmall).1
      rw [hz,abs_zero] at hd
      norm_num at hd
    refine ⟨_,?_,h 0 (by rw [abs_zero]; exact Real.pi_pos.le)⟩
    have ht := (polynomial_smooth a b d).continuous.abs.tendsto z
    filter_upwards [ht.eventually (Ioi_mem_nhds hgap)] with y hy
    have hj : jet l (Poles.poly a b d y) = 0 := Poles.jets_zero bump_support l
      (fun ht' => not_le.mpr (show 1 < |Poles.poly a b d y| from hy)
        (abs_le.mpr ⟨ht'.1.le,ht'.2.le⟩))
    rw [he]
    simp [sheet,hj]
  · refine ⟨_,?_,h (-Real.pi) (by rw [abs_neg,abs_of_pos Real.pi_pos])⟩
    filter_upwards [hs.eventually (Ioi_mem_nhds hp)] with y hy
    rw [he, if_neg (not_lt.mpr (show 0 < Poles.slope a b d y from hy).le)]

def tailCap (B : ℝ) (p : ℕ) (z : Plane) := B * (sizeAt z ^ p)⁻¹

/-- The cubic separation is used before any directions are selected. -/
theorem candidate_cap {c : ℝ} (hc : 0 < c) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ JetCap D (tailCap C (3*(2*D+1))) (Poles.candidate c (2*D)) := by
  let l := 2*D
  obtain ⟨A,hA,ha⟩ := boundary_cap (-c/2) 0 (c/2) l D
  obtain ⟨B,hB,hb⟩ := boundary_cap (c/4) (c/3) (3*c/4) l D
  let K := ((8*loss c)^3)^(l+1)
  have hl : 0 < loss c := zero_lt_one.trans_le (loss_ge_one hc)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2^D*A*B*K,by positivity,?_⟩
  apply jet_mono (jet_mul (boundary_smooth l (-c/2) 0 (c/2))
    (boundary_smooth l (c/4) (c/3) (3*c/4)) ha hb)
  intro z
  let P := (1+|Poles.first c z|)^(l+1)
  let Q := (1+|Poles.second c z|)^(l+1)
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hr := size_pos z
  have hw : sizeAt z ^ (3*(l+1)) ≤ K*(P*Q) := by
    have h := pow_le_pow_left₀ (pow_nonneg hr.le 3) (global_product_lower hc z) (l+1)
    rw [← pow_mul,mul_pow ((8*loss c)^3),mul_pow (1+|Poles.first c z|)] at h
    exact h
  change 2^D * (A * P⁻¹) * (B * Q⁻¹) ≤ 2^D*A*B*K * (sizeAt z ^ (3*(l+1)))⁻¹
  conv_rhs => rw [← div_eq_mul_inv]
  calc
    _ = (2^D*A*B) / (P*Q) := by rw [div_eq_mul_inv,mul_inv]; ring
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2^D*A*B)))

theorem candidate_hg {c : ℝ} (hc : 0 < c) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ D → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤
        C * ((1 + |z 0| + |z 1|)^D)⁻¹ := by
  obtain ⟨C,hC,h⟩ := candidate_cap hc D
  refine ⟨C,hC,?_⟩
  intro i _ hi z
  apply (cap_frechet (candidate_smooth c (2*D)) h i hi z).trans
  have hz := size_pos z
  change C * (sizeAt z ^ (3*(2*D+1)))⁻¹ * sizeAt z ^ (2*i) ≤ C * (sizeAt z ^ D)⁻¹
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (size_ge z) (by omega)) hC.le

theorem jet_imag {n : ℕ} {W : Plane → ℝ} {G : Plane → ℂ}
    (hs : ContDiff ℝ ∞ G) (h : JetCap n W G) :
    JetCap n W (imagPart G) := by
  have hv (f : Plane → ℂ) (z : Plane) : ‖imagPart f z‖ ≤ ‖f z‖ := by
    rw [imagPart,Complex.norm_real,Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  induction n generalizing W G with
  | zero => exact fun z => (hv G z).trans (h z)
  | succ n ih =>
    refine ⟨fun z => (hv G z).trans (h.1 z),?_⟩
    intro v
    let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
    have he : along (imagPart G) v = imagPart (along G v) := by
      funext z
      have hd := (L.hasFDerivAt.comp z ((contDiff_infty_iff_fderiv.mp hs).1 z).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hd v
    rw [he]
    exact ih (smooth_along hs v) (h.2 v)

#print axioms coord_cost_pos
#print axioms coordinate_cap
#print axioms smooth_part
#print axioms smooth_direction
#print axioms part_cap
#print axioms direction_cap
#print axioms scalar_chain
#print axioms jet_local
#print axioms smooth_real_jet
#print axioms smooth_sheet
#print axioms sheet_diff
#print axioms sheet_weight
#print axioms sheet_weight_pos
#print axioms sheet_cap
#print axioms boundary_cap
#print axioms candidate_cap
#print axioms candidate_hg
#print axioms jet_imag
end Helmholtz.Concentration.Lines
end

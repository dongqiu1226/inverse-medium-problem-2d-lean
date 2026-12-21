import MomentTails

/- Appendix B.1, lines 2893–2903. A pointwise upper bound W applies to
every choice of directions. Each differentiated slot costs R² ‖v‖.
The derivative is always that of the supplied function. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def along (f : Plane → ℂ) (v z : Plane) := fderiv ℝ f z v

def charge (W : Plane → ℝ) (v z : Plane) := W z * sizeAt z ^ 2 * ‖v‖

def JetCap : ℕ → (Plane → ℝ) → (Plane → ℂ) → Prop
  | 0, W, f => ∀ z, ‖f z‖ ≤ W z
  | n+1, W, f => (∀ z, ‖f z‖ ≤ W z) ∧ ∀ v, JetCap n (charge W v) (along f v)

theorem size_ge (z : Plane) : 1 ≤ sizeAt z := by
  unfold sizeAt
  linarith [abs_nonneg (z 0), abs_nonneg (z 1)]

theorem size_pos (z : Plane) : 0 < sizeAt z := zero_lt_one.trans_le (size_ge z)

theorem smooth_along {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (along f v) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem jet_value {n : ℕ} {W : Plane → ℝ} {f : Plane → ℂ}
    (h : JetCap n W f) : ∀ z, ‖f z‖ ≤ W z := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem jet_mono {n : ℕ} {V W : Plane → ℝ} {f : Plane → ℂ}
    (h : JetCap n V f) (hle : ∀ z, V z ≤ W z) : JetCap n W f := by
  induction n generalizing V W f with
  | zero => exact fun z => (h z).trans (hle z)
  | succ n ih =>
    refine ⟨fun z => (h.1 z).trans (hle z),fun v => ih (h.2 v) ?_⟩
    intro z
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle z) (sq_nonneg _)) (norm_nonneg _)

theorem jet_drop {n : ℕ} {W : Plane → ℝ} {f : Plane → ℂ}
    (h : JetCap (n+1) W f) : JetCap n W f := by
  induction n generalizing W f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun v => ih (h.2 v)⟩

theorem jet_const (n : ℕ) (a : ℂ) {W : Plane → ℝ}
    (h : ∀ z, ‖a‖ ≤ W z) : JetCap n W (fun _ => a) := by
  induction n generalizing a W with
  | zero => exact h
  | succ n ih =>
    refine ⟨h,?_⟩
    intro v
    have he : along (fun _ => a) v = fun _ => 0 := by
      funext z
      simp [along]
    rw [he]
    apply ih
    intro z
    have h₀ := (norm_nonneg _).trans (h z)
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg h₀ (sq_nonneg _)) (norm_nonneg _)

theorem jet_add {n : ℕ} {V W : Plane → ℝ} {f g : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetCap n V f) (k : JetCap n W g) :
    JetCap n (fun z => V z + W z) (fun z => f z + g z) := by
  induction n generalizing f g V W with
  | zero => exact fun z => (norm_add_le _ _).trans (add_le_add (h z) (k z))
  | succ n ih =>
    refine ⟨fun z => (norm_add_le _ _).trans (add_le_add (h.1 z) (k.1 z)),?_⟩
    intro v
    have he : along (fun z => f z + g z) v = fun z => along f v z + along g v z := by
      funext z
      have hd := (((contDiff_infty_iff_fderiv.mp hf).1 z).hasFDerivAt.add
        ((contDiff_infty_iff_fderiv.mp hg).1 z).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hd v
    rw [he]
    apply jet_mono (ih (smooth_along hf v) (smooth_along hg v) (h.2 v) (k.2 v))
    intro z
    unfold charge
    exact le_of_eq (by ring)

theorem along_mul {f g : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v : Plane) :
    along (fun z => f z * g z) v =
      fun z => f z * along g v z + g z * along f v z := by
  funext z
  have hd := (((contDiff_infty_iff_fderiv.mp hf).1 z).hasFDerivAt.mul
    ((contDiff_infty_iff_fderiv.mp hg).1 z).hasFDerivAt).fderiv
  simpa only [along,Pi.mul_def,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul] using DFunLike.congr_fun hd v

/-- Each use of the product rule creates two contributions. -/
theorem jet_mul {n : ℕ} {V W : Plane → ℝ} {f g : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetCap n V f) (k : JetCap n W g) :
    JetCap n (fun z => 2^n * V z * W z) (fun z => f z * g z) := by
  induction n generalizing f g V W with
  | zero =>
    intro z
    simp only [norm_mul,pow_zero,one_mul]
    exact mul_le_mul (h z) (k z) (norm_nonneg _) ((norm_nonneg _).trans (h z))
  | succ n ih =>
    constructor
    · intro z
      have hv := (norm_nonneg _).trans (h.1 z)
      have hw := (norm_nonneg _).trans (k.1 z)
      rw [norm_mul]
      apply (mul_le_mul (h.1 z) (k.1 z) (norm_nonneg _) hv).trans
      change V z * W z ≤ 2^(n+1)*V z*W z
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hv hw) (one_le_pow₀ (by norm_num))
    · intro v
      rw [along_mul hf hg v]
      have hu := ih hf (smooth_along hg v) (jet_drop h) (k.2 v)
      have hv := ih hg (smooth_along hf v) (jet_drop k) (h.2 v)
      apply jet_mono (jet_add (hf.mul (smooth_along hg v))
        (hg.mul (smooth_along hf v)) hu hv)
      intro z
      unfold charge
      rw [pow_succ (2:ℝ) n]
      exact le_of_eq (by ring)

/-- Evaluation at a fixed tuple of directions, as a bounded real linear map. -/
def atTuple {n : ℕ} (m : Fin n → Plane) :
    (Plane [×n]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A m
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    (∏ i, ‖m i‖) (by
      intro A
      change ‖A m‖ ≤ _ * ‖A‖
      rw [mul_comm]
      exact A.le_opNorm m)

theorem finite_succ {f : Plane → ℂ} {n : ℕ} :
    ContDiff ℝ (n+1 : ℕ) f ↔ Differentiable ℝ f ∧ ContDiff ℝ n (fderiv ℝ f) := by
  simp [Nat.cast_succ,contDiff_succ_iff_fderiv]

theorem finite_along {f : Plane → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) (v : Plane) : ContDiff ℝ n (along f v) :=
  (finite_succ.mp hf).2.clm_apply contDiff_const

theorem derivative_fixed_tuple {f : Plane → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) (m : Fin n → Plane) (x v : Plane) :
    fderiv ℝ (fun z => iteratedFDeriv ℝ n f z m) x v =
      iteratedFDeriv ℝ (n+1) f x (Fin.cons v m) := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have he := ((atTuple m).hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact DFunLike.congr_fun he v

theorem along_iterated {f : Plane → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) (v : Plane) (x : Plane) (m : Fin n → Plane) :
    iteratedFDeriv ℝ n (along f v) x m =
      iteratedFDeriv ℝ (n+1) f x (Fin.snoc m v) := by
  induction n generalizing x with
  | zero =>
    have hm : (Fin.snoc m v : Fin 1 → Plane) = Fin.cons v m := by
      funext i
      fin_cases i
      change (Fin.snoc m v : Fin 1 → Plane) (Fin.last 0) = _
      rw [Fin.snoc_last]
      rfl
    rw [hm,← derivative_fixed_tuple hf m x v]
    simp only [iteratedFDeriv_zero_apply,along]
  | succ n ih =>
    have hm : (Fin.cons (m 0) (Fin.tail m) : Fin (n+1) → Plane) = m := by
      funext i
      exact Fin.cases rfl (fun j => by rw [Fin.cons_succ]; rfl) i
    have heq : (Fin.snoc m v : Fin (n+2) → Plane) =
        Fin.cons (m 0) (Fin.snoc (Fin.tail m) v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (Fin.snoc m v : Fin (n+2) → Plane) (0 : Fin (n+1)).castSucc = _
        rw [Fin.snoc_castSucc,Fin.cons_zero]
      · rw [Fin.cons_succ]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · change (Fin.snoc m v : Fin (n+2) → Plane) (Fin.last (n+1)) = _
          rw [Fin.snoc_last, Fin.snoc_last]
        · change (Fin.snoc m v : Fin (n+2) → Plane) k.succ.castSucc = _
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          rfl
    have he : (fun z => iteratedFDeriv ℝ n (along f v) z (Fin.tail m)) =
        fun z => iteratedFDeriv ℝ (n+1) f z (Fin.snoc (Fin.tail m) v) :=
      funext fun z => ih
        (hf.of_le (by exact_mod_cast Nat.le_succ (n+1))) z (Fin.tail m)
    calc
      _ = fderiv ℝ (fun z => iteratedFDeriv ℝ n (along f v) z (Fin.tail m)) x (m 0) :=
        (by
          have h := derivative_fixed_tuple (finite_along hf v) (Fin.tail m) x (m 0)
          rw [hm] at h
          exact h.symm)
      _ = _ := by rw [he,derivative_fixed_tuple hf, ← heq]

theorem cap_frechet {n : ℕ} {W : Plane → ℝ} {f : Plane → ℂ}
    (hs : ContDiff ℝ ∞ f) (h : JetCap n W f) (i : ℕ) (hi : i ≤ n) (z : Plane) :
    ‖iteratedFDeriv ℝ i f z‖ ≤ W z * sizeAt z ^ (2*i) := by
  induction i generalizing f n W with
  | zero =>
    simpa only [Nat.mul_zero,pow_zero,mul_one,norm_iteratedFDeriv_zero] using jet_value h z
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hW : 0 ≤ W z := (norm_nonneg _).trans (jet_value h z)
      have hz := size_pos z
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro m
      let v := m (Fin.last i)
      let u : Fin i → Plane := fun j => m j.castSucc
      have hm : (Fin.snoc u v : Fin (i+1) → Plane) = m := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
      have hi' := ih (f := along f v) (n := n) (W := charge W v)
        (smooth_along hs v) (h.2 v) (Nat.le_of_succ_le_succ hi)
      have ha := (iteratedFDeriv ℝ i (along f v) z).le_opNorm u
      have hs' : ContDiff ℝ (i+1 : ℕ) f :=
        hs.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)
      rw [along_iterated hs' v z u,hm] at ha
      apply ha.trans
      apply (mul_le_mul_of_nonneg_right hi' (by positivity :
        0 ≤ ∏ k, ‖u k‖)).trans
      rw [Fin.prod_univ_castSucc (fun j => ‖m j‖)]
      change charge W v z * sizeAt z ^ (2*i) * (∏ j, ‖u j‖) ≤
        W z * sizeAt z ^ (2*(i+1)) * ((∏ j, ‖u j‖) * ‖v‖)
      unfold charge
      rw [Nat.mul_add, Nat.mul_one,pow_add]
      exact le_of_eq (by ring)

#print axioms size_ge
#print axioms size_pos
#print axioms smooth_along
#print axioms jet_value
#print axioms jet_mono
#print axioms jet_drop
#print axioms jet_const
#print axioms jet_add
#print axioms along_mul
#print axioms jet_mul
#print axioms finite_succ
#print axioms finite_along
#print axioms derivative_fixed_tuple
#print axioms along_iterated
#print axioms cap_frechet
end Helmholtz.Concentration.Lines
end

import WaveExponent

/-!
Lemma 3.1, lines 615–623. Unweight the two graph components before
applying interior regularity. The resulting free Laplacian graph and
restriction operator do not depend on the medium.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Helmholtz.WaveWindow.FirstWave.PlanarTests

section Linear
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Package pointwise expressions, allowing the input L² representatives
to satisfy additivity and homogeneity only almost everywhere. -/
def realizeLinear (F : E → Field) (hm : ∀ u, MemLp (F u) 2 volume)
    (ha : ∀ u v, F (u+v) =ᵐ[volume] F u + F v)
    (hs : ∀ (c : ℂ) u, F (c • u) =ᵐ[volume] c • F u) : E →ₗ[ℂ] Space where
  toFun := fun u => (hm u).toLp _
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [(hm (u+v)).coeFn_toLp, Lp.coeFn_add ((hm u).toLp _) ((hm v).toLp _),
      (hm u).coeFn_toLp, (hm v).coeFn_toLp, ha u v] with x h h₁ h₂ h₃ h₄
    rw [h, h₁, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply]
  map_smul' := by
    intro c u
    apply Lp.ext
    filter_upwards [(hm (c • u)).coeFn_toLp, Lp.coeFn_smul c ((hm u).toLp _),
      (hm u).coeFn_toLp, hs c u] with x h h₁ h₂ h₃
    rw [RingHom.id_apply, h, h₁, Pi.smul_apply, h₂, h₃, Pi.smul_apply]

end Linear

section Multi
variable {q : Point → ℝ} {K : ℝ}

def multField (q : Point → ℝ) (u : Space) (x : Point) := (q x : ℂ) * u x

theorem mult_mem (hq : Measurable q) (hb : ∀ x, |q x| ≤ K) (u : Space) :
    MemLp (multField q u) 2 volume := by
  have hm : AEStronglyMeasurable (multField q u) volume :=
    (Complex.continuous_ofReal.measurable.comp hq).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  have h : MemLp (fun x => K * ‖u x‖) 2 volume := (Lp.memLp u).norm.const_smul K
  refine h.mono' hm (Eventually.of_forall fun x => ?_)
  rw [multField, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

def multLinear (hq : Measurable q) (hb : ∀ x, |q x| ≤ K) : Space →ₗ[ℂ] Space := by
  refine realizeLinear (multField q) (mult_mem hq hb) ?_ ?_
  · intro u v
    filter_upwards [Lp.coeFn_add u v] with x h
    simp only [multField, h, Pi.add_apply, mul_add]
  · intro c u
    filter_upwards [Lp.coeFn_smul c u] with x h
    simp only [multField, h, Pi.smul_apply, smul_eq_mul]
    ring

theorem mult_bound (hq : Measurable q) (hb : ∀ x, |q x| ≤ K) (u : Space) :
    ‖multLinear hq hb u‖ ≤ K * ‖u‖ := by
  have hk := (abs_nonneg _).trans (hb 0)
  calc
    _ ≤ ‖(K : ℂ) • u‖ := by
      apply Lp.norm_le_norm_of_ae_le
      have he : (fun x => multLinear hq hb u x) =ᵐ[volume] multField q u :=
        (mult_mem hq hb u).coeFn_toLp
      filter_upwards [he, Lp.coeFn_smul (K : ℂ) u] with x hx h
      rw [hx, h, multField, Pi.smul_apply, norm_mul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]

def mult (hq : Measurable q) (hb : ∀ x, |q x| ≤ K) : Space →L[ℂ] Space :=
  (multLinear hq hb).mkContinuous K (mult_bound hq hb)

theorem mult_ae (hq : Measurable q) (hb : ∀ x, |q x| ≤ K) (u : Space) :
    (fun x => mult hq hb u x) =ᵐ[volume] multField q u :=
  (mult_mem hq hb u).coeFn_toLp

theorem mult_pair (hq : Measurable q) (hb : ∀ x, |q x| ≤ K) (u v : Space) :
    inner ℂ (mult hq hb u) v = inner ℂ u (mult hq hb v) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae hq hb u, mult_ae hq hb v] with x hx hy
  simp only [RCLike.inner_apply', hx, hy, multField, map_mul, Complex.conj_ofReal]
  ring

end Multi

theorem plain_mem (f : Sample) : MemLp f.val 2 volume :=
  disk_mem (regular_axis f 0).1.continuous (fun x h => (regular_axis f 0).2.2.2 x h.le)

theorem lap_mem (f : Sample) : MemLp (negLap f.val) 2 volume :=
  disk_mem (lap_cont f) (fun _ hx => lap_zero f.property hx)

def plain (f : Sample) : Space := (plain_mem f).toLp _
def lap (f : Sample) : Space := (lap_mem f).toLp _

theorem plain_ae (f : Sample) : (fun x => plain f x) =ᵐ[volume] f.val :=
  (plain_mem f).coeFn_toLp

theorem lap_ae (f : Sample) : (fun x => lap f x) =ᵐ[volume] negLap f.val :=
  (lap_mem f).coeFn_toLp

section Weights
variable {n : Point → ℝ} {m B : ℝ}

theorem sqrt_upper (hb : ∀ x, n x ≤ B) (x : Point) :
    |Real.sqrt (n x)| ≤ Real.sqrt B := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hb x)

theorem sqrt_lower (hm : 0 < m) (hl : ∀ x, m ≤ n x) (x : Point) :
    |(Real.sqrt (n x))⁻¹| ≤ (Real.sqrt m)⁻¹ := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [one_div] using
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (hl x))

def up (hn : Continuous n) (hb : ∀ x, n x ≤ B) : Space →L[ℂ] Space :=
  mult hn.sqrt.measurable (sqrt_upper hb)

def down (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x) : Space →L[ℂ] Space :=
  mult hn.sqrt.measurable.inv (sqrt_lower hm hl)

theorem up_ae (hn : Continuous n) (hb : ∀ x, n x ≤ B) (u : Space) :
    ∀ᵐ x : Point, up hn hb u x = (Real.sqrt (n x) : ℂ) * u x :=
  mult_ae hn.sqrt.measurable (sqrt_upper hb) u

theorem down_ae (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x) (u : Space) :
    ∀ᵐ x : Point, down hn hm hl u x = (Real.sqrt (n x) : ℂ)⁻¹ * u x := by
  filter_upwards [mult_ae hn.sqrt.measurable.inv (sqrt_lower hm hl) u] with x hx
  simpa only [down, multField, Pi.inv_apply, Complex.ofReal_inv] using hx

theorem up_down (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x)
    (hb : ∀ x, n x ≤ B) (u : Space) : up hn hb (down hn hm hl u) = u := by
  apply Lp.ext
  filter_upwards [up_ae hn hb (down hn hm hl u), down_ae hn hm hl u] with x hx hy
  rw [hx, hy, mul_inv_cancel_left₀ (sqrt_ne (hm.trans_le (hl x)))]

theorem down_up (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x)
    (hb : ∀ x, n x ≤ B) (u : Space) : down hn hm hl (up hn hb u) = u := by
  apply Lp.ext
  filter_upwards [down_ae hn hm hl (up hn hb u), up_ae hn hb u] with x hx hy
  rw [hx, hy, inv_mul_cancel_left₀ (sqrt_ne (hm.trans_le (hl x)))]

theorem test_up (hn : Continuous n) (hb : ∀ x, n x ≤ B) (f : Sample) :
    up hn hb (plain f) = value hn f := by
  apply Lp.ext
  filter_upwards [up_ae hn hb (plain f), plain_ae f, value_ae hn f] with x hx hy hz
  rw [hx, hy, hz, valField]

theorem test_down (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x)
    (hpos : ∀ x, 0 < n x) (f : Sample) :
    down hn hm hl (lap f) = operator hn hpos f := by
  apply Lp.ext
  filter_upwards [down_ae hn hm hl (lap f), lap_ae f, op_ae hn hpos f] with x hx hy hz
  rw [hx, hy, hz, opField]

theorem up_pair (hn : Continuous n) (hb : ∀ x, n x ≤ B) (u v : Space) :
    inner ℂ (up hn hb u) v = inner ℂ u (up hn hb v) :=
  mult_pair hn.sqrt.measurable (sqrt_upper hb) u v

theorem down_pair (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x) (u v : Space) :
    inner ℂ (down hn hm hl u) v = inner ℂ u (down hn hm hl v) :=
  mult_pair hn.sqrt.measurable.inv (sqrt_lower hm hl) u v

theorem up_bound (hn : Continuous n) (hb : ∀ x, n x ≤ B) (u : Space) :
    ‖up hn hb u‖ ≤ Real.sqrt B * ‖u‖ :=
  mult_bound hn.sqrt.measurable (sqrt_upper hb) u

theorem down_bound (hn : Continuous n) (hm : 0 < m) (hl : ∀ x, m ≤ n x) (u : Space) :
    ‖down hn hm hl u‖ ≤ (Real.sqrt m)⁻¹ * ‖u‖ :=
  mult_bound hn.sqrt.measurable.inv (sqrt_lower hm hl) u

theorem up_squared (hn : Continuous n) (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B) (u : Space) :
    ∀ᵐ x : Point, up hn hb (up hn hb u) x = (n x : ℂ) * u x := by
  filter_upwards [up_ae hn hb (up hn hb u), up_ae hn hb u] with x hx hy
  rw [hx, hy, ← mul_assoc, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (hpos x).le]
end Weights

/-- The spatial graph is now independent of n. -/
def weakMap (F : Sample → Space) : Space →ₗ[ℂ] (Sample → ℂ) where
  toFun := fun x f => inner ℂ (F f) x
  map_add' := by intro x y; funext f; exact inner_add_right _ _ _
  map_smul' := by intro c x; funext f; exact inner_smul_right _ _ _

theorem free_closed :
    IsClosed {p : Space × Space | weakMap lap p.1 = weakMap plain p.2} := by
  have he : {p : Space × Space | weakMap lap p.1 = weakMap plain p.2} =
      ⋂ f : Sample, {p : Space × Space | inner ℂ (lap f) p.1 = inner ℂ (plain f) p.2} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h f => congrFun h f, fun h => funext h⟩
  rw [he]
  exact isClosed_iInter fun f =>
    isClosed_eq ((innerSL ℂ (lap f)).continuous.comp continuous_fst)
      ((innerSL ℂ (plain f)).continuous.comp continuous_snd)

def freeCost (m B T : ℝ) :=
  ((Real.sqrt m)⁻¹ + Real.sqrt B) * timeCost T * Real.sqrt B

theorem freeCost_nonneg (m B T : ℝ) : 0 ≤ freeCost m B T := by
  unfold freeCost timeCost
  positivity

theorem graph_growth {n : Point → ℝ} {m B T : ℝ} (hn : Continuous n)
    (hm : 0 < m) (hl : ∀ x, m ≤ n x) (hb : ∀ x, n x ≤ B) (z : ℂ) (H W : Space)
    (hw : ‖W‖ ≤ timeCost T * (1+‖z‖) * Real.exp (T*|z.im|) * ‖up hn hb H‖) :
    ‖down hn hm hl W‖ + ‖z^2 • up hn hb W‖ ≤
      freeCost m B T * (1+‖z‖)^3 * Real.exp (T*|z.im|) * ‖H‖ := by
  let a := (Real.sqrt m)⁻¹
  let b := Real.sqrt B
  have ha : 0 ≤ a := by unfold a; positivity
  have hb' : 0 ≤ b := Real.sqrt_nonneg _
  have htime : 0 ≤ timeCost T := by unfold timeCost; positivity
  have hscalar : a + ‖z‖^2 * b ≤ (a+b) * (1+‖z‖)^2 := by
    nlinarith only [hb', mul_nonneg ha (norm_nonneg z),
      mul_nonneg hb' (norm_nonneg z), mul_nonneg ha (sq_nonneg ‖z‖)]
  rw [norm_smul, norm_pow]
  calc
    _ ≤ a*‖W‖ + ‖z‖^2 * (b * ‖W‖) := add_le_add (down_bound hn hm hl W)
      (mul_le_mul_of_nonneg_left (up_bound hn hb W) (sq_nonneg _))
    _ = (a + ‖z‖^2*b)*‖W‖ := by ring
    _ ≤ (a+b)*(1+‖z‖)^2 *
        (timeCost T * (1+‖z‖) * Real.exp (T*|z.im|) * (b*‖H‖)) :=
      mul_le_mul hscalar (hw.trans (mul_le_mul_of_nonneg_left (up_bound hn hb H)
        (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by unfold freeCost a b; ring

/-- C. The zero datum is fixed before choosing z. The right-side field
is z²nu in the ordinary (unweighted) space. Both graph components are
entire and the cubic cost has no dependence on the individual n. -/
theorem free_entire {n : Point → ℝ} {m B R T : ℝ}
    (hm : 0 < m) (hR : 0 ≤ R)
    (hn : Continuous n) (hl : ∀ x, m ≤ n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (hT : observationTime B R ≤ T) (H : Space)
    (harm : ∀ f : Sample, inner ℂ (lap f) H = 0) :
    ∃ u y : ℂ → Space, Differentiable ℂ u ∧ Differentiable ℂ y ∧
      u 0 = H ∧ y 0 = 0 ∧
      (∀ z, weakMap lap (u z) = weakMap plain (y z)) ∧
      (∀ z, ∀ᵐ x : Point, y z x = z^2 * (n x : ℂ) * u z x) ∧
      ∀ z, ‖u z‖ + ‖y z‖ ≤ freeCost m B T * (1+‖z‖)^3 *
        Real.exp (T*|z.im|) * ‖H‖ := by
  have hp : ∀ x, 0 < n x := fun x => hm.trans_le (hl x)
  have hh (f : Sample) : inner ℂ (operator hn hp f) (up hn hb H) = 0 := by
    rw [← test_down hn hm hl hp, down_pair, down_up, harm]
  obtain ⟨W, hd, h₀, hw, hg⟩ := weighted_entire hR hn hp hb res hT (up hn hb H) hh
  let u := fun z => down hn hm hl (W z)
  let y := fun z : ℂ => z^2 • up hn hb (W z)
  refine ⟨u, y, ?_, ?_, ?_, ?_, ?_, ?_, fun z => graph_growth hn hm hl hb z H _ (hg z)⟩
  · exact (down hn hm hl).differentiable.comp hd
  · unfold y
    fun_prop
  · rw [show u 0 = down hn hm hl (W 0) from rfl, h₀, down_up]
  · simp [y]
  · intro z
    funext f
    change inner ℂ (lap f) (down hn hm hl (W z)) =
      inner ℂ (plain f) (z^2 • up hn hb (W z))
    rw [← down_pair, test_down hn hm hl hp, inner_smul_right, ← up_pair, test_up, hw]
  · intro z
    have he : up hn hb (u z) = W z := up_down hn hm hl hb (W z)
    have hmul := up_squared hn hp hb (u z)
    rw [he] at hmul
    filter_upwards [hmul, Lp.coeFn_smul (z^2) (up hn hb (W z))] with x hx hy
    change (z^2 • up hn hb (W z)) x = _
    rw [hy, Pi.smul_apply, smul_eq_mul, hx, mul_assoc]

#print axioms mult_mem
#print axioms mult_bound
#print axioms mult_ae
#print axioms mult_pair
#print axioms plain_mem
#print axioms lap_mem
#print axioms plain_ae
#print axioms lap_ae
#print axioms sqrt_upper
#print axioms sqrt_lower
#print axioms up_ae
#print axioms down_ae
#print axioms up_down
#print axioms down_up
#print axioms test_up
#print axioms test_down
#print axioms up_pair
#print axioms down_pair
#print axioms up_bound
#print axioms down_bound
#print axioms up_squared
#print axioms free_closed
#print axioms freeCost_nonneg
#print axioms graph_growth
#print axioms free_entire

end Helmholtz.WaveWindow.FirstWave.PlanarTests
end

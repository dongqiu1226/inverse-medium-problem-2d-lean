import PlanarTests

/-!
Lemma 3.1, lines 573–606. Realize the weighted graph in unweighted
Hilbert spaces by using multiplication by √n. Its two operators are
u ↦ √n u and u ↦ (-Δu)/√n. No derivative of n is taken.
-/
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Helmholtz.WaveWindow.FirstWave.PlanarTests

theorem dir_add (e : Point) {u v : Field} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) : dir e (u+v) = dir e u + dir e v := by
  funext x
  have hd := (line_deriv (hu.add hv) x e 0).unique
    ((line_deriv hu x e 0).add (line_deriv hv x e 0))
  simpa only [zero_smul, add_zero, Pi.add_apply] using hd

theorem dir_smul (e : Point) (c : ℂ) {u : Field} (hu : Differentiable ℝ u) :
    dir e (c • u) = c • dir e u := by
  funext x
  have hd := (line_deriv (hu.const_smul c) x e 0).unique
    ((line_deriv hu x e 0).const_smul c)
  simpa only [zero_smul, add_zero, Pi.smul_apply] using hd

theorem regular_zero (e : Point) : Regular e 0 := by
  have h : dir e 0 = 0 := by
    funext x
    simp [dir]
  unfold Regular
  rw [h, h]
  exact ⟨differentiable_const _, differentiable_const _, continuous_const, fun _ _ => rfl⟩

theorem regular_add {e : Point} {u v : Field} (hu : Regular e u) (hv : Regular e v) :
    Regular e (u+v) := by
  unfold Regular
  rw [dir_add e hu.1 hv.1, dir_add e hu.2.1 hv.2.1]
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, hu.2.2.1.add hv.2.2.1, ?_⟩
  intro x hx
  simp [hu.2.2.2 x hx, hv.2.2.2 x hx]

theorem regular_smul {e : Point} {u : Field} (c : ℂ) (hu : Regular e u) :
    Regular e (c • u) := by
  unfold Regular
  rw [dir_smul e c hu.1, dir_smul e c hu.2.1]
  refine ⟨hu.1.const_smul c, hu.2.1.const_smul c, continuous_const.smul hu.2.2.1, ?_⟩
  intro x hx
  simp [hu.2.2.2 x hx]

/-- The vector space consists of actual spatial test functions. -/
def domain : Submodule ℂ Field where
  carrier := {f | Test f}
  zero_mem' := ⟨regular_zero _, regular_zero _⟩
  add_mem' := by
    intro u v hu hv
    change Test u at hu
    change Test v at hv
    exact ⟨regular_add hu.1 hv.1, regular_add hu.2 hv.2⟩
  smul_mem' := by
    intro c u hu
    change Test u at hu
    exact ⟨regular_smul c hu.1, regular_smul c hu.2⟩

abbrev Sample := ↥domain
abbrev Space := Lp ℂ 2 (volume : Measure Point)
abbrev Gradient := PiLp 2 (fun _ : Fin 2 => Space)

theorem regular_axis (f : Sample) (i : Fin 2) : Regular (axis i) f.val := by
  have h : Test f.val := f.property
  fin_cases i
  · exact h.1
  · exact h.2

theorem lap_cont (f : Sample) : Continuous (negLap f.val) :=
  ((regular_axis f 0).2.2.1.add (regular_axis f 1).2.2.1).neg

theorem lap_add (u v : Sample) : negLap (u+v).val = negLap u.val + negLap v.val := by
  have d (i : Fin 2) := dir_add (axis i) (regular_axis u i).1 (regular_axis v i).1
  have h (i : Fin 2) := dir_add (axis i) (regular_axis u i).2.1 (regular_axis v i).2.1
  change negLap (u.val+v.val) = _
  funext x
  simp only [negLap, d₀, d₁, d, h, Pi.add_apply]
  abel

theorem lap_smul (c : ℂ) (u : Sample) : negLap (c • u).val = c • negLap u.val := by
  have d (i : Fin 2) := dir_smul (axis i) c (regular_axis u i).1
  have h (i : Fin 2) := dir_smul (axis i) c (regular_axis u i).2.1
  change negLap (c • u.val) = _
  funext x
  simp only [negLap, d₀, d₁, d, h, Pi.smul_apply, smul_neg, smul_add]

theorem disk_mem {f : Field} (hc : Continuous f) (hs : ∀ x, 7 < ‖x‖ → f x = 0) :
    MemLp f 2 volume := by
  have hi := disk_integrable hc hs
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  apply disk_integrable (hc.norm.pow 2)
  intro x hx
  simp [hs x hx]

def lift (F : Sample → Field) (hm : ∀ f, MemLp (F f) 2 volume)
    (ha : ∀ f g, F (f+g) = F f + F g) (hs : ∀ (c : ℂ) f, F (c • f) = c • F f) :
    Sample →ₗ[ℂ] Space where
  toFun := fun f => (hm f).toLp _
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [(hm (f+g)).coeFn_toLp, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _),
      (hm f).coeFn_toLp, (hm g).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, ha, Pi.add_apply]
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [(hm (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hm f).toLp _),
      (hm f).coeFn_toLp] with x h₁ h₂ h₃
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, hs, Pi.smul_apply]

def compField (i : Fin 2) (f : Sample) := dir (axis i) f.val

theorem comp_mem (i : Fin 2) (f : Sample) : MemLp (compField i f) 2 volume :=
  disk_mem (regular_axis f i).2.1.continuous (fun _ hx => dir_zero (regular_axis f i) hx)

def component (i : Fin 2) : Sample →ₗ[ℂ] Space :=
  lift (compField i) (comp_mem i)
    (fun f g => dir_add _ (regular_axis f i).1 (regular_axis g i).1)
    (fun c f => dir_smul _ c (regular_axis f i).1)

def gradient : Sample →ₗ[ℂ] Gradient where
  toFun := fun f => WithLp.toLp 2 (fun i => component i f)
  map_add' := by
    intro f g
    apply PiLp.ext
    intro i
    exact map_add (component i) f g
  map_smul' := by
    intro c f
    apply PiLp.ext
    intro i
    exact map_smul (component i) c f

theorem component_ae (i : Fin 2) (f : Sample) :
    (fun x => component i f x) =ᵐ[volume] compField i f :=
  (comp_mem i f).coeFn_toLp

theorem comp_pair (i : Fin 2) (f g : Sample) :
    inner ℂ (component i f) (component i g) =
      ∫ x, conj (compField i f x) * compField i g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [component_ae i f, component_ae i g] with x hx hy
  simp only [RCLike.inner_apply', hx, hy, mul_comm]

theorem comp_norm (i : Fin 2) (f : Sample) :
    ‖component i f‖ ^ 2 = ∫ x, ‖compField i f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [component_ae i f] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

theorem grad_norm (f : Sample) :
    ‖gradient f‖^2 = ‖component 0 f‖^2 + ‖component 1 f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  <;> rfl

variable {n : Point → ℝ}

def valField (n : Point → ℝ) (f : Sample) (x : Point) :=
  (Real.sqrt (n x) : ℂ) * f.val x

def opField (n : Point → ℝ) (f : Sample) (x : Point) :=
  (Real.sqrt (n x) : ℂ)⁻¹ * negLap f.val x

theorem val_mem (hn : Continuous n) (f : Sample) : MemLp (valField n f) 2 volume := by
  refine disk_mem ((Complex.continuous_ofReal.comp hn.sqrt).mul
    (regular_axis f 0).1.continuous) ?_
  intro x hx
  simp [valField, (regular_axis f 0).2.2.2 x hx.le]

theorem sqrt_ne {c : ℝ} (h : 0 < c) : (Real.sqrt c : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr h).ne'

theorem op_mem (hn : Continuous n) (hpos : ∀ x, 0 < n x) (f : Sample) :
    MemLp (opField n f) 2 volume := by
  have hs : Continuous (fun x => (Real.sqrt (n x) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp hn.sqrt).inv₀ (fun x => sqrt_ne (hpos x))
  refine disk_mem (hs.mul (lap_cont f)) ?_
  intro x hx
  simp [opField, lap_zero f.property hx]

def value (hn : Continuous n) : Sample →ₗ[ℂ] Space := by
  refine lift (valField n) (val_mem hn) ?_ ?_
  · intro f g
    funext x
    simp [valField, mul_add]
  · intro c f
    funext x
    change (Real.sqrt (n x) : ℂ) * (c * f.val x) = c * ((Real.sqrt (n x) : ℂ) * f.val x)
    ring

def operator (hn : Continuous n) (hpos : ∀ x, 0 < n x) : Sample →ₗ[ℂ] Space := by
  refine lift (opField n) (op_mem hn hpos) ?_ ?_
  · intro f g
    funext x
    simp only [opField, lap_add, Pi.add_apply, mul_add]
  · intro c f
    funext x
    simp only [opField, lap_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem value_ae (hn : Continuous n) (f : Sample) :
    (fun x => value hn f x) =ᵐ[volume] valField n f :=
  (val_mem hn f).coeFn_toLp

theorem op_ae (hn : Continuous n) (hpos : ∀ x, 0 < n x) (f : Sample) :
    (fun x => operator hn hpos f x) =ᵐ[volume] opField n f :=
  (op_mem hn hpos f).coeFn_toLp

theorem value_norm (hn : Continuous n) (hpos : ∀ x, 0 < n x) (f : Sample) :
    ‖value hn f‖ ^ 2 = ∫ x, n x * ‖f.val x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [value_ae hn f] with x hx
  rw [real_inner_self_eq_norm_sq, hx, valField, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hpos x).le]

/-- C. The two square-root factors cancel before integration. -/
theorem green (hn : Continuous n) (hpos : ∀ x, 0 < n x) (f g : Sample) :
    inner ℂ (operator hn hpos f) (value hn g) = inner ℂ (gradient f) (gradient g) := by
  calc
    _ = ∫ x, conj (negLap f.val x) * g.val x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [op_ae hn hpos f, value_ae hn g] with x hx hy
      simp only [RCLike.inner_apply', hx, hy, valField, opField, map_mul, map_inv₀, Complex.conj_ofReal]
      have hs := sqrt_ne (hpos x)
      field_simp <;> ring
    _ = _ := by
      rw [green_plane f.property g.property, PiLp.inner_apply, Fin.sum_univ_two]
      change _ = inner ℂ (component 0 f) (component 0 g) +
        inner ℂ (component 1 f) (component 1 g)
      rw [comp_pair, comp_pair]
      <;> rfl

def spatialLength (B : ℝ) := 14 * Real.sqrt B

theorem length_nonneg (B : ℝ) : 0 ≤ spatialLength B := by unfold spatialLength; positivity

/-- C. The same length works before the medium and test are chosen. -/
theorem poincare {B : ℝ} (hn : Continuous n)
    (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B) (f : Sample) :
    ‖value hn f‖ ≤ spatialLength B * ‖gradient f‖ := by
  have hB := (hpos 0).le.trans (hb 0)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (length_nonneg _) (norm_nonneg _))).mp
  rw [value_norm hn hpos, mul_pow, spatialLength, mul_pow, Real.sq_sqrt hB]
  have h := weighted_square hn (fun x => ⟨(hpos x).le, hb x⟩) f.property
  change _ ≤ B * 14^2 * (∫ x, ‖compField 0 f x‖^2) at h
  rw [← comp_norm] at h
  rw [grad_norm]
  nlinarith only [h, mul_nonneg hB (sq_nonneg ‖component 1 f‖)]

/-- This source is measured in ordinary, not weighted, plane L². -/
def source (n : Point → ℝ) (k : ℝ) (f : Sample) (x : Point) :=
  negLap f.val x - (k : ℂ)^2 * (n x : ℂ) * f.val x

theorem source_mem (hn : Continuous n) (k : ℝ) (f : Sample) :
    MemLp (source n k f) 2 volume := by
  have hc : Continuous (source n k f) := (lap_cont f).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp hn)).mul
      (regular_axis f 0).1.continuous)
  refine disk_mem hc ?_
  intro x hx
  simp [source, lap_zero f.property hx, (regular_axis f 0).2.2.2 x hx.le]

theorem value_square_upper {B : ℝ} (hn : Continuous n)
    (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B) (f : Sample) :
    ‖value hn f‖^2 ≤ B * ∫ x, ‖f.val x‖^2 := by
  have hf := regular_axis f 0
  have hi : Integrable (fun x => ‖f.val x‖^2) :=
    (disk_mem hf.1.continuous (fun _ h => hf.2.2.2 _ h.le)).norm.integrable_sq
  rw [value_norm hn hpos, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (hpos x).le (sq_nonneg _)) (hi.const_mul B) ?_
  exact Filter.Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)

theorem space_mass (u : Space) : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) u u

/-- C. Pointwise unweighting of the *same* scalar source. -/
theorem source_formula (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (k : ℝ) (f : Sample) :
    ∀ᵐ x : Point, source n k f x =
      (Real.sqrt (n x) : ℂ) * ((operator hn hpos f - (k : ℂ)^2 • value hn f) x) := by
  filter_upwards [Lp.coeFn_sub (operator hn hpos f) ((k : ℂ)^2 • value hn f),
    Lp.coeFn_smul ((k : ℂ)^2) (value hn f), op_ae hn hpos f, value_ae hn f]
    with x hx hs ho hv
  have hsq : (Real.sqrt (n x) : ℂ)^2 = (n x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hpos x).le]
  have hs₀ := sqrt_ne (hpos x)
  rw [hx, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, ho, hv, opField, valField,
    mul_sub, ← mul_assoc, mul_inv_cancel₀ hs₀, one_mul]
  unfold source
  linear_combination ((k : ℂ)^2 * f.val x) * hsq

theorem source_square_upper {B : ℝ} (hn : Continuous n) (hpos : ∀ x, 0 < n x)
    (hb : ∀ x, n x ≤ B) (k : ℝ) (f : Sample) :
    (∫ x, ‖source n k f x‖^2) ≤ B * ‖operator hn hpos f - (k : ℂ)^2 • value hn f‖^2 := by
  let y := operator hn hpos f - (k : ℂ)^2 • value hn f
  have hi : Integrable (fun x => ‖y x‖^2) := (Lp.memLp y).norm.integrable_sq
  rw [space_mass y, ← integral_const_mul]
  refine integral_mono_ae (source_mem hn k f).norm.integrable_sq (hi.const_mul B) ?_
  filter_upwards [source_formula hn hpos k f] with x hx
  rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hpos x).le]
  exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)

/-- C. Reduction to the positive-band unweighted resolvent estimate.
The input is a scalar spatial inequality on B₇ test functions only. -/
theorem high_weighted {B R : ℝ} (hR : 0 ≤ R)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (k : ℝ) (hk : SpatialGraph.cutoff (spatialLength B) ≤ k) (f : Sample) :
    k * ‖value hn f‖ ≤ B*R * ‖operator hn hpos f - (k : ℂ)^2 • value hn f‖ := by
  have hk' := (SpatialGraph.cutoff_pos (length_nonneg B)).le.trans hk
  have hB := (hpos 0).le.trans (hb 0)
  apply (sq_le_sq₀ (mul_nonneg hk' (norm_nonneg _)) (by positivity)).mp
  calc
    _ ≤ B * (k^2 * (∫ x, ‖f.val x‖^2)) := by
      rw [mul_pow, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (value_square_upper hn hpos hb f) (sq_nonneg k)
    _ ≤ B * (R^2 * ∫ x, ‖source n k f x‖^2) :=
      mul_le_mul_of_nonneg_left (res k hk f) hB
    _ ≤ B * (R^2 * (B * ‖operator hn hpos f - (k : ℂ)^2 • value hn f‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (source_square_upper hn hpos hb k f) (sq_nonneg _)) hB
    _ = _ := by ring

def observationTime (B R : ℝ) :=
  duration (spatialLength B) (SpatialGraph.graphCost (spatialLength B) (B*R))

/-- C. A single scalar L² input on positive frequencies yields the
estimate on both graph components for all real frequencies. -/
theorem all_frequencies {B R : ℝ} (hR : 0 ≤ R)
    (hn : Continuous n) (hpos : ∀ x, 0 < n x) (hb : ∀ x, n x ≤ B)
    (res : ∀ k : ℝ, SpatialGraph.cutoff (spatialLength B) ≤ k → ∀ f : Sample,
      k^2 * (∫ x, ‖f.val x‖^2) ≤ R^2 * ∫ x, ‖source n k f x‖^2)
    (k : ℝ) (x y : Space) (d : Gradient)
    (hop : SpatialGraph.Matches (value hn) (operator hn hpos) x y)
    (hg : SpatialGraph.Matches (value hn) gradient x d) :
    ‖(Complex.I * (k : ℂ)) • x‖^2 + ‖d‖^2 ≤
      SpatialGraph.graphCost (spatialLength B) (B*R) * ‖y - (k : ℂ)^2 • x‖^2 :=
  SpatialGraph.spatial (length_nonneg B) (mul_nonneg ((hpos 0).le.trans (hb 0)) hR)
    (poincare hn hpos hb) (green hn hpos) (high_weighted hR hn hpos hb res) k x y d hop hg

#print axioms dir_add
#print axioms dir_smul
#print axioms regular_zero
#print axioms regular_add
#print axioms regular_smul
#print axioms regular_axis
#print axioms lap_cont
#print axioms lap_add
#print axioms lap_smul
#print axioms disk_mem
#print axioms comp_mem
#print axioms component_ae
#print axioms comp_pair
#print axioms comp_norm
#print axioms grad_norm
#print axioms val_mem
#print axioms sqrt_ne
#print axioms op_mem
#print axioms value_ae
#print axioms op_ae
#print axioms value_norm
#print axioms green
#print axioms length_nonneg
#print axioms poincare
#print axioms source_mem
#print axioms value_square_upper
#print axioms space_mass
#print axioms source_formula
#print axioms source_square_upper
#print axioms high_weighted
#print axioms all_frequencies

end Helmholtz.WaveWindow.FirstWave.PlanarTests
end

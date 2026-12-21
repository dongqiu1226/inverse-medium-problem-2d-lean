import Helmholtz.ScaleIteration

/-!
Section 4, the L² measurement error step for Lemmas 4.5–4.7.
Class C auxiliary estimates. The same row contraction occurs in the
high-frequency comparison at manuscript lines 1342–1347. No PDE bound
for a particular medium is postulated as a general library theorem.
-/
noncomputable section
namespace Helmholtz.Nontrapping.AngularRows

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A coordinate family with the full Parseval identity. An orthonormal
basis is one instance. The proof only uses this identity on single
angular vectors, never on the two-variable kernel being estimated. -/
def Parseval (e : ℕ → E) : Prop :=
  ∀ v : E, HasSum (fun i => ‖inner ℂ (e i) v‖^2) (‖v‖^2)

/-- Finite partial sums of the Hilbert–Schmidt norm, with a bound on
the operator H only. A second bound on its adjoint will be proved. -/
def HSBound (e : ℕ → E) (H : E →L[ℂ] E) (K : ℝ) : Prop :=
  ∀ s : Finset ℕ, ∑ i ∈ s, ‖H (e i)‖^2 ≤ K^2

/-- A column bound for the angular synthesis operator with row d(x).
The right side involves the input angular norm. -/
def ColumnBound (d : Plane → E) (ε : ℝ) : Prop :=
  ∀ v : E, Integrable (fun x => ‖inner ℂ v (d x)‖^2) ∧
    (∫ x, ‖inner ℂ v (d x)‖^2) ≤ ε^2 * ‖v‖^2

theorem partial_bound {e : ℕ → E} (hp : Parseval e) (v : E) (s : Finset ℕ) :
    ∑ i ∈ s, ‖inner ℂ (e i) v‖^2 ≤ ‖v‖^2 := by
  have hs := hp v
  exact (hs.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq

theorem partial_adjoint_limit {e : ℕ → E} (hp : Parseval e)
    (H : E →L[ℂ] E) (s : Finset ℕ) :
    Tendsto (fun n : ℕ => ∑ i ∈ s, ∑ j ∈ Finset.range n,
      ‖inner ℂ (e i) (H (e j))‖^2) atTop
      (𝓝 (∑ i ∈ s, ‖ContinuousLinearMap.adjoint H (e i)‖^2)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        ‖inner ℂ (e i) (H (e j))‖^2) atTop
        (𝓝 (‖ContinuousLinearMap.adjoint H (e i)‖^2)) := by
      have heq (j : ℕ) :
          ‖inner ℂ (e j) (ContinuousLinearMap.adjoint H (e i))‖ =
          ‖inner ℂ (e i) (H (e j))‖ := by
        rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      simpa only [heq] using (hp (ContinuousLinearMap.adjoint H (e i))).tendsto_sum_nat
    exact h.add ih

theorem adjoint_hs {e : ℕ → E} (hp : Parseval e)
    {H : E →L[ℂ] E} {K : ℝ} (hs : HSBound e H K) :
    HSBound e (ContinuousLinearMap.adjoint H) K := by
  intro s
  apply le_of_tendsto (partial_adjoint_limit hp H s)
  filter_upwards with n
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j _ => partial_bound hp (H (e j)) s)).trans
    (hs (Finset.range n))

theorem finite_columns {d : Plane → E} {ε : ℝ} (hc : ColumnBound d ε)
    (e : ℕ → E) (H : E →L[ℂ] E) (s : Finset ℕ) :
    Integrable (fun x => ∑ i ∈ s, ‖inner ℂ (e i) (H (d x))‖^2) ∧
    (∫ x, ∑ i ∈ s, ‖inner ℂ (e i) (H (d x))‖^2) ≤
      ε^2 * ∑ i ∈ s, ‖ContinuousLinearMap.adjoint H (e i)‖^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have he (x : Plane) : inner ℂ (e i) (H (d x)) =
        inner ℂ (ContinuousLinearMap.adjoint H (e i)) (d x) :=
      (ContinuousLinearMap.adjoint_inner_left H (d x) (e i)).symm
    have hb := hc (ContinuousLinearMap.adjoint H (e i))
    simp_rw [he]
    refine ⟨hb.1.add ih.1, ?_⟩
    rw [integral_add hb.1 ih.1, mul_add]
    exact add_le_add hb.2 ih.2

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- An operator norm bound in the angular input gives an integrated
square bound after contraction by any Hilbert–Schmidt test. -/
theorem hs_contraction {e : ℕ → E} (hp : Parseval e)
    {H : E →L[ℂ] E} {K ε : ℝ} (hs : HSBound e H K)
    {d : Plane → E} (hd : Measurable d)
    (hi : Integrable (fun x => ‖d x‖^2)) (hc : ColumnBound d ε) :
    Integrable (fun x => ‖H (d x)‖^2) ∧
      (∫ x, ‖H (d x)‖^2) ≤ ε^2 * K^2 := by
  have hH : Integrable (fun x => ‖H (d x)‖^2) := by
    refine (hi.const_mul (‖H‖^2)).mono_nonneg
      (((H.continuous.measurable.comp hd).norm.pow_const 2).aestronglyMeasurable) ?_ ?_
    · filter_upwards with x
      exact sq_nonneg _
    · filter_upwards with x
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm (d x)) 2
  refine ⟨hH, ?_⟩
  let W := fun (n : ℕ) (x : Plane) =>
    ∑ i ∈ Finset.range n, ‖inner ℂ (e i) (H (d x))‖^2
  have hlim : Tendsto (fun n : ℕ => ∫ x, W n x) atTop
      (𝓝 (∫ x, ‖H (d x)‖^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖H (d x)‖^2) ?_ ?_ hH ?_
    · filter_upwards with n
      exact (finite_columns hc e H (Finset.range n)).1.aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with x
      have hn : 0 ≤ W n x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hn]
      exact partial_bound hp (H (d x)) _
    · filter_upwards with x
      exact (hp (H (d x))).tendsto_sum_nat
  apply le_of_tendsto hlim
  filter_upwards with n
  exact (finite_columns hc e H (Finset.range n)).2.trans
    (mul_le_mul_of_nonneg_left (adjoint_hs hp hs _) (sq_nonneg _))


/-- The first row is the conjugated physical row when the scattering
pairing is bilinear. The order of the two angular slots is fixed. -/
def errorRow (H : E →L[ℂ] E) (X X' Y Y' : Plane → E) (x : Plane) : ℂ :=
  inner ℂ (Y x) (H (X x)) - inner ℂ (Y' x) (H (X' x))

def obsCost (C K a b : ℝ) := 2*C^2 * (a^2*K^2 + b^2*K^2)

theorem row_split (H : E →L[ℂ] E) (X X' Y Y' : Plane → E) (x : Plane) :
    errorRow H X X' Y Y' x =
      inner ℂ (Y x) (H ((X-X') x)) +
      inner ℂ (ContinuousLinearMap.adjoint H ((Y-Y') x)) (X' x) := by
  rw [errorRow, Pi.sub_apply, Pi.sub_apply, map_sub,
    ContinuousLinearMap.adjoint_inner_left, inner_sub_right, inner_sub_left]
  abel

theorem row_pointwise (H : E →L[ℂ] E) (X X' Y Y' : Plane → E)
    {C : ℝ} (x : Plane) (hX : ‖X' x‖ ≤ C) (hY : ‖Y x‖ ≤ C) :
    ‖errorRow H X X' Y Y' x‖^2 ≤ 2*C^2 *
      (‖H ((X-X') x)‖^2 + ‖ContinuousLinearMap.adjoint H ((Y-Y') x)‖^2) := by
  let s := ‖H ((X-X') x)‖
  let t := ‖ContinuousLinearMap.adjoint H ((Y-Y') x)‖
  have h₁ : ‖inner ℂ (Y x) (H ((X-X') x))‖ ≤ C*s :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have h₂ : ‖inner ℂ (ContinuousLinearMap.adjoint H ((Y-Y') x)) (X' x)‖ ≤ t*C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  rw [row_split]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) 2).trans ?_
  change (C*s + t*C)^2 ≤ 2*C^2*(s^2+t^2)
  nlinarith only [sq_nonneg (C*s-C*t)]

theorem row_square {e : ℕ → E} (hp : Parseval e)
    {H : E →L[ℂ] E} {C K a b : ℝ} (hs : HSBound e H K)
    {X X' Y Y' : Plane → E} (hX : Measurable X) (hX' : Measurable X')
    (hY : Measurable Y) (hY' : Measurable Y')
    (hx : ∀ᵐ x ∂(volume : Measure Plane), ‖X' x‖ ≤ C)
    (hy : ∀ᵐ x ∂(volume : Measure Plane), ‖Y x‖ ≤ C)
    (iX : Integrable (fun x => ‖(X-X') x‖^2)) (iY : Integrable (fun x => ‖(Y-Y') x‖^2))
    (cx : ColumnBound (X-X') a) (cy : ColumnBound (Y-Y') b) :
    Measurable (errorRow H X X' Y Y') ∧
    Integrable (fun x => ‖errorRow H X X' Y Y' x‖^2) ∧
    (∫ x, ‖errorRow H X X' Y Y' x‖^2) ≤ obsCost C K a b := by
  have hmer : Measurable (errorRow H X X' Y Y') := by
    have h₁ := H.continuous.measurable.comp hX
    have h₂ := H.continuous.measurable.comp hX'
    have hi : Continuous (fun p : E × E => inner ℂ p.1 p.2) :=
      continuous_fst.inner continuous_snd
    exact (hi.measurable.comp (hY.prodMk h₁)).sub (hi.measurable.comp (hY'.prodMk h₂))
  obtain ⟨hi₁,hb₁⟩ := hs_contraction hp hs (hX.sub hX') iX cx
  obtain ⟨hi₂,hb₂⟩ := hs_contraction hp (adjoint_hs hp hs) (hY.sub hY') iY cy
  let W := fun x => 2*C^2 *
    (‖H ((X-X') x)‖^2 + ‖ContinuousLinearMap.adjoint H ((Y-Y') x)‖^2)
  have hi : Integrable W := (hi₁.add hi₂).const_mul _
  have hm : ∀ᵐ x ∂(volume : Measure Plane), ‖errorRow H X X' Y Y' x‖^2 ≤ W x := by
    filter_upwards [hx,hy] with x hix hiy
    exact row_pointwise H X X' Y Y' x hix hiy
  have hr : Integrable (fun x => ‖errorRow H X X' Y Y' x‖^2) :=
    hi.mono_nonneg (hmer.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hm
  refine ⟨hmer, hr, (integral_mono_ae hr hi hm).trans ?_⟩
  unfold W obsCost
  rw [integral_const_mul, integral_add hi₁ hi₂]
  exact mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) (by positivity)

/-- A bilinear physical pairing with explicit conjugation of the test.
Integrability is part of the conclusion. -/
theorem physical_duality {w : Plane → ℂ} (hw : Measurable w)
    (hi : Integrable (fun x => ‖w x‖^2)) {Z : ℝ} (hz : 0 ≤ Z)
    (hb : (∫ x, ‖w x‖^2) ≤ Z^2) (f : Signal) :
    Integrable (fun x => w x * f x) ∧ ‖∫ x, w x * f x‖ ≤ Z*‖f‖ := by
  let v := fun x => conj (w x)
  have hv : Measurable v := Complex.continuous_conj.measurable.comp hw
  have hp : MemLp v 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable]
    simpa only [v, Complex.norm_conj] using hi
  let g : Signal := hp.toLp v
  have hg : (g : Plane → ℂ) =ᵐ[volume] v := hp.coeFn_toLp
  have hnorm : ‖g‖ ≤ Z := by
    apply (sq_le_sq₀ (norm_nonneg _) hz).mp
    rw [signal_energy]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
    filter_upwards [hg] with x hx
    rw [hx]
    simp [v]
  have heq : (fun x : Plane => inner ℂ (g x) (f x)) =ᵐ[volume] fun x => w x * f x := by
    filter_upwards [hg] with x hx
    change f x * conj (g x) = _
    rw [hx]
    simp [v,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) g f).congr heq, ?_⟩
  have he : (∫ x, w x*f x) = inner ℂ g f :=
    (integral_congr_ae heq.symm).trans (L2.inner_def (𝕜 := ℂ) g f).symm
  rw [he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))


/-- Physical angular synthesis. The row convention is linear in v. -/
def Represents (V : E →L[ℂ] Signal) (X : Plane → E) : Prop :=
  ∀ v : E, ∀ᵐ x ∂(volume : Measure Plane), V v x = inner ℂ (X x) v

theorem columns_of_difference {V V' : E →L[ℂ] Signal} {X X' : Plane → E}
    (hv : Represents V X) (hv' : Represents V' X') {a : ℝ} (ha : ‖V-V'‖ ≤ a) :
    ColumnBound (X-X') a := by
  intro v
  let f : Signal := (V-V') v
  have he : (fun x => ‖inner ℂ v ((X-X') x)‖^2) =ᵐ[volume] fun x => ‖f x‖^2 := by
    filter_upwards [hv v, hv' v, Lp.coeFn_sub (V v) (V' v)] with x h₁ h₂ h₃
    change ‖inner ℂ v (X x-X' x)‖^2 = ‖(V v - V' v) x‖^2
    rw [norm_inner_symm, inner_sub_left, h₃, Pi.sub_apply, h₁, h₂]
  refine ⟨(Lp.memLp f).norm.integrable_sq.congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← signal_energy]
  have h := ((V-V').le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  simpa only [f, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Lemmas 4.5–4.7, common-size two-field perturbation. The supplied
bounds are individual operator bounds. No tested product estimate is
assumed. The factor k^(3/2) is retained on the entire hk≤B interval.
This conclusion is against L² data, prior to fractional interpolation. -/
theorem angular_pair {e : ℕ → E} (hp : Parseval e)
    {H : E →L[ℂ] E} {C K A B h k μ : ℝ} (hs : HSBound e H K)
    (hc : 0 ≤ C) (hk₀ : 0 ≤ K) (ha : 0 ≤ A)
    (hh : 0 < h) (hk : 0 ≤ k) (hwin : h*k ≤ B)
    {V V' W W' : E →L[ℂ] Signal} {X X' Y Y' : Plane → E}
    (v : Represents V X) (v' : Represents V' X')
    (w : Represents W Y) (w' : Represents W' Y')
    (hX : Measurable X) (hX' : Measurable X')
    (hY : Measurable Y) (hY' : Measurable Y')
    (hx : ∀ᵐ x ∂(volume : Measure Plane), ‖X' x‖ ≤ C)
    (hy : ∀ᵐ x ∂(volume : Measure Plane), ‖Y x‖ ≤ C)
    (iX : Integrable (fun x => ‖(X-X') x‖^2)) (iY : Integrable (fun x => ‖(Y-Y') x‖^2))
    (dV : ‖V-V'‖ ≤ A*h^((3/2 : ℝ)+μ)) (dW : ‖W-W'‖ ≤ A*h^((3/2 : ℝ)+μ))
    (f : Signal) :
    Integrable (fun x => errorRow H X X' Y Y' x * f x) ∧
    k^(3/2 : ℝ) * ‖∫ x, errorRow H X X' Y Y' x * f x‖ ≤
      (2*C*K*A*B^(3/2 : ℝ))*h^μ*‖f‖ := by
  let δ := A*h^((3/2 : ℝ)+μ)
  have hd : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨hm, hi, hsq⟩ := row_square hp hs hX hX' hY hY' hx hy iX iY
    (columns_of_difference v v' dV) (columns_of_difference w w' dW)
  have hcost : obsCost C K δ δ = (2*C*K*δ)^2 := by unfold obsCost; ring
  obtain ⟨hint, hbound⟩ := physical_duality hm hi (by positivity : 0 ≤ 2*C*K*δ)
    (hsq.trans_eq hcost) f
  refine ⟨hint, (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ k^(3/2 : ℝ))).trans ?_⟩
  calc
    _ = (2*C*K*A*(h*k)^(3/2 : ℝ))*h^μ*‖f‖ := by
      unfold δ
      rw [Real.rpow_add hh, Real.mul_rpow hh.le hk]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hh.le hk) hwin
        (by norm_num : (0:ℝ) ≤ 3/2)) (by positivity)) (by positivity)) (norm_nonneg _)

#print axioms partial_bound
#print axioms partial_adjoint_limit
#print axioms adjoint_hs
#print axioms finite_columns
#print axioms hs_contraction
#print axioms row_split
#print axioms row_pointwise
#print axioms row_square
#print axioms physical_duality
#print axioms columns_of_difference
#print axioms angular_pair

end Helmholtz.Nontrapping.AngularRows
end

import AngularDerivative
import VerticalWeight

/- Appendix B.1. Differentiating with respect to a frequency direction
introduces the linear multiplier -i⟪z,v⟫. Each such operation consumes
one decay power. The spatial integration by parts still has D steps. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def genLinear (v : Plane) : Plane →L[ℝ] ℂ :=
  (-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ v))

theorem gen_eq (v : Plane) : gen v = genLinear v := by
  funext z
  change -Complex.I * (inner ℝ z v : ℂ) = -Complex.I * (inner ℝ v z : ℂ)
  rw [real_inner_comm]

theorem gen_bound (v z : Plane) : ‖gen v z‖ ≤ ‖v‖ * ‖z‖ := by
  unfold gen
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,mul_comm]
  exact norm_inner_le_norm (𝕜 := ℝ) z v

theorem smooth_gen (v : Plane) : ContDiff ℝ ∞ (gen v) := by
  rw [gen_eq]
  exact (genLinear v).contDiff

theorem gen_cap (v : Plane) (n : ℕ) :
    JetCap n (fun z => ‖v‖ * sizeAt z) (gen v) := by
  have hb (z : Plane) : ‖gen v z‖ ≤ ‖v‖ * sizeAt z :=
    (gen_bound v z).trans (mul_le_mul_of_nonneg_left
      (AngularDerivative.norm_le_sizeAt z) (norm_nonneg _))
  cases n with
  | zero => exact hb
  | succ n =>
    refine ⟨hb,?_⟩
    intro u
    have he : along (gen v) u = fun _ => gen v u := by
      rw [gen_eq]
      funext z
      exact DFunLike.congr_fun (genLinear v).hasFDerivAt.fderiv u
    rw [he]
    apply jet_const
    intro z
    unfold charge
    apply (gen_bound v u).trans
    have hz := size_ge z
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
    exact (le_mul_of_one_le_right (norm_nonneg _) hz).trans
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (size_pos z).le) (one_le_pow₀ hz))

theorem gen_tail {f : Plane → ℂ} {n p : ℕ} {B : ℝ} (hp : 1 ≤ p)
    (hf : ContDiff ℝ ∞ f) (hj : JetCap n (tailCap B p) f) (v : Plane) :
    JetCap n (tailCap (2^n * B * ‖v‖) (p-1)) (fun z => gen v z * f z) := by
  apply jet_mono (jet_mul (smooth_gen v) hf (gen_cap v n) hj)
  intro z
  unfold tailCap
  have hz := (size_pos z).ne'
  nth_rw 1 [show p = p-1+1 by omega]
  rw [pow_succ]
  exact le_of_eq (by field_simp)

/-- Form one column of a real Fréchet derivative on the plane. -/
def column (a : Plane →L[ℝ] ℝ) : ℂ →L[ℝ] (Plane →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun w => a.smulRight w
      map_add' := by
        intro w y
        ext z : 1
        simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.add_apply,smul_add]
      map_smul' := by
        intro r w
        ext z : 1
        simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
          RingHom.id_apply]
        exact smul_comm _ _ _ }
    ‖a‖ (by
      intro w
      change ‖a.smulRight w‖ ≤ ‖a‖ * ‖w‖
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro z
      rw [ContinuousLinearMap.smulRight_apply,norm_smul]
      exact (mul_le_mul_of_nonneg_right (a.le_opNorm z) (norm_nonneg _)).trans_eq
        (by ring))

theorem smooth_from_columns {f : Plane → ℂ} {r : ℕ}
    (hf : Differentiable ℝ f) (hd : ∀ v, ContDiff ℝ r (along f v)) :
    ContDiff ℝ (r+1 : ℕ) f := by
  let a := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let b := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let u : Plane := !₂[1,0]
  let v : Plane := !₂[0,1]
  have he : fderiv ℝ f = fun ξ => column a (along f u ξ) + column b (along f v ξ) := by
    funext ξ
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ f ξ z = z 0 • fderiv ℝ f ξ u + z 1 • fderiv ℝ f ξ v
    have h : z 0 • u + z 1 • v = z := by
      ext i
      fin_cases i <;> simp [u,v]
    simpa only [map_add,map_smul] using congrArg (fderiv ℝ f ξ) h.symm
  apply finite_succ.mpr
  refine ⟨hf,?_⟩
  rw [he]
  exact ((column a).contDiff.comp (hd u)).add ((column b).contDiff.comp (hd v))

theorem hat_regular {f : Plane → ℂ} {p n r : ℕ} {B : ℝ} (hp : r+4 ≤ p)
    (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f) (hj : JetCap n (tailCap B p) f) :
    ContDiff ℝ r (hat f) := by
  induction r generalizing p f B with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    apply hat_continuous
    exact integrable_of_decay (D := p) (by omega) hf.continuous hB (jet_value hj)
  | succ r ih =>
    obtain ⟨hd,he⟩ := hat_derivative hf.continuous hB
      (fun z => (jet_value hj z).trans (lower_power hB (by omega : 5 ≤ p) z))
    apply smooth_from_columns hd
    intro v
    rw [he v]
    exact ih (p := p-1) (B := 2^n * B * ‖v‖) (by omega) (by positivity)
      ((smooth_gen v).mul hf) (gen_tail (by omega) hf hj v)

/-- All frequency directions, including zero directions, are admitted.
The budget r+2n+4 reserves r moments and n integrations by parts. -/
theorem hat_iterated_bound {f : Plane → ℂ} {i p n : ℕ} {B : ℝ}
    (hp : i+2*n+4 ≤ p) (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f)
    (hj : JetCap n (tailCap B p) f) (ξ : Plane) :
    ‖iteratedFDeriv ℝ i (hat f) ξ‖ * (1+|ξ 1|)^n ≤
      (2^n)^i * (2^n * angularMass) * B := by
  induction i generalizing f B p with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact hat_vertical_weight (by omega) hB hf hj ξ
  | succ i ih =>
    have hpos : 0 < (1+|ξ 1|)^n := by positivity
    have hmass := angularMass_pos
    have hs : ContDiff ℝ (i+1 : ℕ) (hat f) := hat_regular (by omega) hB hf hj
    obtain ⟨_,hd⟩ := hat_derivative hf.continuous hB
      (fun z => (jet_value hj z).trans (lower_power hB (by omega : 5 ≤ p) z))
    rw [← le_div_iff₀ hpos]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    let v := m (Fin.last i)
    let u : Fin i → Plane := fun j => m j.castSucc
    have hm : (Fin.snoc u v : Fin (i+1) → Plane) = m := by
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
    have hk := ih (p := p-1) (B := 2^n * B * ‖v‖) (f := fun z => gen v z * f z)
      (by omega) (by positivity) ((smooth_gen v).mul hf) (gen_tail (by omega) hf hj v)
    rw [← hd v,← le_div_iff₀ hpos] at hk
    have ha := (iteratedFDeriv ℝ i (along (hat f) v) ξ).le_opNorm u
    rw [along_iterated hs v ξ u,hm] at ha
    apply ha.trans
    apply (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ∏ j, ‖u j‖)).trans
    rw [Fin.prod_univ_castSucc (fun j => ‖m j‖)]
    change (2^n)^i * (2^n * angularMass) * (2^n * B * ‖v‖) /
        (1+|ξ 1|)^n * (∏ j, ‖u j‖) ≤
      (2^n)^(i+1) * (2^n * angularMass) * B / (1+|ξ 1|)^n *
        ((∏ j, ‖u j‖) * ‖v‖)
    rw [pow_succ (2^n:ℝ) i]
    exact le_of_eq (by ring)

/-- The same constant works for every order up to r and every frequency. -/
theorem candidate_hat_bounds {c : ℝ} (hc : 0 < c) {r D : ℕ} (hD : r+8 ≤ D) :
    let F := imagPart (Poles.candidate c (2*D))
    ContDiff ℝ r (hat F) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i ≤ r, ∀ ξ : Plane,
        ‖iteratedFDeriv ℝ i (hat F) ξ‖ * (1+|ξ 1|)^D ≤ C := by
  let F := imagPart (Poles.candidate c (2*D))
  obtain ⟨B,hB,hb⟩ := candidate_cap hc D
  have hf : ContDiff ℝ ∞ F := smooth_imag (candidate_smooth c (2*D))
  have hj := jet_imag (candidate_smooth c (2*D)) hb
  have hm := angularMass_pos
  refine ⟨hat_regular (by omega : r+4 ≤ 3*(2*D+1)) hB.le hf hj,
    (2^D)^r * (2^D * angularMass) * B,by positivity,?_⟩
  intro i hi ξ
  have hk := hat_iterated_bound (by omega : i+2*D+4 ≤ 3*(2*D+1)) hB.le hf hj ξ
  exact hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hi)
    (by positivity)) hB.le)

#print axioms gen_eq
#print axioms gen_bound
#print axioms smooth_gen
#print axioms gen_cap
#print axioms gen_tail
#print axioms smooth_from_columns
#print axioms hat_regular
#print axioms hat_iterated_bound
#print axioms candidate_hat_bounds
end Helmholtz.Concentration.Lines
end

import NextB1Inverse
import GeWKBOrthogonal

/-! First variation by differentiating a conserved energy. For a
variation X(s,t), differentiate in s at fixed t. The derivative is
the t-derivative of twice the metric pairing of X_t with X_s. This
gives the endpoint formula without differentiating any infimum. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Variation
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components metric_speed accelerationTerm)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2500000

abbrev Sheet := (ℝ × ℝ) → Plane

def field (X : Sheet) (t : ℝ) := fderiv ℝ X (0,t) (1,0)
def pair (n : Medium) (X V : Sheet) (t : ℝ) :=
  2*n.n (X (0,t))*inner ℝ (V (0,t)) (field X t)

variable {X V : Sheet} {t d : ℝ} {n : Medium} {E : ℝ → ℝ}

theorem lateral (h : ContDiffAt ℝ 2 X (0,t)) :
    HasDerivAt (fun s => X (s,t)) (field X t) 0 :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 t))

theorem mixed (h : ContDiffAt ℝ 2 X (0,t))
    (hv : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun u => X (s,u)) (V (s,t)) t) :
    ∃ w : Plane, HasDerivAt (field X) w t ∧ HasDerivAt (fun s => V (s,t)) w 0 := by
  let F := fderiv ℝ X
  have hg : DifferentiableAt ℝ F (0,t) :=
    (h.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
  have he := h.isSymmSndFDerivAt (by simp) (0,1) (1,0)
  refine ⟨fderiv ℝ F (0,t) (0,1) (1,0),?_,?_⟩
  · have hd := (hg.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t))).clm_apply
        (hasDerivAt_const t ((1,0):ℝ × ℝ))
    rw [map_zero,add_zero] at hd
    exact hd
  · change HasDerivAt _ (fderiv ℝ (fderiv ℝ X) (0,t) (0,1) (1,0)) _
    rw [he]
    have hd := (hg.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 t))).clm_apply
        (hasDerivAt_const (0:ℝ) ((0,1):ℝ × ℝ))
    rw [map_zero,add_zero] at hd
    apply hd.congr_of_eventuallyEq
    have ht : Tendsto (fun s : ℝ => (s,t)) (𝓝 0) (𝓝 (0,t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hv,ht.eventually (h.eventually (by norm_num))] with s hs hs'
    exact hs.unique ((hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)))

theorem pairing_algebra (n : Medium) (x v j w : Plane) :
    2*fderiv ℝ n.n x v * inner ℝ v j +
        2*n.n x * (inner ℝ (-accelerationTerm n x v) j + inner ℝ v w) =
      fderiv ℝ n.n x j * ‖v‖^2 + n.n x * (2*inner ℝ v w) := by
  rw [inner_neg_left,accelerationTerm,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,inner_gradient_left]
  field_simp [(n.pos x).ne']
  <;> ring

theorem pair_derivative (hn : Differentiable ℝ n.n) (h : ContDiffAt ℝ 2 X (0,t))
    (hv : ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun u => X (s,u)) (V (s,t)) t)
    (ha : HasDerivAt (fun u => V (0,u)) (-accelerationTerm n (X (0,t)) (V (0,t))) t)
    (he : ∀ᶠ s : ℝ in 𝓝 0, n.n (X (s,t)) * ‖V (s,t)‖^2 = E s)
    (hd : HasDerivAt E d 0) : HasDerivAt (pair n X V) d t := by
  obtain ⟨w,hw,hv'⟩ := mixed h hv
  have hs := (hn _).hasFDerivAt.comp_hasDerivAt 0 (lateral h)
  have hu := (hn _).hasFDerivAt.comp_hasDerivAt t hv.self_of_nhds
  have h₁ := (hs.mul hv'.norm_sq).congr_of_eventuallyEq (f₁ := E) (he.mono fun _ h => h.symm)
  have h₂ := (hu.const_mul 2).mul (Helmholtz.Paper.WKB.pair_derivative ha hw)
  change HasDerivAt (pair n X V)
    (2*fderiv ℝ n.n (X (0,t)) (V (0,t)) * inner ℝ (V (0,t)) (field X t) +
      2*n.n (X (0,t)) * (inner ℝ (-accelerationTerm n (X (0,t)) (V (0,t))) (field X t) +
        inner ℝ (V (0,t)) w)) t at h₂
  rw [pairing_algebra] at h₂
  rw [hd.unique h₁]
  exact h₂

theorem endpoint_formula (hn : Differentiable ℝ n.n)
    (h : ∀ t : ℝ, ContDiffAt ℝ 2 X (0,t))
    (hv : ∀ t, ∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun u => X (s,u)) (V (s,t)) t)
    (ha : ∀ t, HasDerivAt (fun u => V (0,u)) (-accelerationTerm n (X (0,t)) (V (0,t))) t)
    (he : ∀ t, ∀ᶠ s : ℝ in 𝓝 0, n.n (X (s,t)) * ‖V (s,t)‖^2 = E s)
    (hd : HasDerivAt E d 0) : d = pair n X V 1 - pair n X V 0 := by
  have hf (t : ℝ) : HasDerivAt (fun u => pair n X V u - u*d) 0 t := by
    simpa [Pi.sub_def] using (pair_derivative hn (h t) (hv t) (ha t) (he t) hd).sub
      ((hasDerivAt_id' t).mul_const d)
  have heq := is_const_of_deriv_eq_zero
    (f:=fun u => pair n X V u - u*d) (fun t => (hf t).differentiableAt)
      (fun t => (hf t).deriv) 1 0
  simp only [one_mul,zero_mul,sub_zero] at heq
  linarith

#print axioms mixed
#print axioms endpoint_formula
end Helmholtz.Simple.Upper.Incoming.Boundary.Variation
end

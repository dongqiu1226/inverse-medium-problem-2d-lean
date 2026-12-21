import HourBLocal

/-! Away from the pole, the outgoing Hankel field satisfies the
homogeneous Helmholtz equation. The identities H₀' = −H₁ and
H₁' = H₀ − H₁/t suffice. The Laplacian is Cartesian. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Plane)
open Helmholtz.Radial (Profile Relations nextD)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 2000000

variable {H : Profile} {k : ℝ} {x y : Plane}

theorem hankel_smooth (h : Relations H) : ContDiffOn ℝ 2 (H 0) (Ioi 0) := by
  have hd : DifferentiableOn ℝ (H 0) (Ioi 0) :=
    fun t ht ↦ (h.1 t ht).differentiableAt.differentiableWithinAt
  have he : DifferentiableOn ℝ (H 1) (Ioi 0) :=
    fun t ht ↦ (h.2 0 t ht).differentiableAt.differentiableWithinAt
  have hf : ContinuousOn (deriv (H 1)) (Ioi 0) := by
    have hg : ContinuousOn (nextD H 0) (Ioi 0) :=
      hd.continuousOn.sub (((continuousOn_const (c := (((0:ℕ)+1 : ℕ):ℝ))).div continuousOn_id
        (fun t ht ↦ (show 0 < t from ht).ne')).smul he.continuousOn)
    exact hg.congr fun t ht ↦ (h.2 0 t ht).deriv
  have he' : ContDiffOn ℝ 1 (H 1) (Ioi 0) := by
    rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    simpa [contDiffOn_zero] using And.intro he hf
  have he'' : ContDiffOn ℝ 1 (deriv (H 0)) (Ioi 0) :=
    he'.neg.congr fun t ht ↦ (h.1 t ht).deriv
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hd,by simp,he''⟩

theorem radius_smooth (hx : x ≠ y) : LocalC (radialDist y) x := by
  have h : ∀ᶠ z in 𝓝 x, z ≠ y :=
    isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y} : Set Plane)ᶜ from hx)
  filter_upwards [h] with z hz
  exact (contDiffAt_norm ℝ (sub_ne_zero.mpr hz)).comp z (contDiffAt_id.sub contDiffAt_const)

theorem free_smooth (h : Relations H) (hk : 0 < k) (hx : x ≠ y) :
    LocalC (freesource H y k) x := by
  have h₁ : ∀ᶠ z in 𝓝 x, z ≠ y :=
    isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y} : Set Plane)ᶜ from hx)
  filter_upwards [h₁,radius_smooth hx] with z hz hr
  have ht : k*radialDist y z ∈ Ioi 0 := mul_pos hk (norm_sub_pos_iff.mpr hz)
  exact contDiffAt_const.mul (((hankel_smooth h).contDiffAt
    (isOpen_Ioi.mem_nhds ht)).comp z (contDiffAt_const.mul hr))

theorem radius_square (x y : Plane) (i : Fin 2) (t : ℝ) :
    (radialDist y (lineAxis x i t))^2 = ‖x-y‖^2 + 2*(x-y) i*t + t^2 := by
  rw [radialDist,coord_norm,coord_norm]
  fin_cases i <;> simp [lineAxis,basisVec] <;> ring

theorem radius_jet (hx : x ≠ y) (i : Fin 2) :
    dirOne (radialDist y) x i*‖x-y‖ = (x-y) i ∧
    dirTwo (radialDist y) x i*‖x-y‖ + dirOne (radialDist y) x i^2 = 1 := by
  let r := radialDist y ∘ lineAxis x i
  have hr : r 0 = ‖x-y‖ := by simp [r,radialDist,lineAxis_zero]
  obtain ⟨hd,h₁,h₂⟩ := (radius_smooth hx).axis_jet i
  have he : (fun t ↦ deriv r t*r t) =ᶠ[𝓝 (0:ℝ)] fun t ↦ (x-y) i+t := by
    filter_upwards [hd] with t ht
    have hL : HasDerivAt (fun u ↦ r u*r u) (deriv r t*r t+r t*deriv r t) t :=
      ht.hasDerivAt.mul ht.hasDerivAt
    have hR := ((hasDerivAt_const t (‖x-y‖^2)).add
      ((hasDerivAt_id' t).const_mul (2*(x-y) i))).add
      ((hasDerivAt_id' t).pow 2)
    have he' : (fun u ↦ r u*r u) = fun u ↦ ‖x-y‖^2 + 2*(x-y) i*u + u^2 :=
      funext fun u ↦ (sq _).symm.trans (radius_square x y i u)
    rw [he'] at hL
    have hu := hL.unique hR
    norm_num at hu
    change deriv r t*r t = x i - y i + t
    linarith
  have he' := he.eq_of_nhds
  rw [hr,show deriv r 0 = _ from h₁.deriv,add_zero] at he'
  have h₃ : HasDerivAt (fun t ↦ deriv r t*r t)
      (dirTwo (radialDist y) x i*r 0+deriv r 0*dirOne (radialDist y) x i) 0 := h₂.mul h₁
  have h₄ : HasDerivAt (fun t ↦ deriv r t*r t) 1 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add ((x-y) i)).congr_of_eventuallyEq he
  have h₅ := h₃.unique h₄
  rw [hr,show deriv r 0 = _ from h₁.deriv,← sq] at h₅
  exact ⟨he',h₅⟩

theorem radius_trace (hx : x ≠ y) :
    dirOne (radialDist y) x 0^2 + dirOne (radialDist y) x 1^2 = 1 ∧
    dirTwo (radialDist y) x 0 + dirTwo (radialDist y) x 1 = ‖x-y‖⁻¹ := by
  have hn := norm_sub_pos_iff.mpr hx
  obtain ⟨h₁,h₂⟩ := radius_jet hx 0
  obtain ⟨h₃,h₄⟩ := radius_jet hx 1
  have hg : dirOne (radialDist y) x 0^2 + dirOne (radialDist y) x 1^2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn.ne')
    rw [add_mul,← mul_pow,← mul_pow,h₁,h₃,one_mul,coord_norm]
  refine ⟨hg,?_⟩
  apply mul_right_cancel₀ hn.ne'
  rw [inv_mul_cancel₀ hn.ne',add_mul]
  linarith

theorem ray_second (h : Relations H) (ht : TwoOrders H) (hk : 0 < k) (hx : x ≠ y)
    (i : Fin 2) :
    dirTwo (freesource H y k) x i = -(k:ℂ)*hankelScale k*
      (((dirTwo (radialDist y) x i:ℝ):ℂ)*H 1 (k*‖x-y‖) +
        (k:ℂ)*((dirOne (radialDist y) x i:ℝ):ℂ)^2*nextD H 0 (k*‖x-y‖)) := by
  let r := radialDist y ∘ lineAxis x i
  let z := freesource H y k ∘ lineAxis x i
  let a := dirOne (radialDist y) x i
  let b := dirTwo (radialDist y) x i
  let P := -(k:ℂ)*hankelScale k
  have hr : r 0 = ‖x-y‖ := by simp [r,radialDist,lineAxis_zero]
  have hg : JetAtZero r a b := (radius_smooth hx).axis_jet i
  have hp : 0 < r 0 := by rw [hr]; exact norm_sub_pos_iff.mpr hx
  have he : deriv z =ᶠ[𝓝 (0:ℝ)] fun t ↦ P*(((deriv r t:ℝ):ℂ)*H 1 (k*r t)) := by
    filter_upwards [hg.1,hg.2.1.continuousAt.eventually (lt_mem_nhds hp)] with t hd hu
    change deriv (freeRay H k ∘ r) t = _
    have hu' : 0 < r t := hu
    have hh := ((freeRay_deriv ht hk hu').hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    rw [hh]
    simp only [ContinuousLinearMap.toSpanSingleton_apply,
      Complex.real_smul,mul_one,P]
    ring
  have h₁ : HasDerivAt (fun t ↦ ((deriv r t:ℝ):ℂ)) (b:ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hg.2.2
  have h₂ : HasDerivAt (fun t ↦ H 1 (k*r t))
      (((k*a:ℝ):ℂ)*nextD H 0 (k*r 0)) 0 := by
    have hh := (h.2 0 _ (mul_pos hk hp)).hasFDerivAt.comp_hasDerivAt 0 (hg.2.1.const_mul k)
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,
      Complex.real_smul,mul_one,Function.comp_def,Nat.zero_add] using! hh
  have hh := (((h₁.mul h₂).const_mul P).congr_of_eventuallyEq he)
  have hh' := (((free_smooth h hk hx).axis_jet i).2.2).unique hh
  rw [hh',hg.2.1.deriv,hr]
  unfold P a b
  push_cast
  ring

theorem hankel_away (h : Relations H) (ht : TwoOrders H) : HankelAway H := by
  intro k hk x y hx
  refine ⟨free_smooth h hk hx,?_⟩
  have hr := norm_sub_pos_iff.mpr hx
  obtain ⟨ha,hb⟩ := radius_trace hx
  have h₁ : ((dirOne (radialDist y) x 0:ℝ):ℂ)^2 + ((dirOne (radialDist y) x 1:ℝ):ℂ)^2 = 1 := by
    exact_mod_cast ha
  have h₂ : ((dirTwo (radialDist y) x 0:ℝ):ℂ)+((dirTwo (radialDist y) x 1:ℝ):ℂ) =
      (‖x-y‖:ℂ)⁻¹ := by exact_mod_cast hb
  have hl : complexLaplace (freesource H y k) x =
      -(k:ℂ)*hankelScale k*((‖x-y‖:ℂ)⁻¹*H 1 (k*‖x-y‖)+
        (k:ℂ)*nextD H 0 (k*‖x-y‖)) := by
    rw [complexLaplace_two,ray_second h ht hk hx,ray_second h ht hk hx,← h₂]
    linear_combination (-(k:ℂ)^2*hankelScale k*nextD H 0 (k*‖x-y‖)) * h₁
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [negativeHelmholtz,hl,freesource,freeRay,Pi.one_apply,Complex.ofReal_one,nextD]
  simp only [Complex.real_smul,Nat.zero_add,Nat.cast_one,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul]
  field_simp
  <;> ring

#print axioms hankel_smooth
#print axioms radius_trace
#print axioms hankel_away
end Helmholtz.Simple.Upper.Defect
end

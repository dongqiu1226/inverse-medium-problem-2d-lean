import InxStripCone

/-! TeX 2209–2220, 2249. Conjugacy along the equator via the linearized
unit-speed Hamiltonian system. No input on conjugate points, the flow,
or the characteristic map is used. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Helmholtz.Instability.Strip

def dx (n : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun u => n u y) x
def dy (n : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (n x) y

/-- Along (x,y,pₓ,pᵧ)=(a+t,0,1,0), n=1 and dn=0 give unit optical speed.
For variations (0,J,0,P) of position and momentum, the linearization
of x'=p/n, p'=∇n/(2n) on |p|²=n is J'=P, 0=nₓᵧ J/2, P'=nᵧᵧ J/2.
The first-order energy constraint holds because nᵧ=0. -/
def AxisConjugate (n : ℝ → ℝ → ℝ) : Prop :=
  ∃ (a T : ℝ) (J P : ℝ → ℝ), 0 < T ∧ J 0 = 0 ∧ J T = 0 ∧ P 0 ≠ 0 ∧
    ∀ t ∈ Icc 0 T, n (a+t) 0 = 1 ∧ dx n (a+t) 0 = 0 ∧ dy n (a+t) 0 = 0 ∧
      deriv (dx n (a+t)) 0 * J t / 2 = 0 ∧ HasDerivAt J (P t) t ∧
      HasDerivAt P (deriv (dy n (a+t)) 0 * J t / 2) t

theorem profile_second (freq : ℝ) :
    HasDerivAt (deriv (profile freq)) (-2 * freq^2) 0 := by
  have h₀ := (hasDerivAt_id' (0:ℝ)).const_mul freq
  have hs := (Real.hasDerivAt_sinh (freq*0)).comp (0:ℝ) h₀
  have hc := (Real.hasDerivAt_cosh (freq*0)).comp (0:ℝ) h₀
  have he := (hs.const_mul (-2*freq)).mul ((hc.inv (Real.cosh_pos _).ne').pow 3)
  have hfun : deriv (profile freq) =
      fun y => -2*freq*Real.sinh (freq*y) * (Real.cosh (freq*y))⁻¹^3 :=
    funext fun y => (profile_derivative freq y).deriv
  rw [hfun]
  convert! he using 1
  all_goals first | rfl | (simp [Function.comp_def] <;> ring)

theorem conjugate_near_axis {freq a : ℝ} (hfreq : 0 < freq) {n : ℝ → ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 (Real.pi / freq), ∀ᶠ y in 𝓝 (0:ℝ),
      ∀ᶠ u in 𝓝 (a+t), n u y = profile freq y) :
    AxisConjugate n := by
  let J (t : ℝ) := Real.sin (freq*t)
  let P (t : ℝ) := freq * Real.cos (freq*t)
  refine ⟨a,Real.pi/freq,J,P,by positivity,by simp [J],?_,by simp [P,hfreq.ne'],?_⟩
  · rw [show J (Real.pi/freq) = Real.sin (freq*(Real.pi/freq)) from rfl,
      mul_div_cancel₀ _ hfreq.ne',Real.sin_pi]
  intro t ht
  have hv : n (a+t) =ᶠ[𝓝 0] profile freq :=
    (h t ht).mono fun _ hh => hh.self_of_nhds
  have hx : dx n (a+t) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [h t ht] with y hy
    exact ((hasDerivAt_const (a+t) (profile freq y)).congr_of_eventuallyEq hy).deriv
  have hxy : deriv (dx n (a+t)) 0 = 0 := by rw [hx.deriv_eq]; simp
  have hyy : deriv (dy n (a+t)) 0 = -2*freq^2 :=
    hv.deriv.deriv_eq.trans (profile_second freq).deriv
  refine ⟨by rw [hv.eq_of_nhds]; simp [profile],hx.eq_of_nhds,?_,by rw [hxy];ring,?_,?_⟩
  · rw [dy,hv.deriv_eq,(profile_derivative freq 0).deriv]
    simp
  · have he := (Real.hasDerivAt_sin (freq*t)).comp t ((hasDerivAt_id' t).const_mul freq)
    convert! he using 1 <;> first | rfl | simp [P,J,Function.comp_def,mul_comm]
  · rw [hyy]
    have he := ((Real.hasDerivAt_cos (freq*t)).comp t ((hasDerivAt_id' t).const_mul freq)).const_mul freq
    convert! he using 1 <;> first | rfl | (simp [P,J] <;> ring)

/-- The same Jacobi field survives every amplitude and frequency, including b=0.
Only a neighborhood of each axis point must be disjoint from the ripple. -/
theorem dyadic_conjugate {χ ψ : ℝ → ℝ} {lo hi a freq w : ℝ} {P : ℕ}
    (hfreq : 0 < freq) (hw : 0 < w) (hp : 0 < P)
    (hχ : ∀ x ∈ Ioo lo hi, χ x = 1) (hψ : ∀ y : ℝ, |y| ≤ 1 → ψ y = 1)
    (ha : lo < a) (hb : a + Real.pi/freq < hi)
    {q : ℝ → ℝ → ℝ}
    (hq : ∀ x ∈ Ioo lo hi, ∀ᶠ y in 𝓝 (0:ℝ), ∀ᶠ u in 𝓝 x, q u y = 0)
    (b N : ℝ) :
    AxisConjugate (fun x y => background χ ψ freq w P x y + b * (q x y * Real.cos (N*y))) := by
  apply conjugate_near_axis (a := a) hfreq
  intro t ht
  have ht' : a+t ∈ Ioo lo hi := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hs : |(0:ℝ)| < width w P := by rw [abs_zero];unfold width;positivity
  filter_upwards [hq _ ht',continuous_abs.continuousAt.eventually (Iio_mem_nhds hs)]
    with y hy hy'
  filter_upwards [hy,isOpen_Ioo.mem_nhds ht'] with u hu hu'
  rw [strip_identity hχ hψ hw freq hp hu' (le_of_lt hy'),hu]
  ring

#print axioms profile_second
#print axioms conjugate_near_axis
#print axioms dyadic_conjugate
end Helmholtz.Instability.Strip
end

import HourAWeight

/-!
Division on the elliptic region. First bound one derivative with
unfiltered data, then two derivatives using the commutator. The
constant in the self-interaction is E C/B² and is at most one half.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.EscapeGraph (scaled)
open scoped SchwartzMap

variable {f g d e : Function2} {n : Plane → ℝ} {A B C h E P Q R : ℝ} {K : 𝓢(Plane,ℂ)}

theorem PDE.norm (H : PDE n h E f d e g) (hE : 0 ≤ E) (hh : 0 < h) (ξ : Plane) :
    ‖scaled h ξ‖^2*‖𝓕 f ξ‖ ≤ E*‖𝓕 (lift n*f) ξ‖ + h^2*‖𝓕 g ξ‖ +
      2*h*(‖scaled h ξ‖*‖𝓕 d ξ‖+‖scaled h ξ‖*‖𝓕 e ξ‖) := by
  have he (i : Fin 2) (z : ℂ) : ‖(scaled h ξ i:ℂ)*z‖ ≤ ‖scaled h ξ‖*‖z‖ := by
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _)
  conv_lhs => rw [← Complex.norm_of_nonneg (norm_nonneg (scaled h ξ)),← norm_pow,← norm_mul,H]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · simp only [norm_mul,norm_pow,Complex.norm_of_nonneg hE,Complex.norm_of_nonneg hh.le,le_refl]
  · rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg hh.le]
    norm_num only [Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (he 0 _) (he 1 _))) (by positivity)

theorem PDE.one (H : PDE n h E f d e g) (hk : FrequencyCut K B) (hb : 1 ≤ B)
    (hE : 0 ≤ E) (hh : 0 < h) (hf : Regular f) (ξ : Plane) :
    ‖derivative K h f 1 ξ‖ ≤ E*‖𝓕 (lift n*f) ξ‖ + h^2*‖𝓕 g ξ‖ +
      2*h*(‖𝓕 d ξ‖+‖𝓕 e ξ‖) := by
  rw [derivative_norm,high_fft hf,pow_one]
  by_cases hx : ‖scaled h ξ‖ ≤ B
  · rw [symbol_zero hk hx,zero_mul,norm_zero,mul_zero]
    positivity
  have hs := hb.trans_lt (lt_of_not_ge hx)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (hk.2.2 (h • ξ))) (norm_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans hs)
  rw [← mul_assoc,← sq]
  refine (H.norm hE hh ξ).trans ?_
  have H₀ := le_mul_of_one_le_left (by positivity : 0 ≤ E*‖𝓕 (lift n*f) ξ‖ + h^2*‖𝓕 g ξ‖) hs.le
  linarith only [H₀]

theorem PDE.two (H : PDE n h E f d e g) (hn : MediumBound n C) (hk : FrequencyCut K B)
    (hE : 0 ≤ E) (hh : 0 < h) (hf : Regular f) (hd : Regular d) (he : Regular e)
    (ξ : Plane) :
    ‖derivative K h f 2 ξ‖ ≤ E*‖𝓕 (high K h (lift n*f)) ξ‖ + h^2*‖𝓕 g ξ‖ +
      2*h*(‖derivative K h d 1 ξ‖ + ‖derivative K h e 1 ξ‖) := by
  rw [derivative_norm,derivative_norm,derivative_norm,pow_one,high_fft hf,high_fft hd,
    high_fft he,high_fft (hf.product hn.continuous hn.bdd),norm_mul,norm_mul,norm_mul,norm_mul,
    mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (H.norm hE hh ξ) (norm_nonneg (symbol K h ξ))).trans ?_
  let z := ‖symbol K h ξ‖
  have hl : z*(h^2*‖𝓕 g ξ‖) ≤ h^2*‖𝓕 g ξ‖ :=
    mul_le_of_le_one_left (by positivity) (hk.2.2 (h • ξ))
  unfold z at hl
  linarith only [hl]

def crudePrice (P C : ℝ) := P*C+5

theorem crude_nn (hp : 0 ≤ P) (hc : 0 ≤ C) : 0 ≤ crudePrice P C :=
  add_nonneg (mul_nonneg hp hc) (by norm_num)

theorem PDE.crude (H : PDE n h E f d e g) (hn : MediumBound n C)
    (hk : FrequencyCut K B) (hb : 1 ≤ B) (hE : 0 ≤ E) (hp : E ≤ P)
    (hh : 0 < h) (hu : h ≤ 1) (hf : Regular f) (hd : Regular d) (he : Regular e)
    (hg : Regular g) (hf' : Size f A) (hd' : Size d A) (he' : Size e A) (hg' : Size g A) :
    Size (derivative K h f 1) (crudePrice P C*A) := by
  have hf₁ := hf.product hn.continuous hn.bdd
  have h₀ := Size.by_four ((hn.mult hf.1 hf').fft hf₁.2.1) (hg'.fft hg.2.1)
    (hd'.fft hd.2.1) (he'.fft he.2.1) hf₁.fourier hg.fourier hd.fourier he.fourier
    (derivative_cont hf K h 1) hE (sq_nonneg h) (by positivity : 0 ≤ 2*h) (H.one hk hb hE hh hf)
  have ha := hf'.nonneg
  have hc := hn.pos
  refine h₀.enlarge ?_
  unfold crudePrice
  nlinarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg hc.le ha),
    mul_le_mul_of_nonneg_right (show h^2 ≤ 1 from pow_le_one₀ hh.le hu) ha,
    mul_le_mul_of_nonneg_right hu ha]

theorem absorption (hb : 1 ≤ B) (hB : 2*P*C ≤ B^2)
    (hp : E ≤ P) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hm : A ≤ E*(C*(B⁻¹^2*A)+Q)+R) (hq : 0 ≤ Q) :
    A ≤ 2*(P*Q+R) := by
  have hpos := zero_lt_one.trans_le hb
  have h : 2*E*C*(B⁻¹^2) ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  nlinarith only [hm,mul_le_mul_of_nonneg_right hp hq,mul_le_mul_of_nonneg_right h ha]

theorem PDE.absorb (H : PDE n h E f d e g) (hn : MediumBound n C)
    (hk : FrequencyCut K B) (hb : 1 ≤ B) (hB : 2*P*C ≤ B^2) (hE : 0 ≤ E) (hp : E ≤ P)
    (hh : 0 < h) (hf : Regular f) (hd : Regular d) (he : Regular e)
    (hg : Regular g) (hg' : Size g A)
    (hd' : Size (derivative K h d 1) R) (he' : Size (derivative K h e 1) R)
    (hc : Size (high K h (lift n*f)-lift n*high K h f) Q) :
    Size (derivative K h f 2) (2*(P*Q + (h^2*A+2*h*(R+R)))) := by
  let V := derivative K h f 2
  have h₀ := hf.product hn.continuous hn.bdd
  have hv := hf.high_mem K h
  have h₁ := h₀.high_mem K h
  have step (X : ℝ) (hx : Size (high K h f) X) :
      Size V (E*(C*X+Q) + (h^2*A+2*h*(R+R))) := by
    have ht := (hn.mult hv.1 hx).add hc
    rw [show lift n*high K h f + (high K h (lift n*f)-lift n*high K h f) =
      high K h (lift n*f) by abel] at ht
    rw [← add_assoc]
    exact Size.by_four (ht.fft h₁.2.1) (hg'.fft hg.2.1) hd' he' h₁.fourier hg.fourier
      (derivative_cont hd K h 1) (derivative_cont he K h 1) (derivative_cont hf K h 2)
      hE (sq_nonneg h) (by positivity : 0 ≤ 2*h) (H.two hn hk hE hh hf hd he)
  have hs := step _ hv.mem
  obtain ⟨u,hu,_⟩ := hs
  have hnorm : Size V ‖u‖ := ⟨u,hu,le_rfl⟩
  have hx := (step _ (lower_order hk hb hf hnorm).2).exact_bound
  rw [amount hu] at hx
  exact hnorm.enlarge (absorption hb hB hp hn.pos.le (norm_nonneg _) hx hc.nonneg)

end Helmholtz.Nontrapping.ShellGain.Elliptic
end

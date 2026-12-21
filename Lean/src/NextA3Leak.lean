import NextA3Rows

/-! Only the enlarged momentum sum contributes after insertion.
All constants are independent of the packet, observation point, branch
time and h. The time factor contributes the required final power h. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter LongChain
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Actual (Pure near)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Shortening.Rounding (Fn)

variable {φ β β' : Plane → ℝ} {P : ℝ → Op} {r R h A B C D d : ℝ}
    {U V p q : Plane → ℂ} {u v : Signal}

theorem crossed_error (hu : rowSize (incomingRow p) A) (hv : rowSize V B)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : rowCap (fun x => U x - incomingRow p x) C)
    (hq : rowCap (fun x => V x - incomingRow q x) D) (f : Signal)
    (hi : Integrable (fun y => incomingRow p y * incomingRow q y * f y))
    (hz : (∫ y, incomingRow p y * incomingRow q y * f y) = 0) :
    ‖∫ y, U y * V y * f y‖ ≤ (B*C+A*D)*‖f‖ := by
  obtain ⟨h₁,h₁'⟩ := piece_row hv hb hp f
  obtain ⟨h₂,h₂'⟩ := piece_row hu ha hq f
  have he : (fun y => U y * V y * f y) = fun y =>
      V y * (U y - incomingRow p y) * f y +
      incomingRow p y * (V y - incomingRow q y) * f y +
      incomingRow p y * incomingRow q y * f y := by
    funext y
    ring
  rw [he,integral_add (h₁.fun_add h₂) hi,integral_add h₁ h₂,hz,add_zero,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁' h₂')

theorem insert_error (hh : 0 < h) (ha : 0 < A) (hb : 0 < B)
    (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : SymbolOf P (complexSymbol φ)) (hn : ‖P h‖ ≤ 1)
    (hu : Insert β U h A u) (hv : Insert β' V h B v)
    (hs : sumSupported h r R (inserted h β u) (inserted h β' v)) (f : Signal) :
    ‖∫ y, U y * V y * (f-P h f : Signal) y‖ ≤ 4*A*B*‖f‖ := by
  obtain ⟨hi,hz⟩ := annulus_annihilate smooth_inversion physical_inverse hh hr hφ
    (P:=P) hP hu.integrable hv.integrable hs hu.lp f
  refine (crossed_error hu.approx hv.raw (by positivity) (by positivity)
    hu.error hv.error _ hi hz).trans ?_
  refine (mul_le_mul_of_nonneg_left (complement_norm hn f) (by positivity)).trans_eq ?_
  field_simp
  <;> ring

structure Pad (P : ℝ → Op) (d : ℝ) : Prop where
  multiplier : ∃ (φ : Plane → ℝ) (r R : ℝ), 0 < r ∧ r ≤ d/2 ∧ 4*d⁻¹+d ≤ R ∧
    SumAnnulus r R φ ∧ SymbolOf P (complexSymbol φ)
  contraction : ∀ h, ‖P h‖ ≤ 1

variable {m n : ℝ → Plane → ℝ} {b b' e e' : Symbol} {χ «ω» α : ℝ → ℝ}
  {f w : Fn} {Z : Set Phase} {ρ γ τ T s : ℝ} {z a a' : Phase}

theorem Active.supports (H : Active f d γ b e e') (hd : 0 < d)
    (he : near e a s) (he' : near e' a' s) (hs : 0 < s)
    (hbox : 6*s ≤ boxMargin (lower d) d⁻¹ d) (hβ : Mask β a.2 s) (hβ' : Mask β' a'.2 s)
    (hr : r ≤ d/2) (hR : 4*d⁻¹+d ≤ R) (u v : Signal) (h : ℝ) :
    sumSupported h r R (inserted h β u) (inserted h β' v) := by
  obtain ⟨L,hL,J,hJ,hL',hJ',hgap,_⟩ := H.witnesses
  have ht := retained_sum hd hL'.2 hJ'.2 hgap
    (hβ.radius hs he hL hbox) (hβ'.radius hs he' hJ hbox) u v h
  intro ξ η hx hy
  obtain ⟨h₁,h₂⟩ := ht ξ η hx hy
  exact ⟨hr.trans h₁,h₂.trans hR⟩

theorem Inside.subset (he : Inside ρ e) : footprint e ⊆ Metric.closedBall 0 ρ := by
  intro y hy
  simpa [Metric.mem_closedBall] using he y hy

variable (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z)
include S

theorem Stage.active_leak (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e a s) (hq : near e' a' s)
    (hA : Active f d γ b e e') (hP : Pad P d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := partOp m n b b' e e' χ (longWeight «ω» α) h
      ‖L - L.comp (P h)‖ ≤ C*h := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans S.spatial
  obtain ⟨β,hβ⟩ := mask_exists S.win.small a.2
  obtain ⟨β',hβ'⟩ := mask_exists S.win.small a'.2
  obtain ⟨A,hA',h₁⟩ := uniform_rows hβ S.win.small hp hρ heρ S.left he S.profile m
  obtain ⟨B,hB,h₂⟩ := uniform_rows hβ' S.win.small hq hρ heρ' S.right he' S.profile n
  obtain ⟨φ,r,R,hr,hr',hR,hφ,hpad⟩ := hP.multiplier
  obtain ⟨D,hD,h₃⟩ := S.time.bound
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  let Ω := Metric.closedBall (0:Plane) ρ
  let C := timeFactor Ω T D * (4*A*B)
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mixed_joint M.smooth S.left he S.profile,
    mixed_joint N.smooth S.right he' S.profile,short_action M.smooth N.smooth S.profile
      S.left S.right he he' S.time.smooth_weight S.time.ends] with h hh hw hv ht
  have hpos : 0 < h := hh
  refine (annular_time_error (P:=P h) hpos hD.le (show 0 ≤ 4*A*B by positivity)
    S.time.smooth_weight.continuous hw hv (isCompact_closedBall (0:Plane) ρ)
    (mixed_support S.left he hpos S.inside.subset heρ.subset m χ) h₃ ht ?_).trans ?_
  · intro x t _ _ g
    obtain ⟨u,hu⟩ := h₁ h hpos t x
    obtain ⟨v,hv'⟩ := h₂ h hpos (-t) x
    exact insert_error hpos hA' hB hr hφ hpad (hP.contraction h) hu hv'
      (hA.supports S.win.radius hp hq S.win.small S.win.box hβ hβ' hr' hR u v h) g
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C]) hpos.le

theorem Stage.discard_op (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e a s) (hq : near e' a' s)
    (hA : ¬ Active f d γ b e e') :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖partOp m n b b' e e' χ (longWeight «ω» α) h‖ ≤ C*h := by
  obtain ⟨A,hA',h₁⟩ := S.dropped he he' heρ heρ' hp hq 0
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  let Ω := Metric.closedBall (0:Plane) ρ
  have hΩ : 0 ≤ area Ω := ENNReal.toReal_nonneg
  refine ⟨A*(area Ω + 1),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,mixed_joint M.smooth S.left he S.profile,
    mixed_joint N.smooth S.right he' S.profile,short_action M.smooth N.smooth S.profile
      S.left S.right he he' S.time.smooth_weight S.time.ends] with h hh hk hw hv ht
  have hpos : 0 < h := hh
  have hb := hk hA
  simp only [zero_add,pow_one] at hb
  rw [mul_right_comm]
  exact compact_schur (isCompact_closedBall (0:Plane) ρ) ht
    (piece_measurable h T S.time.smooth_weight.continuous hw hv)
    (part_support hpos S.left he S.inside heρ m n b' e' χ (longWeight «ω» α) T)
    (by positivity : 0 < A*h) hb

theorem Stage.cell_leak (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e a s) (hq : near e' a' s) (hP : Pad P d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := partOp m n b b' e e' χ (longWeight «ω» α) h
      ‖L - L.comp (P h)‖ ≤ C*h := by
  by_cases ha : Active f d γ b e e'
  · exact S.active_leak he he' heρ heρ' hp hq ha hP
  obtain ⟨C,hC,hb⟩ := S.discard_op he he' heρ heρ' hp hq ha
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hb] with h hu
  let L := partOp m n b b' e e' χ (longWeight «ω» α) h
  have hv := (L.opNorm_comp_le (P h)).trans
    (mul_le_of_le_one_right (norm_nonneg L) (hP.contraction h))
  exact (norm_sub_le L _).trans ((add_le_add hu (hv.trans hu)).trans_eq (by ring))

end Helmholtz.Nontrapping.ShellGain.Late
end

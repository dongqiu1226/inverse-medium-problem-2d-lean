import FinishDLongRows

/-! For retained cells use the annulus at a cost h^k before time
integration. For discarded cells take order k+1 in the kernel
bound and apply the Schur estimate on the fixed compact support. -/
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

theorem insert_error_order (k : ℕ) (hh : 0 < h) (ha : 0 < A) (hb : 0 < B)
    (hr : 0 < r) (hφ : SumAnnulus r R φ)
    (hP : SymbolOf P (complexSymbol φ)) (hn : ‖P h‖ ≤ 1)
    (hu : OrderInsert k β U h A u) (hv : OrderInsert k β' V h B v)
    (hs : sumSupported h r R (inserted h β u) (inserted h β' v)) (f : Signal) :
    ‖∫ y, U y * V y * (f-P h f : Signal) y‖ ≤ 4*A*B*h^k*‖f‖ := by
  obtain ⟨hi,hz⟩ := annulus_annihilate smooth_inversion physical_inverse hh hr hφ
    (P:=P) hP hu.integrable hv.integrable hs hu.lp f
  refine (crossed_error hu.approx hv.raw (by positivity) (by positivity)
    hu.error hv.error _ hi hz).trans ?_
  refine (mul_le_mul_of_nonneg_left (complement_norm hn f) (by positivity)).trans_eq ?_
  rw [pow_add h k 2]
  field_simp
  <;> ring

variable {m n : ℝ → Plane → ℝ} {b b' e e' : Symbol} {χ «ω» α : ℝ → ℝ}
  {f w : Fn} {Z : Set Phase} {ρ γ τ T s : ℝ} {z a a' : Phase}

variable (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z)
include S

theorem Stage.active_order (k : ℕ) (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e a s) (hq : near e' a' s)
    (hA : Active f d γ b e e') (hP : Pad P d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := partOp m n b b' e e' χ (longWeight «ω» α) h
      ‖L - L.comp (P h)‖ ≤ C*h^(k+1) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans S.spatial
  obtain ⟨β,hβ⟩ := mask_exists S.win.small a.2
  obtain ⟨β',hβ'⟩ := mask_exists S.win.small a'.2
  obtain ⟨A,hA',h₁⟩ := uniform_order k hβ S.win.small hp hρ heρ S.left he S.profile m
  obtain ⟨B,hB,h₂⟩ := uniform_order k hβ' S.win.small hq hρ heρ' S.right he' S.profile n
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
  refine (annular_time_error (P:=P h) hpos hD.le (show 0 ≤ 4*A*B*h^k by positivity)
    S.time.smooth_weight.continuous hw hv (isCompact_closedBall (0:Plane) ρ)
    (mixed_support S.left he hpos S.inside.subset heρ.subset m χ) h₃ ht ?_).trans ?_
  · intro x t _ _ g
    obtain ⟨u,hu⟩ := h₁ h hpos t x
    obtain ⟨v,hv'⟩ := h₂ h hpos (-t) x
    exact insert_error_order k hpos hA' hB hr hφ hpad (hP.contraction h) hu hv'
      (hA.supports S.win.radius hp hq S.win.small S.win.box hβ hβ' hr' hR u v h) g
  rw [show timeFactor Ω T D*h*(4*A*B*h^k) = C*h^(k+1) by
    unfold C
    rw [pow_succ]
    ring]
  exact mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C]) (by positivity)

theorem Stage.discard_order (k : ℕ) (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e a s) (hq : near e' a' s)
    (hA : ¬ Active f d γ b e e') :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖partOp m n b b' e e' χ (longWeight «ω» α) h‖ ≤ C*h^(k+1) := by
  obtain ⟨A,hA',h₁⟩ := S.dropped he he' heρ heρ' hp hq k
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
  rw [mul_right_comm]
  exact compact_schur (isCompact_closedBall (0:Plane) ρ) ht
    (piece_measurable h T S.time.smooth_weight.continuous hw hv)
    (part_support hpos S.left he S.inside heρ m n b' e' χ (longWeight «ω» α) T)
    (by positivity : 0 < A*h^(k+1)) hb

theorem Stage.cell_order (k : ℕ) (he : Pure e) (he' : Pure e') (heρ : Inside ρ e)
    (heρ' : Inside ρ e') (hp : near e a s) (hq : near e' a' s) (hP : Pad P d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let L := partOp m n b b' e e' χ (longWeight «ω» α) h
      ‖L - L.comp (P h)‖ ≤ C*h^(k+1) := by
  by_cases ha : Active f d γ b e e'
  · exact S.active_order k he he' heρ heρ' hp hq ha hP
  obtain ⟨C,hC,hb⟩ := S.discard_order k he he' heρ heρ' hp hq ha
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hb] with h hu
  let L := partOp m n b b' e e' χ (longWeight «ω» α) h
  have hv := (L.opNorm_comp_le (P h)).trans
    (mul_le_of_le_one_right (norm_nonneg L) (hP.contraction h))
  exact (norm_sub_le L _).trans ((add_le_add hu (hv.trans hu)).trans_eq (by ring))

end Helmholtz.Nontrapping.ShellGain.Late
end

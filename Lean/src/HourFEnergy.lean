import HourFWeakCut

/-! Polynomial cost of the cutoff. Green's formula is applied before
translation. In particular, we need no bound for the uncut normal
derivative at the outer boundary of the disk. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {φ ψ : C(ℂ,ℝ)} {t N k : ℕ → ℝ}
    {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem mod_dom {u : ℕ → X} {v : ℕ → Y} (hu : Moderate t u)
    (hv : ∀ m, ‖v m‖ ≤ ‖u m‖) : Moderate t v := by
  obtain ⟨l,C,hC,H⟩ := hu
  exact ⟨l,C,hC,H.mono fun m hm => (hv m).trans hm⟩

theorem mod_norm {u : ℕ → X} (hu : Moderate t u) : Moderate t (fun m => ‖u m‖) :=
  mod_dom hu (fun _ => by simp)

theorem mod_sum {u v : ℕ → X} (d : Mesh N k)
    (hu : Moderate (scale k) u) (hv : Moderate (scale k) v) :
    Moderate (scale k) (fun m => u m + v m) := by
  obtain ⟨n,C,hC,H⟩ := hu
  obtain ⟨j,D,hD,G⟩ := hv
  refine ⟨n+j,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [H,G] with m hm hm'
  have hp := d.pos m
  have hb (a : ℕ) (ha : a ≤ n+j) : (scale k m ^ a)⁻¹ ≤ (scale k m ^ (n+j))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_of_le_one hp.le (d.upper m) ha)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hm.trans (mul_le_mul_of_nonneg_left (hb n (by omega)) hC))
    (hm'.trans (mul_le_mul_of_nonneg_left (hb j (by omega)) hD)))

theorem mod_op {u : ℕ → Waves area} (ht : ∀ m, 0 < t m)
    (hu : Moderate t u) (P : LocalOp) : Moderate t (fun m => P (u m)) :=
  hu.act (R:=fun _ => P) ht (d:=0) (norm_nonneg P) (fun _ => by simp)

abbrev squareScale (k : ℕ → ℝ) (m : ℕ) : ℂ := ((scale k m)^2 : ℝ)

theorem mod_square {u : ℕ → Waves area} (d : Mesh N k) (hu : Moderate (scale k) u) :
    Moderate (scale k) (fun m => squareScale k m • u m) := by
  apply mod_dom hu
  intro m
  rw [norm_smul,squareScale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (d.pos m).le (d.upper m))

theorem energy_bound (M : Model ℂ) (bg : M.Background) (green : GreenTesting)
    {s : ℝ} (hp : 0 < s) (hs : s ≤ 1) {u g a b : Waves area}
    (hw : Weak insertTest (freeDifferential s) (baseOp area coordinates M) u g)
    (ha : DerivativeOn interior u a 1) (hb : DerivativeOn interior u b Complex.I)
    (hψ : ContDiff ℝ ∞ ψ) (hh : tsupport ψ ⊆ interior) :
    let A := ‖spatial ψ u‖
    let B := ‖spatial ψ g‖
    let C := ‖spatial (derivCut ψ hψ 1) u‖
    let D := ‖spatial (derivCut ψ hψ Complex.I) u‖
    s * ‖gradTerm ψ hψ u a 1‖ ≤ A + B + C + D ∧
    s * ‖gradTerm ψ hψ u b Complex.I‖ ≤ A + B + C + D := by
  have hG := green M s hp u g hw interior Metric.isOpen_ball interior_small a b ha hb ψ hψ hh
  rw [inner_add_right,Complex.add_re] at hG
  have hU := index_bound M bg (spatial ψ u)
  have hP := (Complex.re_le_norm (inner ℂ (spatial ψ u) (spatial ψ g))).trans
    (norm_inner_le_norm _ _)
  have hi (z : Waves area) (e : ℂ) :
      ‖gradTerm ψ hψ u z e‖^2 = energyTerm ψ hψ u z e + ‖spatial (derivCut ψ hψ e) u‖^2 :=
    ims (spatial_self ψ) _ _
  let A := ‖spatial ψ u‖
  let B := ‖spatial ψ g‖
  let C := ‖spatial (derivCut ψ hψ 1) u‖
  let D := ‖spatial (derivCut ψ hψ Complex.I) u‖
  have hE : (s * ‖gradTerm ψ hψ u a 1‖)^2 + (s * ‖gradTerm ψ hψ u b Complex.I‖)^2 ≤
      A^2 + A*B + C^2 + D^2 := by
    rw [mul_pow,mul_pow,hi,hi]
    have hs' : s^2 ≤ 1 := pow_le_one₀ hp.le hs
    unfold A B C D
    linarith [mul_le_of_le_one_left (sq_nonneg C) hs',mul_le_of_le_one_left (sq_nonneg D) hs']
  have hS : A^2 + A*B + C^2 + D^2 ≤ (A+B+C+D)^2 := by
    have ha' : 0 ≤ A := norm_nonneg _
    have hb' : 0 ≤ B := norm_nonneg _
    have hc' : 0 ≤ C := norm_nonneg _
    have hd' : 0 ≤ D := norm_nonneg _
    nlinarith [mul_nonneg ha' hb',mul_nonneg (add_nonneg ha' hb') hc',
      mul_nonneg (add_nonneg (add_nonneg ha' hb') hc') hd']
  have hT := hE.trans hS
  have hpos : 0 ≤ A+B+C+D := by unfold A B C D; positivity
  constructor
  · exact (sq_le_sq₀ (by positivity) hpos).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans hT)
  · exact (sq_le_sq₀ (by positivity) hpos).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans hT)

variable {u g a b : ℕ → Waves area}

theorem gradient_growth (M : Model ℂ) (bg : M.Background) (green : GreenTesting)
    (d : Mesh N k) (hm : Moderate (scale k) u) (hg : Moderate (scale k) g)
    (hw : ∀ m, Weak insertTest (freeDifferential (scale k m)) (baseOp area coordinates M)
      (u m) (g m))
    (ha : ∀ m, DerivativeOn interior (u m) (a m) 1)
    (hb : ∀ m, DerivativeOn interior (u m) (b m) Complex.I)
    (hψ : ContDiff ℝ ∞ ψ) (hh : tsupport ψ ⊆ interior) :
    Moderate (scale k) (fun m => squareScale k m • spatial ψ (a m)) ∧
    Moderate (scale k) (fun m => squareScale k m • spatial ψ (b m)) := by
  let H := fun m => ‖spatial ψ (u m)‖ + ‖spatial ψ (g m)‖ +
    ‖spatial (derivCut ψ hψ 1) (u m)‖ + ‖spatial (derivCut ψ hψ Complex.I) (u m)‖
  have hH : Moderate (scale k) H :=
    mod_sum d (mod_sum d (mod_sum d (mod_norm (mod_op d.pos hm (spatial ψ)))
      (mod_norm (mod_op d.pos hg (spatial ψ))))
      (mod_norm (mod_op d.pos hm (spatial (derivCut ψ hψ 1)))))
      (mod_norm (mod_op d.pos hm (spatial (derivCut ψ hψ Complex.I))))
  have bound (e : ℂ) (v : ℕ → Waves area)
      (he : ∀ m, scale k m * ‖gradTerm ψ hψ (u m) (v m) e‖ ≤ H m) :
      Moderate (scale k) (fun m => squareScale k m • spatial ψ (v m)) := by
    have ht : Moderate (scale k)
        (fun m => squareScale k m • gradTerm ψ hψ (u m) (v m) e) := by
      apply mod_dom hH
      intro m
      rw [norm_smul,squareScale,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      refine le_trans ?_ ((he m).trans (le_abs_self _))
      exact mul_le_mul_of_nonneg_right (by nlinarith [d.pos m,d.upper m]) (norm_nonneg _)
    have hn := ht.sub (mod_square d (mod_op d.pos hm (spatial (derivCut ψ hψ e)))) d.pos d.upper
    simpa only [gradTerm,smul_add,add_sub_cancel_right] using hn
  have E (m : ℕ) := energy_bound M bg green (d.pos m) (d.upper m) (hw m) (ha m) (hb m) hψ hh
  exact ⟨bound 1 a (fun m => (E m).1),bound Complex.I b (fun m => (E m).2)⟩

set_option maxHeartbeats 1600000 in
theorem forcing_growth (M : Model ℂ) (bg : M.Background) (green : GreenTesting)
    (d : Mesh N k) (hm : Moderate (scale k) u) (hg : Moderate (scale k) g)
    (hw : ∀ m, Weak insertTest (freeDifferential (scale k m)) (baseOp area coordinates M)
      (u m) (g m))
    (ha : ∀ m, DerivativeOn interior (u m) (a m) 1)
    (hb : ∀ m, DerivativeOn interior (u m) (b m) Complex.I)
    (hφ : ContDiff ℝ ∞ φ) (hf : tsupport φ ⊆ Metric.closedBall (0:ℂ) 2) :
    Moderate (scale k) (fun m => forcing M (scale k m) hφ (u m) (g m) (a m) (b m)) := by
  obtain ⟨ψ,hψ,_,hs,he⟩ := bigger_bump (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3) (0:ℂ)
  obtain ⟨h₁,h₂⟩ := gradient_growth M bg green d hm hg hw ha hb hψ
    (hs.trans (Metric.closedBall_subset_ball (by norm_num : ((2:ℝ)+3)/2 < 3)))
  have aux (v : ℕ → Waves area) (e : ℂ)
      (hv : Moderate (scale k) (fun m => squareScale k m • spatial ψ (v m))) :
      Moderate (scale k) (fun m => squareScale k m • spatial (derivCut φ hφ e) (v m)) := by
    simpa only [map_smul,gradient_cut hφ hf he] using mod_op d.pos hv (spatial (derivCut φ hφ e))
  have hA := aux a 1 h₁
  have hB := aux b Complex.I h₂
  have hD := mod_sum d (mod_sum d hA hA) (mod_sum d hB hB)
  have hE := mod_sum d (mod_square d (mod_op d.pos hm (spatial (lapCut φ hφ)))) hD
  have hG := mod_op d.pos (mod_sum d hg (mod_op d.pos hm (baseOp area coordinates M))) (spatial φ)
  simpa only [forcing,two_smul,smul_add,squareScale] using hG.sub hE d.pos d.upper

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end

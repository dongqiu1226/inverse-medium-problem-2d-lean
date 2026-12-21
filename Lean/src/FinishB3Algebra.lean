import FinishB3Jets

/-! Estimates for functions on open sets using the actual ambient
derivative, valid also in the path spaces used for the geodesic ODE. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024

variable {ι E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {s : Set E} {t : Set F}
  {f f' : ι → E → F} {g : ι → E → G} {β : ℝ} {n : ℕ}

theorem Step.add (h : Step β s f) (h' : Step β s f') :
    Step β s (fun i x => f i x + f' i x) := by
  obtain ⟨⟨A,hA,u⟩,B,hB,v⟩ := h
  obtain ⟨⟨C,hC,w⟩,D,hD,z⟩ := h'
  refine ⟨⟨A+C,by positivity,fun i x hx =>
    (norm_add_le _ _).trans (add_le_add (u i x hx) (w i x hx))⟩,B+D,by positivity,?_⟩
  intro i x hx y hy
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (v i x hx y hy) (z i x hx y hy))

theorem Step.linear (h : Step β s f) (T : F →L[ℝ] G) :
    Step β s (fun i x => T (f i x)) := by
  obtain ⟨⟨A,hA,u⟩,B,hB,v⟩ := h
  refine ⟨⟨‖T‖*A,by positivity,fun i x hx =>
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u i _ hx) (norm_nonneg _))⟩,
    ‖T‖*B,by positivity,?_⟩
  intro i x hx y hy
  rw [← map_sub,mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (v i x hx y hy) (norm_nonneg _))

theorem Step.bilinear (h : Step β s f) (q : Step β s g) (T : F →L[ℝ] G →L[ℝ] H) :
    Step β s (fun i x => T (f i x) (g i x)) := by
  obtain ⟨⟨A,hA,u⟩,B,hB,v⟩ := h.linear T
  obtain ⟨⟨C,hC,w⟩,D,hD,z⟩ := q
  refine ⟨⟨A*C,by positivity,fun i x hx => ((T _).le_opNorm _).trans
    (mul_le_mul (u i x hx) (w i x hx) (norm_nonneg _) hA)⟩,A*D+B*C,by positivity,?_⟩
  intro i x hx y hy
  rw [show T (f i x) (g i x)-T (f i y) (g i y) =
      T (f i x) (g i x-g i y)+(T (f i x)-T (f i y)) (g i y) by
        rw [map_sub,ContinuousLinearMap.sub_apply]; abel,add_mul,
    mul_assoc A,mul_right_comm B C]
  exact (norm_add_le _ _).trans (add_le_add
    (((T _).le_opNorm _).trans (mul_le_mul (u i x hx) (z i x hx y hy) (norm_nonneg _) hA))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (v i x hx y hy) (w i y hy)
      (norm_nonneg _) (by positivity))))

theorem Step.constant (s : Set E) (a : F) : Step β s (fun _ : ι => fun _ => a) := by
  refine ⟨⟨‖a‖,norm_nonneg _,fun _ _ _ => le_rfl⟩,0,le_rfl,?_⟩
  intro i x hx y hy
  simp

theorem Jets.constant (s : Set E) (a : F) : Jets n β s (fun _ : ι => fun _ => a) := by
  refine ⟨fun _ _ _ => contDiffAt_const,?_⟩
  intro j hj
  by_cases he : j = 0
  · subst j; exact zero_jet.mpr (Step.constant _ _)
  have hz : jet j (fun _ : ι => fun _ : E => a) =
      fun _ _ => (0 : E [×j]→L[ℝ] F) := by
    funext i x
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜:=ℝ) (E:=E) he a) x
  rw [hz]
  exact Step.constant _ _

theorem Jets.add (hs : IsOpen s) (h : Jets n β s f) (q : Jets n β s f') :
    Jets n β s (fun i x => f i x + f' i x) := by
  induction n generalizing F with
  | zero =>
    apply Jets.base _ (h.step.add q.step)
    exact fun i x hx => (h.regular i x hx).add (q.regular i x hx)
  | succ n ih =>
    exact Jets.raise hs (h.step.add q.step) (ih h.derivative q.derivative)
      (fun i x hx => (h.diff i hx).hasFDerivAt.add (q.diff i hx).hasFDerivAt)

theorem Jets.linear (hs : IsOpen s) (h : Jets n β s f) (T : F →L[ℝ] G) :
    Jets n β s (fun i x => T (f i x)) := by
  induction n generalizing F G with
  | zero =>
    apply Jets.base _ (h.step.linear T)
    exact fun i x hx => T.contDiff.contDiffAt.comp x (h.regular i x hx)
  | succ n ih =>
    apply Jets.raise hs (h.step.linear T) (ih h.derivative (ContinuousLinearMap.compL ℝ E F G T))
    intro i x hx
    exact T.hasFDerivAt.comp x (h.diff i hx).hasFDerivAt

theorem Jets.neg (hs : IsOpen s) (h : Jets n β s f) :
    Jets n β s (fun i x => -f i x) :=
  h.linear hs (-(ContinuousLinearMap.id ℝ F))

theorem Jets.sub (hs : IsOpen s) (h : Jets n β s f) (q : Jets n β s f') :
    Jets n β s (fun i x => f i x - f' i x) := by
  simpa only [sub_eq_add_neg] using h.add hs (q.neg hs)

theorem Jets.prod (hs : IsOpen s) (h : Jets n β s f) (q : Jets n β s g) :
    Jets n β s (fun i x => (f i x,g i x)) := by
  have u := (h.linear hs (ContinuousLinearMap.inl ℝ F G)).add hs
    (q.linear hs (ContinuousLinearMap.inr ℝ F G))
  apply u.congr
  intro i x _
  exact Eventually.of_forall fun y => by ext <;> simp

theorem Jets.bilinear (hs : IsOpen s) (h : Jets n β s f) (q : Jets n β s g)
    (T : F →L[ℝ] G →L[ℝ] H) : Jets n β s (fun i x => T (f i x) (g i x)) := by
  induction n generalizing F G H with
  | zero =>
    apply Jets.base _ (h.step.bilinear q.step T)
    exact fun i x hx => (T.contDiff.contDiffAt.comp x (h.regular i x hx)).clm_apply
      (q.regular i x hx)
  | succ n ih =>
    have h₁ := ih (h.down.linear hs T) q.derivative (ContinuousLinearMap.compL ℝ E G H)
    have h₂ := ih (q.down.linear hs T.flip) h.derivative (ContinuousLinearMap.compL ℝ E F H)
    apply Jets.raise hs (h.step.bilinear q.step T) (h₁.add hs h₂)
    intro i x hx
    have hd := (T.hasFDerivAt.comp x (h.diff i hx).hasFDerivAt).clm_apply
      (q.diff i hx).hasFDerivAt
    convert hd using 1 <;> first | rfl | (ext1 v; exact add_comm _ _)

theorem Jets.compL {u : ι → E → G →L[ℝ] H} {v : ι → E → F →L[ℝ] G}
    (hs : IsOpen s) (h : Jets n β s u) (q : Jets n β s v) :
    Jets n β s (fun i x => (u i x).comp (v i x)) :=
  h.bilinear hs q (ContinuousLinearMap.compL ℝ F G H)

theorem Jets.applyL {u : ι → E → G →L[ℝ] H} (hs : IsOpen s)
    (h : Jets n β s u) (q : Jets n β s g) :
    Jets n β s (fun i x => u i x (g i x)) :=
  h.bilinear hs q (ContinuousLinearMap.id ℝ (G →L[ℝ] H))

theorem Step.compose {u : ι → F → G} (h : Step β t u)
    (hb : 0 ≤ β) (hl : Modulus 1 s f) (hm : ∀ i, MapsTo (f i) s t) :
    Step β s (fun i x => u i (f i x)) := by
  obtain ⟨⟨A,hA,h⟩,B,hB,w⟩ := h
  obtain ⟨C,hC,q⟩ := hl
  refine ⟨⟨A,hA,fun i x hx => h i _ (hm i hx)⟩,B*C^β,by positivity,?_⟩
  intro i x hx y hy
  have hv := q i x hx y hy
  rw [Real.rpow_one] at hv
  rw [mul_assoc,← Real.mul_rpow hC (norm_nonneg _)]
  exact (w i _ (hm i hx) _ (hm i hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv hb) hB)

theorem Jets.compose {u : ι → F → G} (h : Jets n β t u) (hs : IsOpen s)
    (hb : 0 ≤ β) (q : Jets n β s f) (hl : Modulus 1 s f) (hm : ∀ i, MapsTo (f i) s t) :
    Jets n β s (fun i x => u i (f i x)) := by
  induction n generalizing G with
  | zero =>
    apply Jets.base _ (h.step.compose hb hl hm)
    exact fun i x hx => (h.regular i _ (hm i hx)).comp x (q.regular i x hx)
  | succ n ih =>
    have hv := ih h.derivative q.down
    exact Jets.raise hs (h.step.compose hb hl hm) (hv.compL hs q.derivative)
      fun i x hx => (h.diff i (hm i hx)).hasFDerivAt.comp x (q.diff i hx).hasFDerivAt

end Helmholtz.Simple.Upper.Uniform
end

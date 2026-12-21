import Helmholtz.Geodesics

/-!
Lemma 4.7, lines 1178–1197. Category C.
At the first insertion the two momenta agree. At the second they
sum to zero. The three propagators may be perturbed independently.
Compactness gives the gap *before* the choice of box radii, the
errors of propagation, and the Fourier cutoffs.
-/

noncomputable section
open Set
namespace Helmholtz.P1Path

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Phase := Point × Point
abbrev Flow := ℝ → Phase → Phase
abbrev Times := Fin 3 → ℝ
abbrev Ends := Fin 6 → Phase
abbrev Trial := Phase × Times × Ends

def flip (z : Phase) : Phase := (z.1, -z.2)

/-- The legs 0 → 1, 2 → 3, 4 → 5 have times -t₁, s, -t₂.
The order of the two internal endpoints 1,2 is immaterial for
the first momentum condition. -/
def mismatch (Φ : Flow) (z : Phase) (t : Times) (w : Ends) : ℝ :=
  dist (w 0) z + dist (w 4) z +
  dist (Φ (-t 0) (w 0)) (w 1) + dist (w 1) (w 2) +
  dist (Φ (t 1) (w 2)) (w 3) + dist (Φ (-t 2) (w 4)) (w 5) +
  dist (w 3) (flip (w 5))

/-- Zero error forces an exact reversed return at the common test point. -/
theorem mismatch_pos (Φ : Flow) (n : Point → ℝ) (z : Phase) (t : Times) (w : Ends)
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {E : ℝ} (hp : 0 < E) (he : ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E) :
    0 < mismatch Φ z t w := by
  by_contra! h
  unfold mismatch at h
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a+b ≤ 0) :
      a ≤ 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
  obtain ⟨h,h35⟩ := step (by positivity) dist_nonneg h
  obtain ⟨h,h45⟩ := step (by positivity) dist_nonneg h
  obtain ⟨h,h23⟩ := step (by positivity) dist_nonneg h
  obtain ⟨h,h12⟩ := step (by positivity) dist_nonneg h
  obtain ⟨h,h01⟩ := step (by positivity) dist_nonneg h
  obtain ⟨h,h4⟩ := step dist_nonneg dist_nonneg h
  have h0 := dist_eq_zero.mp (le_antisymm h dist_nonneg)
  simp only [dist_eq_zero] at h35 h45 h23 h12 h01 h4
  apply Geodesics.no_reversed_hit Φ n hadd hrev hp he (t 1 + -t 0) (-t 2)
  change Φ (t 1 + -t 0) z = flip (Φ (-t 2) z)
  calc
    _ = Φ (t 1) (Φ (-t 0) (w 0)) := by rw [hadd, h0]
    _ = flip (w 5) := by rw [h01,h12,h23,h35]
    _ = _ := by rw [← h45,h4]

def trials (Z B : Set Phase) (T : ℝ) : Set Trial :=
  Z ×ˢ ((Set.pi univ (fun _ : Fin 3 => Icc (-T) T)) ×ˢ
        (Set.pi univ (fun _ : Fin 6 => B)))

set_option maxHeartbeats 600000 in
theorem uniform_gap (Φ : Flow) (n : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} {T : ℝ} (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z t w, (z,t,w) ∈ trials Z B T → δ ≤ mismatch Φ z t w := by
  have hK : IsCompact (trials Z B T) :=
    hz.prod ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod
      (isCompact_univ_pi (fun _ => hb)))
  let G := fun v : Trial => mismatch Φ v.1 v.2.1 v.2.2
  have hg : Continuous G := by
    unfold G mismatch flip
    have h0 : Continuous (fun v : Trial => Φ (-v.2.1 0) (v.2.2 0)) :=
      hΦ.comp (show Continuous (fun v : Trial => (-v.2.1 0, v.2.2 0)) by fun_prop)
    have h1 : Continuous (fun v : Trial => Φ (v.2.1 1) (v.2.2 2)) :=
      hΦ.comp (show Continuous (fun v : Trial => (v.2.1 1, v.2.2 2)) by fun_prop)
    have h2 : Continuous (fun v : Trial => Φ (-v.2.1 2) (v.2.2 4)) :=
      hΦ.comp (show Continuous (fun v : Trial => (-v.2.1 2, v.2.2 4)) by fun_prop)
    fun_prop
  by_cases h : (trials Z B T).Nonempty
  · obtain ⟨v,hv,hmin⟩ := hK.exists_isMinOn h hg.continuousOn
    obtain ⟨E,hp,hE⟩ := he v.1 hv.1
    exact ⟨G v, mismatch_pos Φ n v.1 v.2.1 v.2.2 hadd hrev hp hE, fun z t w hw => show G v ≤ G (z,t,w) from hmin hw⟩
  · exact ⟨1,one_pos,fun _ _ _ hw => False.elim (h ⟨_, hw⟩)⟩

/-- Spatial and momentum constraints expressed in the product metric.
The test insertion flips momentum and preserves position. -/
theorem test_constraint {x y : Phase} {r : ℝ}
    (hx : dist x.1 y.1 ≤ r) (hp : ‖x.2+y.2‖ ≤ r) :
    dist x (flip y) ≤ r := by
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨hx, by simpa [flip,dist_eq_norm,sub_neg_eq_add] using hp⟩

theorem transfer_constraint {x y : Phase} {r : ℝ}
    (hx : dist x.1 y.1 ≤ r) (hp : ‖x.2-y.2‖ ≤ r) :
    dist x y ≤ r := by
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨hx, by simpa [dist_eq_norm] using hp⟩

/-- A sufficiently small uniform change of the flow on B allows
all three selected legs to use the same positive miss threshold.
No Lipschitz constant in the phase variables is used. -/
theorem one_leg_misses (Φ : Flow) (n : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E) :
    ∃ r : ℝ, 0 < r ∧ ∀ z t w, (z,t,w) ∈ trials Z B T →
      dist (w 0) z ≤ r → dist (w 4) z ≤ r →
      dist (w 1) (w 2) ≤ r → dist (w 3) (flip (w 5)) ≤ r →
      ∀ Ψ : Fin 3 → Flow,
      (∀ j u, |u| ≤ T → ∀ p ∈ B, dist (Φ u p) (Ψ j u p) ≤ r) →
      r < dist (Ψ 0 (-t 0) (w 0)) (w 1) ∨
      r < dist (Ψ 1 (t 1) (w 2)) (w 3) ∨
      r < dist (Ψ 2 (-t 2) (w 4)) (w 5) := by
  obtain ⟨δ,hd,hgap⟩ := uniform_gap Φ n hΦ hadd hrev (T:=T) hz hb he
  refine ⟨δ/11, by positivity, ?_⟩
  intro z t w hw h0 h4 h12 h35 Ψ hΨ
  by_contra! h
  have htime (i : Fin 3) : |t i| ≤ T := abs_le.mpr (hw.2.1 i (mem_univ _))
  have hbox (i : Fin 6) : w i ∈ B := hw.2.2 i (mem_univ _)
  have key (j : Fin 3) (u : ℝ) (hu : |u| ≤ T) (i k : Fin 6)
      (hs : dist (Ψ j u (w i)) (w k) ≤ δ/11) :
      dist (Φ u (w i)) (w k) ≤ δ/11 + δ/11 :=
    (dist_triangle _ _ _).trans (add_le_add (hΨ j u hu _ (hbox i)) hs)
  have ha := key 0 (-t 0) (by rw [abs_neg]; exact htime 0) 0 1 h.1
  have hb' := key 1 (t 1) (htime 1) 2 3 h.2.1
  have hc := key 2 (-t 2) (by rw [abs_neg]; exact htime 2) 4 5 h.2.2
  have hlow := hgap z t w hw
  unfold mismatch at hlow
  linarith only [hlow,ha,hb',hc,h0,h4,h12,h35,hd]

#print axioms mismatch_pos
#print axioms uniform_gap
#print axioms test_constraint
#print axioms transfer_constraint
#print axioms one_leg_misses
end Helmholtz.P1Path
end


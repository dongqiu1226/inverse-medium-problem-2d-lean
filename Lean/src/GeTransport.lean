import GeTrace

/-!
Appendix B.2, lines 2974–2987. Classification C.
A proof along the moving geodesic. For formal wave gradient w and
real momentum p the difference satisfies a homogeneous linear system.
Its constant Hessian coefficient is zero, so induction requires no
uniform bounds on angular derivatives as the endpoints merge.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev MatrixJet := Fin 2 → Vec

theorem dot_match {J : ℕ} {p q u v : Vec}
    (h : ∀ i, Match J (p i) (q i)) (h' : ∀ i, Match J (u i) (v i)) :
    Match J (dot p u) (dot q v) := ((h 0).mul (h' 0)).add ((h 1).mul (h' 1))

theorem dot_vanish {n : ℕ} {p q : Vec} (h : ∀ i, Vanish 1 (p i))
    (h' : ∀ i, Vanish n (q i)) : Vanish (n+1) (dot p q) := by
  rw [Nat.add_comm n 1]
  exact ((h 0).mul (h' 0)).add ((h 1).mul (h' 1))

theorem dot_replace_lower {n : ℕ} {H p w : Vec} (g : P)
    (hh : ∀ i, Vanish 1 (H i)) (hd : ∀ i, Vanish n (p i - w i)) :
    (g*dot H p).coeff n = (g*dot H w).coeff n := by
  have h := (dot_vanish hh (q := fun i => p i - w i) hd).mul_left g
  have he : g*dot H (fun i => p i-w i) = g*dot H p - g*dot H w := by
    unfold dot
    ring
  have hz := h n (by omega)
  rwa [he,coeff_sub,sub_eq_zero] at hz

theorem propagate {J : ℕ} {p w : ℝ → Vec} {g : ℝ → P} {H : ℝ → MatrixJet}
    (h₀ : ∀ l, Match J (w 0 l) (p 0 l))
    (hh : ∀ t ∈ interiorTime, ∀ l i, Vanish 1 (H t l i))
    (hp : ∀ l, Trace J (fun t => p t l) (fun t => g t * dot (H t l) (w t)))
    (hw : ∀ l, Trace J (fun t => w t l) (fun t => g t * dot (H t l) (p t))) :
    ∀ t ∈ seg, ∀ l, Match J (w t l) (p t l) := by
  suffices h : ∀ n ≤ J, ∀ t ∈ seg, ∀ l, (w t l).coeff n = (p t l).coeff n from
    fun t ht l n hn => h n hn t ht l
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn t ht l
    let f := fun s => (w s l - p s l).coeff n
    obtain ⟨hc,hd⟩ := (hw l).sub (hp l) n hn
    have he (s : ℝ) (hs : s ∈ interiorTime) : HasDerivAt f 0 s := by
      have hz (i : Fin 2) : Vanish n (p s i - w s i) := by
        intro j hj
        rw [coeff_sub,sub_eq_zero]
        exact (ih j hj (hj.le.trans hn) s (inside hs) i).symm
      have h₁ := hd s hs
      rw [coeff_sub,dot_replace_lower (g s) (hh s hs l) hz,sub_self] at h₁
      exact h₁
    have ht' : f t - f 0 = (t:ℂ)*0 := constant_derivative hc he ht
    unfold f at ht'
    rwa [coeff_sub,coeff_sub,h₀ l n hn,sub_self,sub_zero,mul_zero,sub_eq_zero] at ht'

theorem propagate_force {J : ℕ} {p w b : ℝ → Vec} {g : ℝ → P} {H : ℝ → MatrixJet}
    (h₀ : ∀ l, Match J (w 0 l) (p 0 l))
    (hh : ∀ t ∈ interiorTime, ∀ l i, Vanish 1 (H t l i))
    (hp : ∀ l, Trace J (fun t => p t l) (fun t => g t * b t l))
    (hw : ∀ l, Trace J (fun t => w t l) (fun t => g t * dot (H t l) (p t)))
    (hspace : ∀ t ∈ interiorTime, ∀ l, Match J (b t l) (dot (H t l) (w t))) :
    ∀ t ∈ seg, ∀ l, Match J (w t l) (p t l) := by
  refine propagate h₀ hh ?_ hw
  intro l
  exact (hp l).replace fun t ht => (Match.refl _ _).mul (hspace t ht l)

theorem phase_value {J : ℕ} {p w : ℝ → Vec} {g F : ℝ → P} {d : P}
    (he : ∀ t ∈ seg, ∀ l, Match J (w t l) (p t l))
    (hf : Trace J F (fun t => g t * dot (w t) (p t)))
    (hd : ∀ t ∈ interiorTime, Match J (g t * dot (p t) (p t)) d) :
    Match J (F 1 - F 0) d := by
  refine hf.increment ?_
  intro t ht
  have h₁ := dot_match (he t (inside ht)) (fun l => Match.refl J (p t l))
  exact ((Match.refl J (g t)).mul h₁).trans (hd t ht)

theorem phase_angle {J : ℕ} {p w T : ℝ → Vec} {g F : ℝ → P}
    (he : ∀ t ∈ seg, ∀ l, Match J (w t l) (p t l))
    (hf : Trace J F (fun t => g t * dot (T t) (p t)))
    (ha : ∀ t ∈ interiorTime, Match J (dot (T t) (w t)) 0) :
    Match J (F 1 - F 0) 0 := by
  refine hf.increment ?_
  intro t ht
  have h₁ := dot_match (fun l => Match.refl J (T t l)) (he t (inside ht))
  exact ((Match.refl J (g t)).mul (h₁.symm.trans (ha t ht))).trans
    (Match.of_eq (mul_zero _))

#print axioms dot_match
#print axioms dot_vanish
#print axioms dot_replace_lower
#print axioms propagate
#print axioms propagate_force
#print axioms phase_value
#print axioms phase_angle
end Helmholtz.Concentration.BTwo.Ge
end

import P1S5Mono

/-!
Class C. Lemma 5.9, source/main.tex 3072–3081.
The class of finite sums is closed under angular differentiation, with
the exact cost of two angular weight powers per derivative. The bound
applies across the zeros of the cosine.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Real Set
open scoped Topology
set_option maxHeartbeats 1650000

abbrev Shape := ℝ → Plane → ℝ → ℂ

inductive Grade (G : Plane → ℂ) (s : ℕ) : Shape → Prop
  | term {n d a b : ℕ} {v : Plane → Fin n → Plane} :
      n ≤ s → d ≤ s → a+b ≤ 1+2*s → (∀ z, ‖z‖ ≤ 1 → ∀ i, ‖v z i‖ ≤ 2) →
      Grade G s (fun h z => mono G h z (v z) d a b)
  | add {f g : Shape} : Grade G s f → Grade G s g →
      Grade G s (fun h z θ => f h z θ + g h z θ)
  | scale {f : Shape} (c : ℝ) : Grade G s f →
      Grade G s (fun h z θ => c • f h z θ)

variable {h θ B : ℝ} {z : Plane} {n a b d s D : ℕ} {G : Plane → ℂ}
    {v : Fin n → Plane} {f : Shape}

theorem mono_deriv (hG : ContDiff ℝ D G) (hR : Radius G D B) (hB : 0 ≤ B)
    (hh : h ∈ Ioc 0 1) (hd : 1+2*s+2 ≤ D) (hn : n ≤ s)
    (hs : d ≤ s) (he : a+b ≤ 1+2*s) (hv : ∀ i, ‖v i‖ ≤ 2)
    (z : Plane) (θ : ℝ) :
    HasDerivAt (mono G h z v d a b)
      (mono G h z (Fin.cons (along z) v) (d+1) (a+2) b θ +
        ((a:ℝ) • mono G h z v d a (b+1) θ + (b:ℝ) • mono G h z v d (a+2) (b-1) θ)) θ := by
  by_cases hc : cos θ = 0
  · have hp := hh.1
    have hc' : 0 ≤ B*2^n*h⁻¹^s := by positivity
    have hq := vertical_deriv (f:=mono G h z v d a b) hc hc' (fun t =>
      (mono_bound hR hh (by omega) hs he hv z t).trans
        (mul_le_mul_of_nonneg_left (pole_bound hh hd z t) hc'))
    simpa only [mono,hc,if_true,smul_zero,add_zero] using hq
  have hg := (radial_deriv hc h d a b).smul
    (along_test hG (by omega) (graph_path hh.1 z hc) v)
  have hu := hg.congr_of_eventuallyEq (f₁:=mono G h z v d a b) (by
    filter_upwards [continuous_cos.continuousAt.eventually_ne hc] with u hu
    exact if_neg hu)
  simp only [mono,if_neg hc,smul_smul,radial_shift,add_smul,← mul_smul] at hu ⊢
  exact hu

theorem Grade.bound (hf : Grade G s f) (hR : Radius G D B) (hB : 0 ≤ B)
    (hs : s ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ,
      ‖f h z θ‖ ≤ C*h⁻¹^s*decay s D h z θ := by
  induction hf with
  | @term n d a b v hn hd he hv =>
    exact ⟨B*2^n,by positivity,fun h hh z hz θ =>
      mono_bound hR hh (hn.trans hs) hd he (hv z hz) z θ⟩
  | add _ _ ih jh =>
    obtain ⟨C,hC,hf⟩ := ih
    obtain ⟨E,hE,hg⟩ := jh
    refine ⟨C+E,by positivity,?_⟩
    intro h hh z hz θ
    rw [add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf h hh z hz θ) (hg h hh z hz θ))
  | scale c _ ih =>
    obtain ⟨C,hC,hf⟩ := ih
    refine ⟨‖c‖*C,by positivity,?_⟩
    intro h hh z hz θ
    rw [norm_smul,mul_assoc (‖c‖) C,mul_assoc (‖c‖)]
    exact mul_le_mul_of_nonneg_left (hf h hh z hz θ) (norm_nonneg _)

theorem Grade.next (hf : Grade G s f) (hG : ContDiff ℝ D G)
    (hR : Radius G D B) (hB : 0 ≤ B) (hs : 1+2*s+2 ≤ D) :
    ∃ g : Shape, Grade G (s+1) g ∧
      ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ ≤ 1 → ∀ θ, HasDerivAt (f h z) (g h z θ) θ := by
  induction hf with
  | @term n d a b v hn hd he hv =>
    refine ⟨_,Grade.add (Grade.term (v:=fun z => Fin.cons (along z) (v z))
      (n:=n+1) (d:=d+1) (a:=a+2) (b:=b) (by omega) (by omega) (by omega)
      (fun z hz => cons_bound (along_norm hz) (hv z hz)))
      (Grade.add (Grade.scale a (Grade.term (v:=v) (d:=d) (a:=a) (b:=b+1)
        (by omega) (by omega) (by omega) hv))
      (Grade.scale b (Grade.term (v:=v) (d:=d) (a:=a+2) (b:=b-1)
        (by omega) (by omega) (by omega) hv))),?_⟩
    exact fun h hh z hz θ => mono_deriv hG hR hB hh hs hn hd he (hv z hz) z θ
  | add _ _ ih jh =>
    obtain ⟨f',hf',hf⟩ := ih
    obtain ⟨g',hg',hg⟩ := jh
    exact ⟨_,hf'.add hg',fun h hh z hz θ => (hf h hh z hz θ).add (hg h hh z hz θ)⟩
  | scale c _ ih =>
    obtain ⟨f',hf',hf⟩ := ih
    exact ⟨_,hf'.scale c,fun h hh z hz θ => (hf h hh z hz θ).const_smul c⟩

#print axioms mono_deriv
#print axioms Grade.bound
#print axioms Grade.next
end Helmholtz.P1S5Cone
end

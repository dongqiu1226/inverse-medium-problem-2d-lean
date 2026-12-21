import Helmholtz.P1S5Band

/-!
Class C. Lemma 5.9, source/main.tex 3050–3067, 3131–3157.
View the two spectral algebras on the real angular parameter and prove
that a function in both must be identically zero.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1250000

def Signed (σ : Bool) (f : ℝ → ℂ) := ∃ u : Wave, Band σ u ∧ asReal u = f

variable {σ : Bool} {f g : ℝ → ℂ}

theorem asReal_inj {u v : Wave} (he : asReal u = asReal v) : u = v := by
  ext x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrFun he t

theorem Signed.zero (σ : Bool) : Signed σ (fun _ => 0) := ⟨0,Band.zero,rfl⟩

theorem Signed.projected (σ : Bool) (f : Wave) : Signed σ (asReal (project σ f)) :=
  ⟨_,band_project _ _,rfl⟩

theorem Signed.add (hf : Signed σ f) (hg : Signed σ g) :
    Signed σ (fun t => f t+g t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  exact ⟨_,hu.add hv,rfl⟩

theorem Signed.neg (hf : Signed σ f) : Signed σ (fun t => -f t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨-u,by simpa using hu.scale (-1),rfl⟩

theorem Signed.sub (hf : Signed σ f) (hg : Signed σ g) :
    Signed σ (fun t => f t-g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Signed.mul (hf : Signed σ f) (hg : Signed σ g) :
    Signed σ (fun t => f t*g t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  exact ⟨_,hu.mul hv,rfl⟩

theorem Signed.reflect (hf : Signed σ f) :
    Signed (!σ) (fun t => conj (f t)) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,hu.reflect,rfl⟩

theorem Signed.scale (hf : Signed σ f) (c : ℂ) :
    Signed σ (fun t => c*f t) := by
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,hu.scale c,rfl⟩

theorem Signed.unique (hf : Signed true f) (hg : Signed false f) :
    ∀ θ, f θ = 0 := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,he⟩ := hg
  have he' := asReal_inj he
  subst v
  have hz : u = 0 := by
    apply wave_zero
    intro l
    by_cases hl : l ≤ 0
    · exact hu.vanish (by rw [range_pos]; omega)
    exact hv.vanish (by rw [range_neg]; omega)
  rw [hz]
  exact fun _ => rfl

#print axioms asReal_inj
#print axioms Signed.zero
#print axioms Signed.projected
#print axioms Signed.add
#print axioms Signed.neg
#print axioms Signed.sub
#print axioms Signed.mul
#print axioms Signed.reflect
#print axioms Signed.scale
#print axioms Signed.unique
end Helmholtz.P1S5Angular
end

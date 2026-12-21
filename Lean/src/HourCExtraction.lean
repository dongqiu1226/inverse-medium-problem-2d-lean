import HourCFullSymbol

/-!
Read a left symbol from its responses to exponentials. The symbol is
uniquely determined by the operator, even if several expressions in
the recursive table happen to give the same disk operator. Thus the
solver really is a function of its mode and right-hand-side operator.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

variable {J l : ℕ} {M : Model ℂ} {T : Operators J Directions X}

def probeInput (s : ℝ) (ζ : ℂ) : X := embed area (probe 1 s ζ)

def Reads (w : Window J) (T : P1Off.Op X) (f : Full) :=
  ∀ ζ : ℂ, ∃ g : CompactTest, insertTest g = T (probeInput w.k⁻¹ ζ) ∧
    ∀ z, g.val z = carrier w.k⁻¹ z ζ * f (baseAt z ζ.re,ζ.im)

theorem reads_unique {w : Window J} {U : P1Off.Op X} {f g : Full}
    (hf : Reads w U f) (hg : Reads w U g) : f = g := by
  funext p
  let z := position p.1
  let ζ := (p.1 2:ℂ)+(p.2:ℂ)*Complex.I
  obtain ⟨a,ha,h₁⟩ := hf ζ
  obtain ⟨b,hb,h₂⟩ := hg ζ
  have he : a = b := inject_test (ha.trans hb.symm)
  have h : carrier w.k⁻¹ z ζ * f (baseAt z ζ.re,ζ.im) =
      carrier w.k⁻¹ z ζ * g (baseAt z ζ.re,ζ.im) := by rw [← h₁,← h₂,he]
  have eq := mul_left_cancel₀ (show carrier w.k⁻¹ z ζ ≠ 0 from Complex.exp_ne_zero _) h
  rw [show ζ.re = p.1 2 by simp [ζ],show ζ.im = p.2 by simp [ζ],show z = position p.1 by rfl,
    base_position] at eq
  exact eq

def extract (M : Model ℂ) (c : ℝ) (w : Window J) (U : P1Off.Op X) : Symbols M c :=
  if h : ∃ f : Full, Lives (tsupport M.χ) f ∧ Reads w U f then
    clipped c (isClosed_tsupport _) (Classical.choose h) (Classical.choose_spec h).1
  else 0

theorem extract_eq (c : ℝ) {w : Window J} {U : P1Off.Op X} {f : Full}
    (hf : Lives (tsupport M.χ) f) (h : Reads w U f) :
    extract M c w U = clipped c (isClosed_tsupport _) f hf := by
  have hx : ∃ g : Full, Lives (tsupport M.χ) g ∧ Reads w U g := ⟨f,hf,h⟩
  rw [extract,dif_pos hx]
  have he := reads_unique (Classical.choose_spec hx).2 h
  subst f
  rfl

theorem extract_zero (M : Model ℂ) (c : ℝ) (w : Window J) : extract M c w 0 = 0 := by
  have h : Reads w 0 0 := by
    intro ζ
    exact ⟨nilTest,insert_nil,fun z => by simp [nilTest]⟩
  have hz : Lives (tsupport M.χ) 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  rw [extract_eq c hz h]
  apply value_ext
  intro z ζ hζ
  rw [clipped_value _ _ _ _ hζ,value_zero]
  rfl

/-- Ordinary smooth order-zero symbols have finite seminorms at
each individual parameter, including a parameter below the asymptotic
threshold for a given jet. These constants need not be uniform. -/
def FixedSize (f : Full) :=
  ∀ (α : Word) (j : ℕ), ∃ C : ℝ, ∀ (x : Base) (η : ℝ),
    ‖iteratedDeriv j (fun y => mixed f α (x,y)) η‖ ≤ C

/-- For a family, the additional estimates in FullSize keep one
common growth order for every fixed derivative as the window grows. -/
def OrderZero (M : Model ℂ) (l : ℕ) (T : Operators J Directions X) :=
  (∀ w, ∃ L : DiskOp, (L.restrictScalars ℝ).toLinearMap = T w) ∧
  ∃ f : Window J → Full, (∀ w, Lives (tsupport M.χ) (f w)) ∧
    (∀ w, Reads w (T w) (f w)) ∧ FullSize l f ∧ ∀ w, FixedSize (f w)

theorem OrderZero.extraction (h : OrderZero M l T) (c : ℝ) :
    Size (diskJets M c) l 0 (fun w => extract M c w (T w)) := by
  obtain ⟨_,f,hf,hr,hs,_⟩ := h
  have he : (fun w => extract M c w (T w)) =
      (fun w => clipped c (isClosed_tsupport M.χ) (f w) (hf w)) :=
    funext (fun w => extract_eq c (hf w) (hr w))
  rw [he]
  exact restrict_size _ _ hf hs

theorem OrderZero.matches (h : OrderZero M l T) (c : ℝ) (w : Window J) :
    ∃ f : Full, Reads w (T w) f ∧ ∀ z ζ : ℂ, ζ.im ∈ zone c 3 →
        RealWindow.Symbol.value (extract M c w (T w)) z ζ = f (baseAt z ζ.re,ζ.im) := by
  obtain ⟨_,f,hf,hr,_⟩ := h
  refine ⟨f w,hr w,?_⟩
  intro z ζ hζ
  rw [extract_eq c (hf w) (hr w)]
  exact clipped_value _ _ _ _ hζ

#print axioms reads_unique
#print axioms extract_zero
#print axioms OrderZero.extraction
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end

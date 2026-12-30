import Upq.ShapeBounds
import Upq.Units

/-! # Tensor product multiplicities for the compact pair

Use the standard algebraic compact types of the Classical FPP project.
The multiplicity is the dimension of a space of comodule morphisms. -/

noncomputable section
open ClassicalFPP
open scoped TensorProduct
namespace Upq

variable {p q : ℕ}

def translate (a b : ℤ) (μ : Dominant p q) : Dominant p q :=
  ⟨⟨fun i ↦ μ.val.top i + a, fun j ↦ μ.val.bottom j + b⟩, by
    obtain ⟨hu,hd,iu,id⟩ := μ.property
    refine ⟨fun _ _ h ↦ add_le_add (hu h) le_rfl,
      fun _ _ h ↦ add_le_add (hd h) le_rfl, ?_, ?_⟩
    · intro i
      obtain ⟨n,h⟩ := iu i
      exact ⟨n+a,by simp [h]⟩
    · intro i
      obtain ⟨n,h⟩ := id i
      exact ⟨n+b,by simp [h]⟩⟩

theorem translate_entry (a b : ℤ) (μ : Dominant p q) (i) :
    entry (translate a b μ).val i = entry μ.val i + entry (vacuum p q a b) i := by
  cases i <;> rfl

def UnitaryPair.tensorMultiplicity (G : UnitaryPair p q) (α β γ : Dominant p q) : ℕ :=
  letI := (G.rep α).action
  letI := (G.rep β).action
  letI := (G.rep γ).action
  letI := TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] G.A₀)
    (Fin (G.rep α).dim → ℂ) (Fin (G.rep β).dim → ℂ)
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀)
    (Fin (G.rep γ).dim → ℂ)
    ((Fin (G.rep α).dim → ℂ) ⊗[ℂ] (Fin (G.rep β).dim → ℂ)))

/-- Finite complete reducibility and the multiplicity-one Cartan summand
for a tensor product of two irreducible compact types. -/
axiom External.cartanProduct (G : UnitaryPair p q) (α β : Dominant p q) :
    {γ | 0 < G.tensorMultiplicity α β γ}.Finite ∧
    ∀ γ : Dominant p q, (∀ i, entry γ.val i = entry α.val i + entry β.val i) →
      G.tensorMultiplicity α β γ = 1

/-- The two extremal Weyl inequalities for Littlewood–Richardson
coefficients, applied within each row. Equivalently these follow by
restricting the tensor product to the highest line of either factor
and using the weight polytope of the other factor. -/
axiom External.tensorWeyl (G : UnitaryPair p q) (α β γ : Dominant p q)
    (h : 0 < G.tensorMultiplicity α β γ) (i : Index p q) (x y : ℝ) :
    ((∀ j, sign i = sign j → entry β.val j ≤ x) → entry γ.val i ≤ entry α.val i + x) ∧
    ((∀ j, sign i = sign j → y ≤ entry α.val j) → y + entry β.val i ≤ entry γ.val i)

namespace Shape
variable (Q : Shape p q) (G : UnitaryPair p q) (a b : ℤ)

/-- The multiplicity in the compact representation (9). -/
def multiplicity (μ : Dominant p q) := G.tensorMultiplicity (translate a b Q.pos) Q.neg μ

theorem finite : {μ | 0 < Q.multiplicity G a b μ}.Finite :=
  (External.cartanProduct G (translate a b Q.pos) Q.neg).1

theorem cartan (μ : Dominant p q) : (ofWeight a b μ).multiplicity G a b μ = 1 := by
  apply (External.cartanProduct G _ _).2
  intro i
  rw [translate_entry, ofWeight_pos, ofWeight_neg]
  linarith [max_add_min (entry μ.val i - entry (vacuum p q a b) i) 0]

theorem same_vacuum {i j : Index p q} (h : sign i = sign j) :
    entry (vacuum p q a b) i = entry (vacuum p q a b) j := by
  cases i <;> cases j <;> first | rfl | norm_num [sign] at h

theorem inside_of_mult {μ : Dominant p q} (h : 0 < Q.multiplicity G a b μ) :
    (ofWeight a b μ).Inside Q := by
  let c := entry (vacuum p q a b)
  have hw (i : Index p q) := External.tensorWeyl G (translate a b Q.pos) Q.neg μ h i 0 (c i)
  constructor
  · intro i
    rw [ofWeight_pos]
    have ht := (hw i).1 (fun j _ ↦ Q.hn j)
    rw [translate_entry] at ht
    exact max_le (by linarith) (Q.hp i)
  · intro i
    rw [ofWeight_neg]
    have ht := (hw i).2 (fun j hij ↦ by
      rw [translate_entry, ← same_vacuum a b hij]
      exact le_add_of_nonneg_left (Q.hp _))
    unfold c at ht
    exact le_min (by linarith) (Q.hn i)

end Shape
end Upq

import Upq.InsertedForm
import Upq.PositiveSection

/-! # The two nonnegative forms on the symmetric weight space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
def symmetricForm (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) :=
  Hermitian.compress (L.symWeight d A.γ) (A.H (L.power d) * A.fused L a 1 d)

variable (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem fused_onto (h : ∀ i, A.upperEnd i ≤ a) {x : (L.power d).V}
    (hx : x ∈ L.symWeight d A.γ) :
    ∃ y ∈ L.symWeight d A.γ, A.fused L (a+1:ℤ) 1 d y = x := by
  have hu (i) : (A.upperEnd i:ℝ) < ↑(a+1:ℤ) := by
    exact_mod_cast (show A.upperEnd i < a+1 from (h i).trans_lt (by omega))
  have hv (i) : (A.lowerEnd i:ℝ) < ↑(a+1:ℤ) :=
    lt_of_le_of_lt (by exact_mod_cast (A.row i).valid) (hu i)
  obtain ⟨u,hu',he⟩ := LinearExchange.preimage (lower_exchange ha) hl hu hx
  obtain ⟨v,hv',he'⟩ := LinearExchange.preimage (upper_exchange ha) hl hv hu'
  exact ⟨v,hv',by rw [fused_factors ha hl hv'.1,he',he]⟩

variable (hp : Opposition.positive D)
include hp

theorem symmetric_pos (hb : Opposition.polynomial D a) (d : ℕ) :
    (A.symmetricForm L a d).IsPositive := by
  refine ⟨?_,?_⟩
  · intro x y
    rw [symmetricForm,Hermitian.compress_form,Hermitian.compress,comp_apply,adjoint_inner_right]
    exact fused_hermitian ha hl hp hb (Or.inl rfl) x.property.1 y.property.1
      x.property.2 y.property.2
  · intro x
    rw [symmetricForm,Hermitian.compress_form]
    exact lemma74 ha hl hp hb (Or.inl rfl) x.property.1 x.property.2

theorem symmetric_radical (h : ∀ i, A.upperEnd i ≤ a)
    (hb : Opposition.polynomial D (a+1)) (x : L.symWeight d A.γ)
    (hx : A.symmetricForm L (a+1) d x = 0) : A.H (L.power d) x.val = 0 := by
  obtain ⟨y,hy,he⟩ := fused_onto ha hl h (sym_H hl x.property)
  let y' : L.symWeight d A.γ := ⟨y,hy⟩
  have hz := (symmetric_pos ha hl hp hb d).1 y' x
  rw [hx,inner_zero_right,symmetricForm,Hermitian.compress_form,Module.End.mul_apply] at hz
  change ⟪A.H _ (A.fused _ _ _ _ y),x.val⟫_ℂ = 0 at hz
  rw [he,hermitian ha (hl.power d) (A.H_weight (hl.power _) x.property.1) x.property.1] at hz
  exact inner_self_eq_zero.mp hz

end Order
end Upq.Angular

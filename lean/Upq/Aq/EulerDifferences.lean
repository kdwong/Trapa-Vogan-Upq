import Upq.Aq.EulerSum
import Upq.Aq.RegularSpan

/-! # Uniqueness of the additive extension from simple Levi characters -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type} {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

section
variable {U : Type*} {V : Type*} [AddCommGroup U] [AddCommGroup V]
  (R : U → V → Prop) (E : U →+ V)
  (add : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b))
  (nonempty : ∃ x a, R x a)

/-- The subgroup of formal differences on which the two evaluations agree. -/
private def differences (plus : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b))
    (ne : ∃ x a, R x a) : AddSubgroup U where
  carrier := {x | ∃ y b, R y b ∧ R (x+y) (E x + b)}
  zero_mem' := by
    obtain ⟨y,b,h⟩ := ne
    exact ⟨y,b,h,by simpa using h⟩
  add_mem' := by
    rintro x z ⟨y,b,h,k⟩ ⟨w,d,r,t⟩
    refine ⟨y+w,b+d,plus h r,?_⟩
    rw [map_add,add_add_add_comm x z y w,add_add_add_comm (E x) (E z) b d]
    exact plus k t
  neg_mem' := by
    rintro x ⟨y,b,h,k⟩
    exact ⟨x+y,E x+b,k,by simpa using h⟩

include add nonempty in
private theorem agrees [IsAddTorsionFree V]
    (det : ∀ {x a b}, R x a → R x b → a = b)
    {x a} (hx : R x a) {n : ℕ} (hn : 0 < n)
    (h : n • x ∈ differences R E add nonempty) : a = E x := by
  obtain ⟨y,b,hy,he⟩ := h
  have hi (m : ℕ) : R (m • x + y) (m • a + b) := by
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [succ_nsmul',succ_nsmul',add_assoc,add_assoc]
      exact add hx ih
  have ht := add_right_cancel (det (hi n) he)
  rw [map_nsmul] at ht
  exact nsmul_right_injective hn.ne' ht

end

variable [Fintype α] [DecidableEq α] (P : Parabolic G I) (e : α ≃ Fin (p+q)) {c r : α → ℤ}

def Evaluates (c r : α → ℤ) (F : RingOf α) (A : Virtual G) : Prop :=
  ∃ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V ∧
    shiftedCharacter P e c r Z = F ∧ HasEuler P Z A

theorem Evaluates.add {F H : RingOf α} {A B : Virtual G}
    (h : Evaluates P e c r F A) (k : Evaluates P e c r H B) :
    Evaluates P e c r (F+H) (A+B) := by
  obtain ⟨X,hX,rfl,h⟩ := h
  obtain ⟨Y,hY,rfl,k⟩ := k
  exact ⟨_,finite_sum P X Y hX hY,by
    rw [shiftedCharacter,inducing_sum P X Y e hX hY,add_mul]; rfl,euler_sum P X Y h k⟩

/-- An additive induction operation determined by the inducing character
is determined already by its values on the regular Weyl numerators. -/
theorem evaluate_regular (he : ∀ i, ((P.layout.block (e i)).val : ℤ) = c i)
    (hr : chamber c r r) (E : RingOf α →+ Virtual G)
    (det : ∀ {F A B}, Evaluates P e c r F A → Evaluates P e c r F B → A = B)
    (basis : ∀ x, chamber c r x → Evaluates P e c r (numerator c x) (E (numerator c x)))
    {Z : Representations.{0} P.pair} (hz : FiniteDimensional ℂ Z.V)
    {A : Virtual G} (ha : HasEuler P Z A) :
    A = E (shiftedCharacter P e c r Z) := by
  let F := shiftedCharacter P e c r Z
  let R := Evaluates P e c r
  have h : R F A := ⟨Z,hz,rfl,ha⟩
  have plus : ∀ {x y a b}, R x a → R y b → R (x+y) (a+b) := fun h k ↦ Evaluates.add P e h k
  have ne : ∃ x a, R x a := ⟨F,A,h⟩
  let S := differences R E plus ne
  have hs (x) (hx : chamber c r x) : numerator c x ∈ S :=
    ⟨F,A,h,plus (basis x hx) h⟩
  obtain ⟨n,hn,hm⟩ := regular_span c hr S hs F (normalized_alternating c P e r he Z hz)
  exact agrees R E plus ne det h hn hm

end Upq.Aq.Pf.WeylTensor
end

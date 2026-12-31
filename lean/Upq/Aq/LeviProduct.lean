import Upq.Aq.LeviWeight
import Upq.Aq.DetShift

/-! # The finite-dimensional inducing module for every regular integral Levi row -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {α : Type} (e : α ≃ Fin (p+q)) {r x : α → ℤ}

def detRadical : PairCharacter P.pair :=
  SectionFour.restrictPairCharacterLie P.N.determinant P.into ⟨P.into_inclusion,P.into_adjoint⟩

theorem trivial_factor (r : α → ℤ) :
    ∃ X : Representations.{0} P.pair, FiniteDimensional ℂ X.V ∧ (∀ i, units P X i = 0) ∧
      TopCoefficient P e r 0 X ∧ IsCharacter (diagonal P e X) 1 := by
  let Y := (detRadical P).line
  have : FiniteDimensional ℂ Y.V := inferInstanceAs (FiniteDimensional ℂ ℂ)
  let χ := DetPower.character Y 0
  let X := χ.line
  have hz (x) : X.action x = 0 := by
    apply LinearMap.ext
    intro v
    rw [show X.action x v = χ.differential x • v from χ.line_action x v,DetPower.differential,
      Int.cast_zero,zero_mul,zero_smul,LinearMap.zero_apply]
  refine ⟨X,inferInstanceAs (FiniteDimensional ℂ ℂ),fun _ ↦ hz _,?_,?_⟩
  · refine ⟨(1:ℂ),LinearMap.id,⟨rfl,?_⟩,?_,?_⟩
    · intro A _ w
      change Module.End ℂ ℂ at A
      change ℂ at w
      have he := map_smul A (w:ℂ) (1:ℂ)
      change A ((w:ℂ) * 1) = (w:ℂ) * A (1:ℂ) at he
      rw [mul_one,mul_comm] at he
      exact he
    · intro i j _ w
      rw [units,hz,LinearMap.zero_apply]
      rfl
    intro i w
    rw [units,hz,LinearMap.zero_apply,Pi.zero_apply,Int.cast_zero,zero_mul]
    rfl
  have hc := character_of_eigenbasis (A := diagonal P e X) (Module.Basis.singleton Unit ℂ)
    (fun _ ↦ (0 : α → ℤ)) (by
      intro i j
      rw [diagonal,hz,LinearMap.zero_apply,Pi.zero_apply,Int.cast_zero,zero_smul])
  rw [Fintype.sum_unique] at hc
  exact hc

variable [Fintype α] [DecidableEq α]
local notation "b" => blockAt P e
local notation "c" => labels (blockAt P e)
local notation "δ" => chamberShift (labels (blockAt P e)) r

def partialWeight (r x : α → ℤ) (S : Finset (Fin I.length)) (i : α) :=
  if blockAt P e i ∈ S then x i - chamberShift (labels (blockAt P e)) r i else 0

/-- Successively replace the shifted denominators on the selected blocks. -/
theorem finite_levi (hr : chamber c r r) (hx : chamber c r x)
    (S : Finset (Fin I.length)) :
    ∃ (X : Representations.{0} P.pair) (F : RingOf α), FiniteDimensional ℂ X.V ∧
      (∀ i j, P.layout.block i ∉ S → units P X (i,j) = 0) ∧
      TopCoefficient P e r (partialWeight P e r x S) X ∧ IsCharacter (diagonal P e X) F ∧
      F * numerator c δ = numerator c (δ + partialWeight P e r x S) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨X,hf,hz,ht,hd⟩ := trivial_factor P e r
    have h : partialWeight P e r x ∅ = 0 := by ext; simp [partialWeight]
    rw [h,add_zero]
    exact ⟨X,1,hf,fun _ _ _ ↦ hz _,ht,hd,one_mul _⟩
  | @insert k S hS ih =>
    obtain ⟨X,F,hX,hz,ht,hd,he⟩ := ih
    obtain ⟨n,s,hs⟩ := sorted_slots hr k
    let μ := fun i ↦ x (s i) - δ (s i)
    let u := partialWeight P e r x S
    obtain ⟨Y,H,hY,ho,hy,hc,hf⟩ := Block.single P e (x := δ + u) s hs (dominant s hs hx)
    have hh : partialWeight P e r x (insert k S) = u + insertWeight s μ := by
      funext i
      by_cases hk : b i = k
      · rw [Pi.add_apply,insertWeight,dif_pos hk]
        simp [μ,u,partialWeight,hk,hS]
      simp [insertWeight,u,partialWeight,hk]
    rw [hh]
    refine ⟨times P X Y,F*H,inferInstanceAs (FiniteDimensional ℂ (X.V ⊗[ℂ] Y.V)),?_,
      ht.tensor hy ?_,times_character P e hd hc,?_⟩
    · intro i j h
      rw [mem_insert,not_or] at h
      exact times_zero P (hz i j h.2) (ho i j h.1)
    · rintro ⟨i,j⟩
      by_cases h : P.layout.block i = k
      · exact Or.inl (hz i j (h.symm ▸ hS))
      exact Or.inr (ho i j h)
    rw [mul_comm F H,mul_assoc,he,← add_assoc]
    apply hf (preceding b k + n - 1)
    intro i
    rw [Pi.add_apply,shift_at s hs]
    have hu : u (s i) = 0 := if_neg (by rw [(s i).property]; exact hS)
    rw [hu,add_zero]

end Upq.Aq.Pf.WeylTensor
end

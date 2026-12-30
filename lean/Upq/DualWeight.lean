import Upq.CompactRoots

/-! # Negating and reversing a compact highest weight -/

noncomputable section
namespace Upq.Angular
open LinearMap
open scoped InnerProductSpace
variable {n : ℕ}

def opposite (γ : Weight n) : Weight n := fun i ↦ -γ i.rev

@[simp] theorem opposite_opposite (γ : Weight n) : opposite (opposite γ) = γ := by
  funext i
  simp [opposite]

theorem opposite_antitone {γ : Weight n} (h : Antitone γ) : Antitone (opposite γ) :=
  fun _ _ hij ↦ neg_le_neg (h (Fin.rev_le_rev.mpr hij))

theorem First.opposite {γ δ : Weight n} (h : First γ δ) :
    First (opposite γ) (opposite δ) := by
  obtain ⟨hd,i,j,hij,rfl⟩ := h
  refine ⟨opposite_antitone hd,j.rev,i.rev,Fin.rev_lt_rev.mpr hij,?_⟩
  funext k
  have hi : k.rev = i ↔ k = i.rev := Fin.rev_involutive.eq_iff
  have hj : k.rev = j ↔ k = j.rev := Fin.rev_involutive.eq_iff
  simp only [Angular.opposite,Pi.sub_apply,Pi.add_apply,box,hi,hj]
  omega

namespace Space
variable (L : Space n)

abbrev reflected : Space n where
  V := L.V
  E i j := -L.E j.rev i.rev

@[simp] theorem reflected_apply (i j : Fin n) (x : L.V) :
    L.reflected.E i j x = -L.E j.rev i.rev x := rfl

theorem reflected_weight {γ : Weight n} {x : L.V} (hx : x ∈ L.weight γ) :
    x ∈ L.reflected.weight (opposite γ) := by
  intro i
  rw [reflected_apply,hx,opposite,Int.cast_neg,neg_smul]

variable {L}

theorem Rational.reflect (h : L.Rational) : L.reflected.Rational := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l x
    simp only [reflected,LinearMap.neg_apply,map_neg,neg_neg]
    rw [h.bracket]
    simp only [Fin.rev_involutive.injective.eq_iff]
    split_ifs <;> simp
    abel
  · intro i j x y
    rw [reflected_apply,reflected_apply,inner_neg_left,inner_neg_right,h.hermitian]
  · intro x
    refine Submodule.span_mono ?_ (h.integral x)
    rintro v ⟨γ,hγ⟩
    exact ⟨opposite γ,L.reflected_weight hγ⟩

theorem Simple.reflect {δ : Weight n} (h : L.Simple δ) : L.reflected.Simple (opposite δ) := by
  refine ⟨h.rational.reflect,opposite_antitone h.dominant,?_,?_⟩
  · intro S hs h0
    apply h.irreducible S _ h0
    intro i j x hx
    simpa using S.neg_mem (hs j.rev i.rev x hx)
  · obtain ⟨x,hx,h0,hk⟩ := h.highest
    refine ⟨x,L.reflected_weight hx,h0,?_⟩
    intro i j hij
    rw [reflected_apply,hk _ _ (Fin.rev_lt_rev.mpr hij),neg_zero]

end Space
end Upq.Angular

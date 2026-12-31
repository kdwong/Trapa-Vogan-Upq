import Upq.CompactTheory
import Mathlib.Algebra.Lie.Sl2

/-! # Dominance for a locally finite compact differential

This is the rank-one argument of Tau Ceti, GeneralLinear/Existence,
applied on a finite invariant subspace containing the primitive vector.
-/

noncomputable section
namespace Upq.Compact
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Action p q V}

theorem Rational.primitive_le (h : Rational E) {x : V} (hx : x ≠ 0)
    {i j : Index p q} (hij : sign i = sign j) (hne : i ≠ j)
    {a b : ℝ} (hi : E i i x = (a : ℂ) • x) (hj : E j j x = (b : ℂ) • x)
    (hk : E i j x = 0) : b ≤ a := by
  obtain ⟨U,hu,hs,hf⟩ := h.finite x
  let D (i j : Index p q) (e : sign i = sign j) := (E i j).restrict (hs i j e)
  let H := D i i rfl - D j j rfl
  let A := D i j hij
  let B := D j i hij.symm
  let v : U := ⟨x,hu⟩
  have hv : v ≠ 0 := fun e ↦ hx (congrArg Subtype.val e)
  have he : H v = ((a : ℂ) - b) • v := by
    apply Subtype.ext
    change E i i x - E j j x = ((a : ℂ) - b) • x
    rw [hi,hj,sub_smul]
  by_contra! hlt
  have ht : IsSl2Triple H A B := by
    constructor
    · intro h₀
      rw [h₀,LinearMap.zero_apply] at he
      have e := sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right hv)
      exact hlt.ne (Complex.ofReal_injective e)
    · apply LinearMap.ext
      intro y
      apply Subtype.ext
      change E i j (E j i y) - E j i (E i j y) = E i i y - E j j y
      rw [h.bracket _ _ _ _ hij hij.symm]; simp
    · rw [two_smul]
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      change E i i (E i j y) - E j j (E i j y) - E i j (E i i y - E j j y) = E i j y + E i j y
      rw [map_sub,sub_sub_sub_comm,h.bracket _ _ _ _ rfl hij,h.bracket _ _ _ _ rfl hij]
      simp [hne,hne.symm]
    · rw [two_smul]
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      change E i i (E j i y) - E j j (E j i y) - E j i (E i i y - E j j y) = -(E j i y + E j i y)
      rw [map_sub,sub_sub_sub_comm,h.bracket _ _ _ _ rfl hij.symm,h.bracket _ _ _ _ rfl hij.symm]
      simp [hne,hne.symm]
      abel
  have hp : ht.HasPrimitiveVectorWith v ((a : ℂ) - b) := ⟨hv,he,Subtype.ext hk⟩
  obtain ⟨r,hr⟩ := hp.exists_nat
  have heq : a - b = (r : ℝ) := by exact_mod_cast hr
  linarith [Nat.cast_nonneg (α := ℝ) r]

end Upq.Compact

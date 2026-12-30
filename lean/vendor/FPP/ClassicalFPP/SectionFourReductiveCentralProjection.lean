import ClassicalFPP.ParabolicCentralProjection

noncomputable section

namespace ClassicalFPP.SectionFour

section Algebra

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  (j : B →ₐ[ℂ] A) (p : A →ₗ[ℂ] B) (hp : p 1 = 1)
  (hl : ∀ b a, p (j b * a) = b * p a)
  (hr : ∀ b a, p (a * j b) = p a * b)
  (I : Submodule ℂ A) (hI : ∀ a ∈ I, ∀ b : A, a * b ∈ I)
  (hzero : ∀ a ∈ I, p a = 0)
  (hcong : ∀ z : Subalgebra.center ℂ A, z.val - j (p z.val) ∈ I)

/-- An equivariant linear retraction whose central representatives agree
modulo a right ideal induces an algebra homomorphism on the full centre.
Neither algebra is assumed semisimple. -/
def centralProjectionOfRightIdeal : Subalgebra.center ℂ A →ₐ[ℂ] Subalgebra.center ℂ B where
  toFun z := ⟨p z.val, by
    rw [Subalgebra.mem_center_iff]
    intro b
    calc
      b * p z.val = p (j b * z.val) := (hl b z.val).symm
      _ = p (z.val * j b) := congrArg p (Subalgebra.mem_center_iff.mp z.property (j b))
      _ = p z.val * b := hr b z.val⟩
  map_one' := Subtype.ext hp
  map_zero' := Subtype.ext (map_zero p)
  map_add' z w := Subtype.ext (map_add p z.val w.val)
  map_mul' z w := Subtype.ext (by
    have h := hzero _ (hI _ (hcong z) w.val)
    rw [sub_mul, map_sub, hl] at h
    exact sub_eq_zero.mp h)
  commutes' c := Subtype.ext (by
    change p (algebraMap ℂ A c) = algebraMap ℂ B c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hp, Algebra.algebraMap_eq_smul_one])

theorem centralProjectionOfRightIdeal_apply (z : Subalgebra.center ℂ A) :
    (centralProjectionOfRightIdeal j p hp hl hr I hI hzero hcong z : B) = p z.val := rfl

theorem centralProjectionOfRightIdeal_congruence (z : Subalgebra.center ℂ A) :
    z.val - j (centralProjectionOfRightIdeal j p hp hl hr I hI hzero hcong z : B) ∈ I :=
  hcong z

end Algebra

end ClassicalFPP.SectionFour

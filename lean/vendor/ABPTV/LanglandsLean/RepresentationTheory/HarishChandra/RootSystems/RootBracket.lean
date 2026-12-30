import Mathlib.Algebra.Lie.Weights.RootSystem

/-! # Nonvanishing of the bracket on adjacent root spaces -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

/-- For a split Cartan subalgebra, addition of two weights is realized
by a nonzero bracket as soon as the first weight is nonzero.

Blueprint: harish_chandra.root_bracket
-/
theorem exists_lie_ne_zero_of_rootSpace_add_ne_bot
    {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [IsKilling F L]
    (a : LieSubalgebra F L) [a.IsCartanSubalgebra] [IsTriangularizable F a L]
    (α β : Weight F a L) (hα : α.IsNonZero)
    (hadd : rootSpace a ((α : a → F) + (β : a → F)) ≠ ⊥) :
    ∃ x ∈ rootSpace a (α : a → F), ∃ y ∈ rootSpace a (β : a → F), ⁅x, y⁆ ≠ 0 := by
  classical
  let p := chainTopCoeff α β
  have hp : p ≠ 0 := by
    intro hp
    have h := genWeightSpace_chainTopCoeff_add_one_nsmul_add α β hα
    change genWeightSpace L ((p + 1) • (α : a → F) + (β : a → F)) = ⊥ at h
    apply hadd
    simpa only [hp, zero_add, one_nsmul] using h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨v, hv, hv0⟩ := (chainTop α β).exists_ne_zero
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  obtain rfl := ht.h_eq_coroot hα he hf
  have prim : ht.HasPrimitiveVectorWith v (IsKilling.chainLength α β : F) :=
    have hv' := lie_mem_genWeightSpace_of_mem_genWeightSpace he hv
    ⟨hv0, (IsKilling.chainLength_smul α β hv).symm, by
      rwa [genWeightSpace_add_chainTop α β hα] at hv'⟩
  let y := (toEnd F L L f ^ p) v
  have hy : y ∈ rootSpace a (β : a → F) := by
    have hym := toEnd_pow_apply_mem hf hv p
    have heq : p • (-(α : a → F)) + (chainTop α β : a → F) = (β : a → F) := by
      rw [coe_chainTop', smul_neg]
      change -(p • (α : a → F)) + (p • (α : a → F) + (β : a → F)) = (β : a → F)
      abel
    simpa only [heq] using hym
  have hlen : p ≤ IsKilling.chainLength α β := IsKilling.chainTopCoeff_le_chainLength α β
  have hnon : ⁅e, y⁆ ≠ 0 := by
    have hlt : k < IsKilling.chainLength α β := by omega
    have hcoeff : ((k + 1 : F) * ((IsKilling.chainLength α β : F) - k)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
        (sub_ne_zero.mpr (by exact_mod_cast hlt.ne'))
    have hvec := prim.pow_toEnd_f_ne_zero_of_eq_nat rfl hlt.le
    change ⁅e, (toEnd F L L f ^ p) v⁆ ≠ 0
    rw [hk, prim.lie_e_pow_succ_toEnd_f]
    exact smul_ne_zero hcoeff hvec
  exact ⟨e, he, y, hy, hnon⟩

/-- The eigenvalue of a Lie automorphism on a nonzero root sum is the
product of its eigenvalues on the summands.

Blueprint: harish_chandra.root_bracket
-/
theorem root_sum_eigenvalue
    {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L]
    (b : LieSubalgebra F L) [b.IsCartanSubalgebra] [IsTriangularizable F b L]
    (θ : L ≃ₗ⁅F⁆ L) (α β γ : Weight F b L) (hα : α.IsNonZero) (hγ : γ.IsNonZero)
    (hs : (γ : b →ₗ[F] F) = (α : b →ₗ[F] F) + (β : b →ₗ[F] F))
    (c d : F) (hc : ∀ x ∈ rootSpace b (α : b → F), θ x = c • x)
    (hd : ∀ y ∈ rootSpace b (β : b → F), θ y = d • y) :
    ∀ z ∈ rootSpace b (γ : b → F), θ z = (c*d) • z := by
  have he : (α : b → F) + (β : b → F) = (γ : b → F) :=
    congrArg (fun p : b →ₗ[F] F ↦ (p : b → F)) hs.symm
  obtain ⟨x,hx,y,hy,hn⟩ := exists_lie_ne_zero_of_rootSpace_add_ne_bot b α β hα
    (by rw [he]; exact γ.genWeightSpace_ne_bot)
  have hm : ⁅x,y⁆ ∈ rootSpace b (γ : b → F) := by
    rw [← he]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
  let v : rootSpace b (γ : b → F) := ⟨⁅x,y⁆,hm⟩
  have hv : v ≠ 0 := fun h ↦ hn (congrArg Subtype.val h)
  intro z hz
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp
    (IsKilling.finrank_rootSpace_eq_one γ hγ) ⟨z,hz⟩
  have hr' : r • ⁅x,y⁆ = z := congrArg Subtype.val hr
  rw [← hr',map_smul,θ.map_lie,hc x hx,hd y hy,smul_lie,lie_smul,
    ← mul_smul c d,smul_comm r (c*d)]

end Langlands.RealCoveringGroups

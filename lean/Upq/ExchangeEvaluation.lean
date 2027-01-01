import Upq.NormalizedCharacter

/-! # Changing the evaluation functional in a compactly induced representation -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}
open CategoryTheory Representations
namespace Angular.Transposition


variable (F : G.Flag M γ ν σ) {g : M.V →ₗ[ℂ] ℂ}

/-- A covariant functional which detects every compact submodule
still gives compact Frobenius reciprocity. -/
theorem replace_evaluation
    (hg : Fibre.Map τ (Axial.units F.a G M) (lineAction (p-n) τ γ ν) g)
    (he : ∀ U, Compact.Stable (G.units M) U → U ≤ LinearMap.ker g → U ≤ LinearMap.ker F.ev) :
    F.a.CompactInduction (G.units M) γ g := by
  have h := Induced.levi_of_covariant hg
  refine ⟨trivial_levi (L := Space.unitType (p-n)) (LinearEquiv.refl ℂ ℂ)
    (fun _ _ _ ↦ rfl) h,?_⟩
  intro W _ _ _ E hr f hf
  let I := BalancedTensor.intertwiners (Compact.diagonalUnits E)
    (Compact.diagonalUnits (G.units M))
  let A (e : M.V →ₗ[ℂ] ℂ) : I →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
    { toFun := fun S ↦ e.comp S.val
      map_add' := fun S T ↦ by ext; simp
      map_smul' := fun c S ↦ by ext; simp }
  have hi : Function.Injective (A F.ev) := by
    intro S T hst
    let H := trivial_induction F (L := Space.unitType (p-n))
      (LinearEquiv.refl ℂ ℂ) (fun _ _ _ ↦ rfl)
    exact Subtype.ext (H.unique hr S.property T.property hst)
  have hj : Function.Injective (A g) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro S hS
    have hs : Compact.Intertwines E (G.units M) S.val := S.property
    have hu : Compact.Stable (G.units M) (LinearMap.range S.val) := by
      rintro i j hij _ ⟨x,rfl⟩
      exact ⟨_,hs ⟨(i,j),hij⟩ x⟩
    have hk : LinearMap.range S.val ≤ LinearMap.ker g := by
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun hS x
    apply hi
    rw [map_zero]
    exact LinearMap.ext fun x ↦ he _ hu hk ⟨x,rfl⟩
  have hrange : LinearMap.range (A g) = LinearMap.range (A F.ev) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨S,rfl⟩
      have hs : Compact.Intertwines E (G.units M) S.val := S.property
      have hm : F.a.Levi E γ (g.comp S.val) :=
        trivial_levi (L := Space.unitType (p-n)) (LinearEquiv.refl ℂ ℂ)
          (fun _ _ _ ↦ rfl) (h.comp hs)
      obtain ⟨T,⟨ht,hT⟩,_⟩ := F.compact.2 W E hr _ hm
      exact ⟨⟨T,ht⟩,hT⟩
    rw [LinearMap.finrank_range_of_inj hi,LinearMap.finrank_range_of_inj hj]
  obtain ⟨T,⟨ht,hT⟩,_⟩ := F.compact.2 W E hr _ hf
  have hm : f ∈ LinearMap.range (A g) := hrange.ge ⟨⟨T,ht⟩,hT⟩
  obtain ⟨S,hS⟩ := hm
  refine ⟨S.val,⟨S.property,hS⟩,?_⟩
  rintro T ⟨h₁,h₂⟩
  exact congrArg Subtype.val (hj (a₁ := ⟨T,h₁⟩) (h₂.trans hS.symm))

end Angular.Transposition
end Upq
end

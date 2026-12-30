import AlgebraicFPP.Symplectic.RelativeBlockCoordinates

/-! Recovery of the Levi coordinates from the parabolic and the kernel. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {A₀ B₀ g₀ l : Type} [CommRing A₀] [HopfAlgebra ℂ A₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing g₀] [LieAlgebra ℂ g₀]
  [LieRing l] [LieAlgebra ℂ l] {P₀ : GKCoordinates A₀ g₀} [P₀.Presentation]
  {L : GKCoordinates B₀ l} [L.Presentation] {a : A₀ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)}
  {j : g ≃ₗ⁅ℂ⁆ g₀} {u : Identifies P₀ P a j} {N : RelativeNormalizedInductionData P₀ L}
  {Q : C.BlockInductionCoordinates d B D}

namespace RelativeCoordinates

theorem projection_kernel_iff (x : Q.parabolic) :
    Q.projection x = 0 ↔ x.val ∈ Q.radical := by
  rw [Q.radical_iff]
  constructor
  · exact fun h ↦ ⟨x,h,rfl⟩
  rintro ⟨y,hy,he⟩
  exact (congrArg Q.projection (Subtype.ext he)).symm.trans hy

theorem relative_kernel_iff (y : N.parabolic) :
    N.projection y = 0 ↔ y.val ∈ LinearMap.range N.radicalEmbedding := by
  rw [N.radical_range]
  constructor
  · exact fun h ↦ ⟨y,h,rfl⟩
  rintro ⟨x,hx,he⟩
  exact (congrArg N.projection (Subtype.ext he)).symm.trans hx

/-- A projection onto the fine Levi, after identification of the
parabolics and their radicals, restricts to a Lie isomorphism on the
matrix diagonal blocks. -/
theorem levi_equiv
    (f : Q.parabolic →ₗ⁅ℂ⁆ l) (hs : Function.Surjective f)
    (hk : ∀ x : Q.parabolic, f x = 0 ↔ x.val ∈ Q.radical) :
    ∃ m : Q.levi ≃ₗ⁅ℂ⁆ l, ∀ x : Q.parabolic, f x = m (Q.projection x) := by
  let i := LieSubalgebra.inclusion Q.levi_le
  let g := f.comp i
  have hi (x : Q.levi) : Q.projection (i x) = x := Q.projection_levi x
  have he (x : Q.parabolic) : f x = g (Q.projection x) := by
    change f x = f (i (Q.projection x))
    rw [← sub_eq_zero,← map_sub,hk,← projection_kernel_iff,map_sub,hi,sub_self]
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    exact (hi x).symm.trans ((projection_kernel_iff _).mpr ((hk (i x)).mp hx))
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨Q.projection x,(he x).symm⟩
  exact ⟨LieEquiv.ofBijective g ⟨hinj,hsurj⟩,he⟩

theorem of_kernel
    (b : B₀ ≃ₐc[ℂ] B)
    (he : b.toBialgHom.comp N.compact.coordinate = Q.restriction.comp a.toBialgHom)
    (hp : ∀ x, x ∈ Q.parabolic ↔ j x ∈ N.parabolic)
    (hr : ∀ x, x ∈ Q.radical ↔ j x ∈ LinearMap.range N.radicalEmbedding)
    (hs : Function.Surjective N.projection) :
    Nonempty (Q.RelativeCoordinates N u) := by
  have hm : Q.parabolic.map j.toLieHom = N.parabolic := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hp x).mp hx
    intro x hx
    obtain ⟨v,rfl⟩ := j.surjective x
    exact ⟨v,(hp v).mpr hx,rfl⟩
  let t := j.ofSubalgebras _ _ hm
  have ht (x : Q.parabolic) : j x.val = (t x).val := rfl
  let f := N.projection.comp t.toLieHom
  have hk (x : Q.parabolic) : f x = 0 ↔ x.val ∈ Q.radical :=
    (relative_kernel_iff (N := N) (t x)).trans (hr x.val).symm
  obtain ⟨m,h⟩ := levi_equiv (Q := Q) f (hs.comp t.surjective) hk
  exact ⟨b,he,t,ht,m,h⟩

end RelativeCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

import ClassicalFPP.PairCohomology
import ClassicalFPP.WeaklyGoodRealization

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A B g : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {r : A →ₗ[ℂ] B}

private theorem comp_restriction {X : Representations.{u} P} {Y Z : Representations.{u} Q}
    {f : X.V →ₗ[ℂ] Y.V} {k : Y.V →ₗ[ℂ] Z.V}
    (hf : IntertwinesRestriction LieHom.id r X Y f) (hk : Y.Intertwines Z k) :
    IntertwinesRestriction LieHom.id r X Z (k.comp f) := by
  refine ⟨fun x v ↦ ?_, ?_⟩
  · change k (f (X.action x v)) = Z.action x (k (f v))
    exact (congrArg k (hf.1 x v)).trans (hk.1 x (f v))
  · rw [← LinearMap.comp_assoc, hk.2, LinearMap.comp_assoc, hf.2,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

private theorem restriction_comp {X Y : Representations.{u} P} {Z : Representations.{u} Q}
    {f : X.V →ₗ[ℂ] Y.V} {k : Y.V →ₗ[ℂ] Z.V}
    (hk : IntertwinesRestriction LieHom.id r Y Z k) (hf : X.Intertwines Y f) :
    IntertwinesRestriction LieHom.id r X Z (k.comp f) := by
  refine ⟨fun x v ↦ ?_, ?_⟩
  · change k (f (X.action x v)) = Z.action x (k (f v))
    exact (congrArg k (hf.1 x v)).trans (hk.1 x (f v))
  · rw [← LinearMap.comp_assoc, hk.2, LinearMap.comp_assoc, hf.2,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]

theorem intertwines_comp {X Y Z : Representations.{u} P}
    {f : X.V →ₗ[ℂ] Y.V} {k : Y.V →ₗ[ℂ] Z.V}
    (hk : Y.Intertwines Z k) (hf : X.Intertwines Y f) : X.Intertwines Z (k.comp f) :=
  restriction_comp hk hf

theorem intertwines_zero (X Y : Representations.{u} P) : X.Intertwines Y 0 := by
  refine ⟨fun _ _ ↦ by simp, ?_⟩
  simp

namespace IsZuckerman

/-- The adjunction lifts an intertwiner uniquely between two Zuckerman objects. -/
theorem existsUnique_map
    {M M' : Representations.{u} Q} {N N' : Representations.{u} P}
    {e : N.V →ₗ[ℂ] M.V} {e' : N'.V →ₗ[ℂ] M'.V}
    (h : IsZuckerman r M N e) (h' : IsZuckerman r M' N' e')
    (f : M.V →ₗ[ℂ] M'.V) (hf : M.Intertwines M' f) :
    ∃! F : N.V →ₗ[ℂ] N'.V, N.Intertwines N' F ∧ e'.comp F = f.comp e :=
  h'.2 N (f.comp e) (comp_restriction h.1 hf)

theorem map_ext {M : Representations.{u} Q} {N Y : Representations.{u} P}
    {e : N.V →ₗ[ℂ] M.V} (h : IsZuckerman r M N e)
    {f k : Y.V →ₗ[ℂ] N.V} (hf : Y.Intertwines N f) (hk : Y.Intertwines N k)
    (he : e.comp f = e.comp k) : f = k := by
  obtain ⟨_, _, hu⟩ := h.2 Y (e.comp f) (restriction_comp h.1 hf)
  exact (hu f ⟨hf, rfl⟩).trans (hu k ⟨hk, he.symm⟩).symm

end IsZuckerman

namespace Cochain

variable (I : Cochain.{u} Q) (N : ℕ → Representations.{u} P) (e : ∀ n, (N n).V →ₗ[ℂ] (I.term n).V)
  (h : ∀ n, IsZuckerman r (I.term n) (N n) (e n))

private def zuckermanDifferential (n : ℕ) : (N n).V →ₗ[ℂ] (N (n + 1)).V :=
  ((h n).existsUnique_map (h (n + 1)) (I.d n) (I.intertwines n)).exists.choose

private theorem zuckermanDifferential_spec (n : ℕ) :
    (N n).Intertwines (N (n + 1)) (I.zuckermanDifferential N e h n) ∧
      (e (n + 1)).comp (I.zuckermanDifferential N e h n) = (I.d n).comp (e n) :=
  ((h n).existsUnique_map (h (n + 1)) (I.d n) (I.intertwines n)).exists.choose_spec

/-- Applying the Zuckerman adjunction termwise induces a cochain
complex. The square-zero relation follows from uniqueness in the adjunction. -/
def zuckerman : Cochain.{u} P where
  term := N
  d := I.zuckermanDifferential N e h
  intertwines n := (I.zuckermanDifferential_spec N e h n).1
  square_zero n := by
    let d := I.zuckermanDifferential N e h
    have hd := I.zuckermanDifferential_spec N e h
    change (d (n + 1)).comp (d n) = 0
    apply (h (n + 2)).map_ext (intertwines_comp (hd (n + 1)).1 (hd n).1)
      (intertwines_zero (N n) (N (n + 2)))
    rw [← LinearMap.comp_assoc, (hd (n + 1)).2, LinearMap.comp_assoc,
      (hd n).2, ← LinearMap.comp_assoc, I.square_zero, LinearMap.zero_comp, LinearMap.comp_zero]

theorem zuckerman_naturality (n : ℕ) :
    (e (n + 1)).comp ((I.zuckerman N e h).d n) = (I.d n).comp (e n) :=
  (I.zuckermanDifferential_spec N e h n).2

end Cochain

/-- An injective resolution and a right-adjoint object in every term
suffice to realize the right-derived Zuckerman relation. -/
theorem isDerivedZuckerman_of_resolution {M : Representations.{u} Q}
    (I : InjectiveResolution M) (N : ℕ → Representations.{u} P)
    (e : ∀ j, (N j).V →ₗ[ℂ] (I.term j).V)
    (h : ∀ j, IsZuckerman r (I.term j) (N j) (e j)) (n : ℕ) :
    IsDerivedZuckerman r n M ((I.toCochain.zuckerman N e h).cohomology n) :=
  ⟨I, I.toCochain.zuckerman N e h, e, h, I.toCochain.zuckerman_naturality N e h,
    (I.toCochain.zuckerman N e h).isCohomology_cohomology n⟩

end ClassicalFPP.Representations
namespace ClassicalFPP.ProperThetaStableParabolic

universe a g w

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- Cohomology of the termwise right adjoints realizes normalized
cohomological induction of the given Levi module. -/
theorem isCohomologicallyInduced_of_resolution (Z : Representations.{w} Q.leviPair)
    (Zsharp : Representations.{w} Q.parabolicPair) (M : Representations.{w} Q.ambientPair)
    (hsharp : Q.IsNormalizedInflation Z Zsharp)
    (hM : Representations.IsCoinduced Q.q.incl Zsharp M)
    (I : Representations.InjectiveResolution M) (N : ℕ → Representations.{w} P.pairCoordinates)
    (e : ∀ j, (N j).V →ₗ[ℂ] (I.term j).V)
    (h : ∀ j, Representations.IsZuckerman Q.restriction.toCoalgHom.toLinearMap (I.term j) (N j) (e j))
    (n : ℕ) :
    Q.IsCohomologicallyInduced n Z ((I.toCochain.zuckerman N e h).cohomology n) :=
  ⟨Zsharp, M, hsharp, hM, Representations.isDerivedZuckerman_of_resolution I N e h n⟩

end ClassicalFPP.ProperThetaStableParabolic

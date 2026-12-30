import ClassicalFPP.UnitaryBlockInduction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UnitaryBlock

/-- The infinitesimal-character coordinates of a block, with multiplicities. -/
def signedCoordinateList (b : UnitaryBlock) : List ℝ :=
  List.ofFn (fun i ↦ b.content + b.exponent i) ++
    List.ofFn (fun i ↦ b.content - b.exponent i) ++
      List.replicate (b.topSize + b.bottomSize - 2 * min b.topSize b.bottomSize) b.content

theorem signedCoordinateList_length (b : UnitaryBlock) :
    b.signedCoordinateList.length = b.topSize + b.bottomSize := by
  simp only [signedCoordinateList, List.length_append, List.length_ofFn, List.length_replicate]
  have := Nat.min_le_left b.topSize b.bottomSize
  have := Nat.min_le_right b.topSize b.bottomSize
  omega

private theorem unmatched_ne_zero_iff (b : UnitaryBlock) :
    b.topSize + b.bottomSize - 2 * min b.topSize b.bottomSize ≠ 0 ↔
      b.topSize ≠ b.bottomSize := by
  rcases le_total b.topSize b.bottomSize with h | h
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right h]
    omega

/-- Taking the underlying set recovers the signed spectrum used in the
directional signature assertions. -/
theorem mem_signedCoordinateList_iff (b : UnitaryBlock) (x : ℝ) :
    x ∈ b.signedCoordinateList ↔
      (∃ i, x = b.content + b.exponent i ∨ x = b.content - b.exponent i) ∨
        (b.topSize ≠ b.bottomSize ∧ x = b.content) := by
  simp only [signedCoordinateList, List.mem_append, List.mem_ofFn, List.mem_replicate]
  rw [unmatched_ne_zero_iff]
  constructor
  · rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨h, hx⟩)
    · exact Or.inl ⟨i, Or.inl hi.symm⟩
    · exact Or.inl ⟨i, Or.inr hi.symm⟩
    · exact Or.inr ⟨h, hx⟩
  · rintro (⟨i, hi | hi⟩ | ⟨h, hx⟩)
    · exact Or.inl (Or.inl ⟨i, hi.symm⟩)
    · exact Or.inl (Or.inr ⟨i, hi.symm⟩)
    · exact Or.inr ⟨h, hx⟩

end UnitaryBlock

namespace UnitaryBlockDatum

/-- The full signed infinitesimal-character list, retaining repeated coordinates. -/
def signedCoordinateList {p q : ℕ} (d : UnitaryBlockDatum p q) : List ℝ :=
  (List.ofFn d.block).flatMap UnitaryBlock.signedCoordinateList

theorem mem_signedCoordinateList_iff {p q : ℕ} (d : UnitaryBlockDatum p q) (x : ℝ) :
    x ∈ d.signedCoordinateList ↔ x ∈ d.spectrum := by
  constructor
  · intro hx
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨k, (UnitaryBlock.mem_signedCoordinateList_iff _ _).mp hx⟩
  · rintro ⟨k, hx⟩
    exact List.mem_flatMap.mpr ⟨d.block k, List.mem_ofFn.mpr ⟨k, rfl⟩,
      (UnitaryBlock.mem_signedCoordinateList_iff _ _).mpr hx⟩

end UnitaryBlockDatum

/-- The left ideal defining the highest-weight Verma module for gl(n).
The upper matrix units annihilate the highest vector; diagonal units act
by the prescribed highest-weight coordinates. -/
def matrixHighestWeightRelations {n : ℕ} (η : Fin n → ℂ) :
    Submodule (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
      (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  Submodule.span _ {x |
    (∃ i j : Fin n, i < j ∧
      x = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i j (1 : ℂ))) ∨
    ∃ i : Fin n, x = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single i i (1 : ℂ)) -
      algebraMap ℂ _ (η i)}

namespace UnitaryMatrixCoordinates

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)

/-- The actual action of gl(p+q) in the specified matrix coordinates. -/
def matrixAction (X : Representations.{u} P) :
    UnitaryMatrixLie p q →ₗ⁅ℂ⁆ Module.End ℂ X.V :=
  X.action.comp C.lie.symm.toLieHom

/-- Infinitesimal character is defined through the action of the center
of the enveloping algebra. Its value is the central character of the
Verma module of highest weight Λ − ρ for the standard upper Borel.
The nonzero highest vector is required explicitly. -/
def HasMatrixInfinitesimalCharacter (X : Representations.{u} P)
    (Λ : Fin (p + q) → ℝ) : Prop :=
  let η : Fin (p + q) → ℂ := fun i ↦
    (Λ i : ℂ) - (((p + q : ℕ) : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) / 2
  (1 : UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)) ∉ matrixHighestWeightRelations η ∧
    ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)),
      ∃ c : ℂ, (z.val - algebraMap ℂ _ c) ∈ matrixHighestWeightRelations η ∧
        ∀ v, UniversalEnvelopingAlgebra.lift ℂ (C.matrixAction X) z.val v = c • v

/-- A block datum is attached by its actual lowest compact type, full
infinitesimal character, and selected constituent of the prescribed
principal-series and cohomological inductions. The split exponent is
retained on each block before induction. -/
def RealizesBlockData : Prop :=
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    F.IsLowest d d.lowestWeight ∧
      (∃ Λ : Fin (p + q) → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
        C.HasMatrixInfinitesimalCharacter (F.representation d) Λ) ∧
      C.HasInducedBlockData d

/-- The standard interpretation of the unitary block notation. These
conditions identify highest weights, tangent actions, infinitesimal
characters and induced constituents independently of every signature
conclusion. -/
def IsStandard : Prop :=
  C.HasStandardCompactTypes ∧ C.HasStandardTangentRepresentations ∧ C.RealizesBlockData

end UnitaryMatrixCoordinates

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]

/-- The external Theorem 3.1 for algebraic real pairs identified with
U(p,q), using the standard compact weights and actual block characters.
This is a proposition; no proof or axiom asserting it is introduced. -/
def StandardUnitaryTheorem31Statement {p q : ℕ}
    (P : GKCoordinates (ℂ ⊗[ℝ] A₀) g) [P.Presentation] : Prop :=
  ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
    C.IsStandard → F.Theorem31Statement

/-- The external Theorem 3.2 with the same standard matrix and character
interpretation. This is a proposition, without an asserted proof. -/
def StandardUnitaryTheorem32Statement {p q : ℕ}
    (P : GKCoordinates (ℂ ⊗[ℝ] A₀) g) [P.Presentation] : Prop :=
  ∀ (F : UnitarySignatureContext P p q) (C : UnitaryMatrixCoordinates F),
    C.IsStandard → F.Theorem32Statement

end ClassicalFPP

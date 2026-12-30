import ClassicalFPP.UnitaryBlockInduction

/-! Coordinates on the compact part of the parabolic nilradical. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

variable {n t : ℕ}

def slots (b : Fin n → Fin t) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij ↦ b ij.2 < b ij.1

theorem mem_slots (b : Fin n → Fin t) (i j : Fin n) :
    (i,j) ∈ slots b ↔ b j < b i := by simp [slots]

def strictMatrix (b : Fin n → Fin t) (x : ↥(slots b) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ if h : (i,j) ∈ slots b then x ⟨(i,j),h⟩ else 0

theorem strictMatrix_apply (b : Fin n → Fin t) (x : ↥(slots b) → ℂ) (i : ↥(slots b)) :
    strictMatrix b x i.val.1 i.val.2 = x i := dif_pos i.property

theorem strictMatrix_zero (b : Fin n → Fin t) (x : ↥(slots b) → ℂ)
    (i j : Fin n) (h : ¬ b j < b i) : strictMatrix b x i j = 0 :=
  dif_neg (mt (mem_slots b i j).mp h)

theorem strictMatrix_upper (b : Fin n → Fin t) (h : Antitone b) (x : ↥(slots b) → ℂ)
    (i j : Fin n) (hij : ¬ i < j) : strictMatrix b x i j = 0 :=
  strictMatrix_zero b x i j (not_lt_of_ge (h (not_lt.mp hij)))

variable (Q : C.BlockInductionCoordinates d B D)

/-- The compact part of the actual nilradical. -/
def compactRadical : Submodule ℂ g :=
  Q.radical.toSubmodule ⊓ LinearMap.range P.inclusion.toLinearMap

local notation "e" => (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p+q))

def compactEntries :
    Q.compactRadical →ₗ[ℂ] ((↥(slots d.topBlock) → ℂ) × (↥(slots d.bottomBlock) → ℂ)) where
  toFun X := (fun a ↦ C.lie X.val ((e) (.inl a.val.1)) ((e) (.inl a.val.2)),
    fun a ↦ C.lie X.val ((e) (.inr a.val.1)) ((e) (.inr a.val.2)))
  map_add' X Y := by
    change (fun a : ↥(slots d.topBlock) ↦
        C.lie (X.val + Y.val) ((e) (.inl a.val.1)) ((e) (.inl a.val.2)),
      fun a : ↥(slots d.bottomBlock) ↦
        C.lie (X.val + Y.val) ((e) (.inr a.val.1)) ((e) (.inr a.val.2))) = _
    rw [map_add]; rfl
  map_smul' c X := by
    change (fun a : ↥(slots d.topBlock) ↦
        C.lie (c • X.val) ((e) (.inl a.val.1)) ((e) (.inl a.val.2)),
      fun a : ↥(slots d.bottomBlock) ↦
        C.lie (c • X.val) ((e) (.inr a.val.1)) ((e) (.inr a.val.2))) = _
    rw [map_smul]; rfl

theorem compactEntries_injective : Function.Injective Q.compactEntries := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X h
  apply Subtype.ext
  apply (show Function.Injective C.lie from C.lie.injective)
  change C.lie X.val = C.lie 0
  rw [map_zero]
  have off := (Q.radical_entries X.val).mp X.property.1
  obtain ⟨z,hz⟩ := X.property.2
  change P.inclusion z = X.val at hz
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (e).surjective i
  obtain ⟨j,rfl⟩ := (e).surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h' : d.topBlock j < d.topBlock i
      · exact congrFun (congrArg Prod.fst h) ⟨(i,j),(mem_slots _ i j).mpr h'⟩
      · apply off
        simpa only [UnitaryBlockDatum.coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inl] using h'
    | inr j =>
      rw [← hz,C.inclusion]
      simp [unitaryBlockDiagonal]
  | inr i =>
    cases j with
    | inr j =>
      by_cases h' : d.bottomBlock j < d.bottomBlock i
      · exact congrFun (congrArg Prod.snd h) ⟨(i,j),(mem_slots _ i j).mpr h'⟩
      · apply off
        simpa only [UnitaryBlockDatum.coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inr] using h'
    | inl j =>
      rw [← hz,C.inclusion]
      simp [unitaryBlockDiagonal]

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

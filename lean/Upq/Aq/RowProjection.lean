import Upq.GeneralCompact
import ClassicalFPP.DerivedZuckermanFiniteMultiplicity
import ClassicalFPP.FullTangentRationalGKModule

/-! # The two projections of the compact group and their differentials -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q n : ℕ} {G : UnitaryPair p q}

namespace Rows
variable (G : UnitaryPair p q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

abbrev compactLie := G.pair.tangentImage

def pair : GKCoordinates (𝒜) (compactLie G) :=
  G.pair.tangentImagePair G.algebraic.separates G.algebraic.equivariance

theorem incl : (compactLie G).incl.comp (pair G).inclusion = G.pair.inclusion := rfl

theorem adj : ((compactLie G).incl.toLinearMap.rTensor (𝒜)).comp (pair G).adjoint.coact =
    G.pair.adjoint.coact.comp (compactLie G).incl.toLinearMap :=
  G.pair.tangentImagePair_adjoint G.algebraic.separates G.algebraic.equivariance

instance presentation : (pair G).Presentation :=
  G.pair.tangentImagePresentation G.algebraic.separates G.algebraic.equivariance

theorem full : Function.Surjective (pair G).inclusion :=
  G.pair.inclusion.surjective_rangeRestrict

end Rows

open Rows

def Invariant.generator (G : UnitaryPair p q) (i j : Fin p) : Rows.compactLie G :=
  ⟨G.coords.generatorUnit (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)),by
    obtain ⟨D,hD⟩ := G.compact_unit (.inl i) (.inl j) rfl
    exact ⟨D,G.coords.lie.injective (hD.trans (G.coords.lie_generatorUnit _ _).symm)⟩⟩

namespace RowProjection
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => compactLie G
local notation "𝓘" => Fin (p+q)

section
/-! ## Projection of a product of two groups onto a single row -/

def keep (p : ℕ) (b : Bool) (i : Fin n) := i.val < p ↔ b = true

variable (b : Bool) {T : Matrix (Fin (p+q)) (Fin (p+q)) B}

def project (p : ℕ) (b : Bool) (T : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun i j ↦ if keep p b i then T i j else (1 : Matrix (Fin n) (Fin n) B) i j

omit [HopfAlgebra ℂ B] in
theorem diagonal (h : Rows.splits (p := p) (q := q) T) :
    Rows.splits (p := p) (q := q) (project p b T) := by
  intro i j e
  rw [project,Matrix.of_apply]
  split
  · exact h i j e
  · rw [Matrix.one_apply,if_neg]
    rintro rfl
    exact e Iff.rfl

theorem selected (hT : GroupMatrix T) (h : Rows.splits (p := p) (q := q) T) :
    GroupMatrix (project p b T) := by
  let u := Function.Embedding.subtype (keep p b : 𝓘 → Prop)
  have off (i) (j : 𝓘) (hj : j ∉ Set.range u) : T (u i) j = 0 :=
    h _ _ fun e ↦ hj ⟨⟨j,e.symm.trans i.property⟩,rfl⟩
  suffices project p b T = GroupMatrix.insert u (T.submatrix u u) by
    rw [this]
    exact GroupMatrix.group _ _ (hT.restrict u u.injective off)
  ext i j
  rw [project,Matrix.of_apply]
  by_cases hi : keep p b i
  · rw [if_pos hi]
    let a : {i : 𝓘 // keep p b i} := ⟨i,hi⟩
    change T (u a) j = GroupMatrix.insert u _ (u a) j
    by_cases hj : j ∈ Set.range u
    · obtain ⟨c,rfl⟩ := hj
      exact (GroupMatrix.inside u (T.submatrix u u) a c).symm
    exact (off a j hj).trans (GroupMatrix.cross u (T.submatrix u u) a j hj).symm
  rw [if_neg hi,Matrix.one_apply,GroupMatrix.outside]
  rintro ⟨j,rfl⟩
  exact hi j.property

variable (G : UnitaryPair p q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
variable (c : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] B)
local notation "T₀" => G.coords.compactCoordinateMatrix.map c

theorem split_image : Rows.splits (p := p) (q := q) (T₀) := by
  intro i j h
  rw [Matrix.map_apply,Rows.unitary G i j h,map_zero]

def mapRows : 𝒜 →ₐc[ℂ] B := Rows.coordinate
  (selected b ((GroupMatrix.unitary G).map c) (split_image G c)) (diagonal b (split_image G c)) G

theorem apply_entry (i j : 𝓘) : mapRows b G c (G.coords.compactCoordinateMatrix i j) =
    if keep p b i then c (G.coords.compactCoordinateMatrix i j) else
      (1 : Matrix (𝓘) (𝓘) B) i j := Rows.coordinate_entry _ _ _ _ _
end

section
variable (b : Bool)

private abbrev tangentEquiv (G : UnitaryPair p q) :=
  (Rows.pair G).fullTangentEquiv ⟨(Rows.presentation G).injective, Rows.full G⟩

/-- Differentiate the compact row projection in the tangent coordinates of the pair. -/
def lie (G : UnitaryPair p q) : compactLie G →ₗ⁅ℂ⁆ compactLie G :=
  (Rows.pair G).inclusion.comp ((coordinateTangentMap (mapRows b G (BialgHom.id ℂ _))).comp
    (tangentEquiv G).symm.toLieHom)

theorem tangent_entry (D : AlgebraicGroupLieAlgebra ℂ B) (i j : 𝓘) (a : B) :
    tangentFunctional B D (if keep p b i then a else (1 : Matrix (𝓘) (𝓘) B) i j) =
      if keep p b i then tangentFunctional B D a else 0 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp [tangentFunctional]

theorem lie_inclusion (D) :
    lie b G ((Rows.pair G).inclusion D) =
      (Rows.pair G).inclusion (coordinateTangentMap (mapRows b G (BialgHom.id ℂ _)) D) :=
  congrArg ((Rows.pair G).inclusion.comp (coordinateTangentMap (mapRows b G (BialgHom.id ℂ _))))
    ((tangentEquiv G).symm_apply_apply D)

theorem entry_lie (x : 𝔨) (i j) : G.coords.lie (lie b G x).val i j =
    if keep p b i then G.coords.lie x.val i j else 0 := by
  obtain ⟨D,rfl⟩ := Rows.full G x
  rw [lie_inclusion]
  change G.coords.lie (G.pair.inclusion (coordinateTangentMap _ D)) i j =
    if keep p b i then G.coords.lie (G.pair.inclusion D) i j else 0
  rw [MatrixPair.tangent,coordinateTangentMap_functional,LinearMap.comp_apply]
  change tangentFunctional _ D ((mapRows b G (BialgHom.id ℂ _))
    (G.coords.compactCoordinateMatrix i j)) = _
  rw [apply_entry,tangent_entry,MatrixPair.tangent]
  rfl
end

section
/-! ## Matrix units for the upper projection -/

open Invariant

theorem matrix (i j : Fin p) :
    G.coords.lie (generator G i j).val = Matrix.single (first q i) (first q j) 1 :=
  G.coords.lie.apply_symm_apply _

theorem fixes (i j : Fin p) : lie true G (generator G i j) = generator G i j := by
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (lie true G _).val = G.coords.lie (generator G i j).val
  ext a d
  rw [entry_lie,matrix,Matrix.single_apply]
  split
  · rfl
  next ha =>
    symm
    apply if_neg
    rintro ⟨rfl,_⟩
    exact ha (iff_of_true (first_lt i) rfl)

theorem formula (x : 𝔨) :
    lie true G x = ∑ i : Fin p, ∑ j : Fin p,
      G.coords.lie x.val (first q i) (first q j) • generator G i j := by
  let f := G.coords.lie.toLinearMap.comp (𝔨).incl.toLinearMap
  have hf : Function.Injective f := G.coords.lie.injective.comp Subtype.val_injective
  apply hf
  simp only [map_sum,map_smul]
  have he (y : 𝔨) : f y = G.coords.lie y.val := rfl
  simp only [he,matrix]
  obtain ⟨D,hD⟩ := x.property
  have e := (congrArg G.coords.lie hD.symm).trans (G.coords.inclusion D)
  ext a d
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨d,rfl⟩ := finSumFinEquiv.surjective d
  cases a <;> cases d <;>
    simp [entry_lie,e,unitaryBlockDiagonal,keep,first_lt,not_lt.mpr (le_second _),Matrix.sum_apply,Matrix.single_apply,
      first,ite_and,-finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]
  rfl

theorem span (x : 𝔨) :
    lie true G x ∈ Submodule.span ℂ (Set.range fun w : Fin p × Fin p ↦ generator G w.1 w.2) := by
  rw [formula]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)
end

end RowProjection
end Upq.Aq

end

import ClassicalFPP.SectionThreeUnitaryGaps
import AlgebraicFPP.Symplectic.UnitaryCoordinateChange
import ClassicalFPP.SectionFourUnitaryReversalValidity
import Upq.Aq.Induction

/-! # Changing the sign of the defining Hermitian form

The two unitary groups have the same Lie algebra and compact subgroup
after reordering the basis. Interchange the rows of the parameter and
the two orientations of a parallelogram. -/

noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q} {H : UnitaryPair m n}
namespace ChangeSign
variable (G)

def weight (μ : UnitaryWeight p q) : UnitaryWeight q p := ⟨μ.bottom,μ.top⟩

theorem dominant {μ : UnitaryWeight p q} (h : μ.IsDominantIntegral) :
    (weight μ).IsDominantIntegral := ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def swap (b : UnitaryBlock) : UnitaryBlock :=
  ⟨b.bottomSize,b.topSize,b.twiceContent,b.reversed.shape,
    fun i ↦ b.exponent (i.cast (min_comm _ _))⟩

theorem swap_valid {b : UnitaryBlock} (h : b.IsValid) : (swap b).IsValid := by
  refine ⟨(Nat.add_comm _ _).trans_gt h.1,?_,fun i j hij ↦ h.2.2.1 hij,fun _ ↦ h.2.2.2 _⟩
  have hb := (unitaryBlock_reversed_isValid b h).2.1
  unfold swap
  cases he : b.reversed.shape <;> rw [he] at hb <;> exact hb.symm

theorem orientation (b : UnitaryBlock) :
    (swap b).orientationOffset = -b.orientationOffset :=
  unitaryBlock_reversed_orientation b

def datum (d : UnitaryBlockDatum p q) : UnitaryBlockDatum q p :=
  ⟨d.length,fun k ↦ swap (d.block k),d.bottomBlock,d.topBlock⟩

theorem rho (d : UnitaryBlockDatum p q) (k : Fin (datum d).length) :
    (datum d).rhoRadical k = d.rhoRadical k := by
  simp only [UnitaryBlockDatum.rhoRadical,datum,swap,add_comm]
  rfl

theorem lowest (d : UnitaryBlockDatum p q) :
    (datum d).lowestWeight = weight d.lowestWeight := by
  unfold UnitaryBlockDatum.lowestWeight weight
  congr 1
  · funext i
    dsimp only
    rw [rho]
    simp only [datum,orientation,sub_eq_add_neg]
    rfl
  · funext i
    dsimp only
    rw [rho]
    simp only [datum,orientation,sub_eq_add_neg,neg_neg]
    rfl

theorem valid {d : UnitaryBlockDatum p q} (h : d.IsValid) : (datum d).IsValid := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  exact ⟨fun k ↦ swap_valid (h₁ k),h₂,h₄,h₃,h₆,h₅,by rw [lowest]; exact dominant h₇⟩

def context : UnitarySignatureContext G.pair q p where
  conjugation := G.context.conjugation
  compactType μ h := G.context.compactType (weight μ) (dominant h)
  representation d := G.context.representation (datum d)
  harishChandra _ h := G.context.harishChandra _ (valid h)
  irreducible _ h := G.context.irreducible _ (valid h)
  tangent t := by
    rw [Nat.mul_comm q p]
    exact G.context.tangent (UnitaryBlockDatum.opposite t)

/-! ## The compact coordinates and the matrix Lie algebra -/

abbrev coord {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (C : UnitaryCompactCoordinates A₀ p q) : ℂ ⊗[ℝ] A₀ ≃ₐc[ℂ] UnitaryCompactCoordinateAlgebra q p :=
  C.coordinateHopf.trans (Bialgebra.TensorProduct.comm ℂ _ _)

def compact {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (C : UnitaryCompactCoordinates A₀ p q) : UnitaryCompactCoordinates A₀ q p where
  coordinate := (coord C).toAlgEquiv
  comul := (coord C).map_comp_comul
  counit := (coord C).counit_comp
  points := C.points.trans MulEquiv.prodComm
  topEvaluation := C.bottomEvaluation
  bottomEvaluation := C.topEvaluation

def index (p q : ℕ) : Fin (p+q) ≃ Fin (q+p) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans finSumFinEquiv

def matrix (p q : ℕ) : UnitaryMatrixLie p q ≃ₐ[ℂ] UnitaryMatrixLie q p :=
  Matrix.reindexAlgEquiv ℂ ℂ (index p q)

theorem blocks (x : Matrix (Fin p) (Fin p) ℂ) (y : Matrix (Fin q) (Fin q) ℂ) :
    matrix p q (unitaryBlockDiagonal x y) = unitaryBlockDiagonal y x := by
  change Matrix.reindex (index p q) (index p q) _ = _
  ext i j
  simp only [unitaryBlockDiagonal,index,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

theorem signature :
    matrix p q (unitarySignatureMatrix p q) = - unitarySignatureMatrix q p := by
  rw [unitarySignatureMatrix,blocks,unitarySignatureMatrix]
  ext i j
  simp only [unitaryBlockDiagonal,Matrix.submatrix_apply,Matrix.neg_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem star_matrix (x : UnitaryMatrixLie p q) :
    matrix p q x.conjTranspose = (matrix p q x).conjTranspose :=
  (Matrix.conjTranspose_reindex (index p q) (index p q) x).symm

def coordinates : UnitaryMatrixCoordinates (context G) where
  compact := compact G.coords.compact
  lie := G.coords.lie.trans (Matrix.reindexLieEquiv (index p q))
  inclusion := by
    intro D
    change matrix p q (G.coords.lie (G.pair.inclusion D)) = _
    rw [G.coords.inclusion]
    exact blocks (p := p) (q := q)
      (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] G.A₀) D (G.coords.compact.topEntry i j))
      (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] G.A₀) D (G.coords.compact.bottomEntry i j))
  adjoint := by
    intro k x
    change matrix p q (G.coords.lie (atPoint k.ofConv G.pair.adjoint x)) = _
    rw [G.coords.adjoint,map_mul,map_mul,blocks,blocks]
    rfl
  compactConjugation k := (G.coords.compactConjugation k).symm
  lieConjugation := by
    intro x
    change matrix p q (G.coords.lie (G.context.conjugation.lie x)) = _
    rw [G.coords.lieConjugation,map_neg,map_mul,map_mul,signature,star_matrix,neg_mul,
      neg_mul_neg]
    rfl

/-! ## Reversed signature and its highest weights -/

theorem standard : (coordinates G).HasStandardCompactTypes := by
  constructor
  · intro μ h
    obtain ⟨a,b,ha,hb,v,hv,h₁,h₂⟩ := G.highest.1 (weight μ) (dominant h)
    refine ⟨b,a,hb,ha,v,hv,?_,fun k h₁ h' ↦ h₂ k h' h₁⟩
    intro k t s ht hs
    rw [mul_comm]
    exact h₁ k s t hs ht
  intro τ
  obtain ⟨μ,h,e⟩ := G.highest.2 τ
  exact ⟨weight μ,dominant h,e⟩

/-- Exchange the signatures while retaining the given algebraic pair. -/
def exchange (c : UnitarySignatureContext G.pair q p) (u : UnitaryMatrixCoordinates c)
    (hs : u.HasStandardCompactTypes)
    (hr : ∀ k, c.conjugation.coordinate.point (G.points k) = G.points k) : UnitaryPair q p where
  A₀ := G.A₀
  g := G.g
  pair := G.pair
  algebraic := G.algebraic
  context := c
  coords := u
  highest := hs
  K := G.K
  points := G.points
  separate := G.separate
  real := hr
  continuous := G.continuous

def reverse : UnitaryPair q p :=
  exchange G (context G) (coordinates G) (standard G) G.real

theorem index_symm : (index p q).symm = index q p := by
  ext i
  simp only [index,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.trans_apply,
    Equiv.sumComm_symm]

theorem compact_entry (i j) :
    (reverse G).coords.compactCoordinateMatrix i j =
      G.coords.compactCoordinateMatrix (index q p i) (index q p j) := by
  simp only [UnitaryMatrixCoordinates.compactCoordinateMatrix,index,Matrix.submatrix_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

theorem lie_entry (x : G.g) (i j) :
    (reverse G).coords.lie x i j = G.coords.lie x (index q p i) (index q p j) := by
  rw [← index_symm]
  rfl

theorem compact_back (i j) :
    G.coords.compactCoordinateMatrix i j =
      (reverse G).coords.compactCoordinateMatrix (index p q i) (index p q j) := by
  rw [compact_entry,← index_symm (p := p) (q := q),Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem lie_back (x : G.g) (i j) :
    G.coords.lie x i j = (reverse G).coords.lie x (index p q i) (index p q j) := by
  rw [lie_entry,← index_symm (p := p) (q := q),Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end ChangeSign
end Upq.Aq

end

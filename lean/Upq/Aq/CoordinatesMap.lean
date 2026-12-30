import AlgebraicFPP.MatrixCompactQuotient
import Upq.Aq.StablePair
import ClassicalFPP.SectionFourUnitaryCompactEvaluation

/-! # Restriction of the defining coordinates to a direct summand -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

section

/-- A matrix of regular functions satisfying the multiplication and identity laws. -/
structure GroupMatrix {B ι : Type} [CommRing B] [HopfAlgebra ℂ B]
    [Fintype ι] [DecidableEq ι] (T : Matrix ι ι B) : Prop where
  comul : ∀ i j, Coalgebra.comul (R := ℂ) (T i j) = ∑ r, T i r ⊗ₜ[ℂ] T r j
  counit : ∀ i j, Coalgebra.counit (R := ℂ) (T i j) = if i = j then 1 else 0

namespace GroupMatrix
variable {B C ι κ : Type} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {T : Matrix ι ι B}

theorem unitary (G : UnitaryPair p q) : GroupMatrix G.coords.compactCoordinateMatrix :=
  ⟨unitaryCoordinateMatrix_comul G.coords,unitaryCoordinateMatrix_counit G.coords⟩

theorem map (hT : GroupMatrix T) (f : B →ₐc[ℂ] C) : GroupMatrix (T.map f) := by
  constructor
  · intro i j
    rw [Matrix.map_apply,← CoalgHomClass.map_comp_comul_apply,hT.comul,map_sum]
    simp only [TensorProduct.map_tmul]
    rfl
  intro i j
  rw [Matrix.map_apply,CoalgHomClass.counit_comp_apply,hT.counit]

omit [DecidableEq ι] [DecidableEq κ] in
theorem submatrix_mul {R : Type} [CommRing R] (e : κ → ι) (he : Function.Injective e)
    {X : Matrix ι ι R} (Y : Matrix ι ι R) (hz : ∀ i j, j ∉ Set.range e → X (e i) j = 0) :
    (X*Y).submatrix e e = X.submatrix e e * Y.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ (fun _ ↦ rfl)
  intro l hl
  rw [hz _ _ hl,zero_mul]

theorem restrict (hT : GroupMatrix T) (e : κ → ι) (hi : Function.Injective e)
    (hz : ∀ i j, j ∉ Set.range e → T (e i) j = 0) :
    GroupMatrix (T.submatrix e e) := by
  constructor
  · intro i j
    rw [Matrix.submatrix_apply,hT.comul]
    symm
    refine Fintype.sum_of_injective e hi _ _ ?_ (fun _ ↦ rfl)
    intro l hl
    rw [hz _ _ hl,TensorProduct.zero_tmul]
  intro i j
  simp only [Matrix.submatrix_apply,hT.counit,hi.eq_iff]

abbrev comodule (hT : GroupMatrix T) : TauCeti.Comodule ℂ B (ι → ℂ) :=
  definingMatrixComodule T hT.comul hT.counit

theorem coefficients (hT : GroupMatrix T) :
    letI := hT.comodule
    coefficientMatrix (C := B) (Pi.basisFun ℂ ι) = T :=
  definingMatrixComodule_coefficients T hT.comul hT.counit

end GroupMatrix

/-! ## Inserting a block and fixing all complementary coordinates -/

namespace GroupMatrix
variable {ι κ B : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing B] [HopfAlgebra ℂ B] (u : ι ↪ κ) (T : Matrix ι ι B)

def insert : Matrix κ κ B := Matrix.of fun i j ↦
  if hi : i ∈ Set.range u then
    if hj : j ∈ Set.range u then T hi.choose hj.choose else 0
  else if i = j then 1 else 0

omit [Fintype κ] [DecidableEq ι] [HopfAlgebra ℂ B] in
theorem inside (i j : ι) : insert u T (u i) (u j) = T i j := by
  have h (a : ι) : u a ∈ Set.range u := ⟨a,rfl⟩
  have he (a : ι) : (h a).choose = a := u.injective (h a).choose_spec
  rw [insert,Matrix.of_apply,dif_pos (h i),dif_pos (h j),he,he]

omit [Fintype κ] [DecidableEq ι] [HopfAlgebra ℂ B] in
theorem cross (i : ι) (j : κ) (hj : j ∉ Set.range u) :
    insert u T (u i) j = 0 := by
  rw [insert,Matrix.of_apply,dif_pos (Set.mem_range_self i),dif_neg hj]

omit [Fintype κ] [DecidableEq ι] [HopfAlgebra ℂ B] in
theorem outside (i j : κ) (hi : i ∉ Set.range u) :
    insert u T i j = if i = j then 1 else 0 := by
  rw [insert,Matrix.of_apply,dif_neg hi]

theorem group (h : GroupMatrix T) : GroupMatrix (insert u T) := by
  constructor
  · intro i j
    by_cases hi : i ∈ Set.range u
    · obtain ⟨a,rfl⟩ := hi
      refine Eq.trans ?_ (Fintype.sum_of_injective u u.injective
        (fun r ↦ T a r ⊗ₜ[ℂ] insert u T (u r) j) _
        (fun r hr ↦ by rw [cross u T a r hr,TensorProduct.zero_tmul])
        (fun r ↦ by rw [inside]))
      by_cases hj : j ∈ Set.range u
      · obtain ⟨b,rfl⟩ := hj
        simp only [inside,h.comul]
      simp only [cross u T _ j hj,map_zero,TensorProduct.tmul_zero,Finset.sum_const_zero]
    rw [Fintype.sum_eq_single i]
    · rw [outside u T i i hi,if_pos rfl,outside u T i j hi]
      split
      · exact (map_one (Bialgebra.comulAlgHom ℂ B)).trans Algebra.TensorProduct.one_def
      rw [map_zero,TensorProduct.tmul_zero]
    intro l hl
    rw [outside u T i l hi,if_neg (Ne.symm hl),TensorProduct.zero_tmul]
  intro i j
  by_cases hi : i ∈ Set.range u
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range u
    · obtain ⟨b,rfl⟩ := hj
      simp only [inside,h.counit,u.injective.eq_iff]
    rw [cross u T a j hj,map_zero,if_neg (fun e ↦ hj ⟨a,e⟩)]
  rw [outside u T i j hi]
  split
  · exact map_one (Bialgebra.counitAlgHom ℂ B)
  exact map_zero _

end GroupMatrix

namespace Rows
abbrev first (q : ℕ) (i : Fin p) := finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)
abbrev second (p : ℕ) (i : Fin q) := finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q)

theorem first_lt (i : Fin p) : (first q i).val < p := i.isLt
theorem le_second (j : Fin q) : p ≤ (second p j).val := Nat.le_add_right _ _

theorem by_rows {P : Fin (p+q) → Prop} (i)
    (h : ∀ a : Fin p, P (first q a)) (k : ∀ b : Fin q, P (second p b)) : P i := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a with
  | inl a => exact h a
  | inr b => exact k b

theorem first_range {i : Fin (p+q)} : i ∈ Set.range (first q (p := p)) ↔ i.val < p := by
  constructor
  · rintro ⟨a,rfl⟩
    exact first_lt a
  exact fun h ↦ ⟨⟨i.val,h⟩,rfl⟩

theorem second_range {i : Fin (p+q)} : i ∈ Set.range (second p (q := q)) ↔ p ≤ i.val := by
  constructor
  · rintro ⟨a,rfl⟩
    exact le_second a
  exact fun h ↦ ⟨⟨i.val-p,by omega⟩, Fin.ext (Nat.add_sub_of_le h)⟩

def splits {A : Type} [Zero A] (T : Matrix (Fin (p+q)) (Fin (p+q)) A) : Prop :=
  ∀ i j, ¬ (i.val < p ↔ j.val < p) → T i j = 0

theorem unitary (G : UnitaryPair p q) : splits G.coords.compactCoordinateMatrix := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [UnitaryMatrixCoordinates.compactCoordinateMatrix,Matrix.fromBlocks]

theorem splits.mul {x y : UnitaryMatrixLie p q}
    (hx : splits (p := p) (q := q) x) (hy : splits (p := p) (q := q) y) :
    splits (p := p) (q := q) (x*y) :=
  matrixSupported_mul (fun i j : Fin (p+q) ↦ i.val < p ↔ j.val < p)
    (fun _ _ _ ↦ Iff.trans) (x := x) (y := y) hx hy

end Rows
end

/-! ## The morphism of coordinate algebras determined by two diagonal blocks -/

namespace Rows
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {T : Matrix (Fin (p+q)) (Fin (p+q)) B}
  (hT : GroupMatrix T) (h : splits (p := p) (q := q) T)
  (G : UnitaryPair p q)

local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

theorem top (i j : Fin p) : G.coords.compactCoordinateMatrix (first q i) (first q j) =
    G.coords.compact.topEntry i j := by
  simp [UnitaryMatrixCoordinates.compactCoordinateMatrix,first,Matrix.fromBlocks]

theorem bot (i j : Fin q) : G.coords.compactCoordinateMatrix (second p i) (second p j) =
    G.coords.compact.bottomEntry i j := by
  simp [UnitaryMatrixCoordinates.compactCoordinateMatrix,second,Matrix.fromBlocks]

include hT h in
private theorem top_group : GroupMatrix (T.submatrix (first q) (first q)) :=
  hT.restrict _ (fun _ _ e ↦ Sum.inl.inj (finSumFinEquiv.injective e))
    (fun i _ hj ↦ h _ _ (fun he ↦ hj (first_range.mpr (he.mp (first_lt i)))))

include hT h in
private theorem bot_group : GroupMatrix (T.submatrix (second p) (second p)) :=
  hT.restrict _ (fun _ _ e ↦ Sum.inr.inj (finSumFinEquiv.injective e))
    (fun i _ hj ↦ h _ _ (fun he ↦ hj (second_range.mpr (le_of_not_gt
      (fun h₁ ↦ not_lt.mpr (le_second i) (he.mpr h₁))))))

/-- The compact morphism determined by the defining comodules of the two rows. -/
def coordinate : 𝒜 →ₐc[ℂ] B :=
  letI := (top_group hT h).comodule
  letI := (bot_group hT h).comodule
  CompactFactor.matrixQuotient (B := B) G.coords.compact
    (Pi.basisFun ℂ (Fin p)) (Pi.basisFun ℂ (Fin q))

theorem coordinate_entry (i j) :
    coordinate hT h G (G.coords.compactCoordinateMatrix i j) = T i j := by
  let := (top_group hT h).comodule
  let := (bot_group hT h).comodule
  by_cases e : i.val < p ↔ j.val < p
  · by_cases hi : i.val < p
    · obtain ⟨b,rfl⟩ := first_range.mpr (e.mp hi)
      obtain ⟨a,rfl⟩ := first_range.mpr hi
      rw [top,coordinate,CompactFactor.matrixQuotient_top,(top_group hT h).coefficients,Matrix.submatrix_apply]
    obtain ⟨b,rfl⟩ := second_range.mpr (not_lt.mp (e.not.mp hi))
    obtain ⟨a,rfl⟩ := second_range.mpr (not_lt.mp hi)
    rw [bot,coordinate,CompactFactor.matrixQuotient_bottom,(bot_group hT h).coefficients,Matrix.submatrix_apply]
  rw [unitary G _ _ e,h _ _ e,map_zero]

end Rows

end Upq.Aq

end

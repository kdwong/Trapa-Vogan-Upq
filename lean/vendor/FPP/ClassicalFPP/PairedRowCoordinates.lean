import ClassicalFPP.PairedMatrixRoots
import ClassicalFPP.SectionSixPairedBasis

/-! Roots of the orthogonal Lie algebra in paired coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSix

def pairedWeightDifferences {J V : Type*} [AddCommGroup V] (opp : J → J) (w : J → V) : Set V :=
  {ν | ∃ i j, i ≠ opp j ∧ ν ≠ 0 ∧ ν = w i - w j}

theorem pairedWeightDifferences_reindex {J K V : Type*} [AddCommGroup V]
    (opp : J → J) (op' : K → K) (e : J ≃ K) (hop : ∀ i, e (opp i) = op' (e i))
    (w : J → V) (w' : K → V) (hw : ∀ i, w' (e i) = w i) :
    pairedWeightDifferences opp w = pairedWeightDifferences op' w' := by
  ext ν
  constructor
  · rintro ⟨i, j, hij, hν, he⟩
    refine ⟨e i, e j, ?_, hν, ?_⟩
    · intro h
      exact hij (e.injective (h.trans (hop j).symm))
    · simpa only [hw] using he
  · rintro ⟨i, j, hij, hν, he⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    refine ⟨i, j, ?_, hν, ?_⟩
    · intro h
      exact hij (by rw [h, hop])
    · simpa only [hw] using he

theorem range_root_of_paired_matrix_equiv {M J : Type*} [LieRing M] [LieAlgebra ℂ M]
    [FiniteDimensional ℂ M] [Fintype J] [DecidableEq J]
    (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
    (opp : J → J) (ho : Function.Involutive opp)
    (F : M ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (w : J → Module.Dual ℂ h) (hdiag : ∀ T : h, (F T.val).val = Matrix.diagonal (fun i ↦ w i T)) :
    Set.range (fun α : h.root ↦ α.val.toLinear) = pairedWeightDifferences opp w := by
  have he := compactRoot_range_eq_matrix_differences h opp ho (fun _ ↦ true) F.toLieHom F.injective w hdiag
    (fun X ↦ by ext i j; simp [matrixTheta, rowSign])
    (fun i j _ ↦ ⟨F.symm (orthogonalPairingRootVector opp ho i j), F.apply_symm_apply _⟩)
  rw [he]
  ext ν
  constructor
  · rintro ⟨i, j, _, hij, hn, hv⟩
    exact ⟨i, j, hij, hn, hv⟩
  · rintro ⟨i, j, hij, hn, hv⟩
    exact ⟨i, j, rfl, hij, hn, hv⟩

def compactRowCartanWeight {E I V : Type*} [AddCommGroup V] (e : I → V) :
    CompactRowIndex E I → V :=
  Sum.elim (fun _ ↦ 0) (Sum.elim e (fun i ↦ -e i))

/-- The nonzero signed coordinate roots of one compact orthogonal row. -/
def compactRowCoordinateRoots (E : Type*) {I V : Type*} [AddCommGroup V] (e : I → V) : Set V :=
  {ν | ν ≠ 0 ∧ ((Nonempty E ∧ ∃ i, ν = e i ∨ ν = -e i) ∨
    ∃ i j, i ≠ j ∧ (ν = e i - e j ∨ ν = e i + e j ∨ ν = -(e i + e j)))}

theorem compactRow_matrix_root_differences {E I V : Type*} [AddCommGroup V] (e : I → V) :
    {ν | ∃ i j : CompactRowIndex E I, i ≠ compactRowOpposite E I j ∧ ν ≠ 0 ∧
      ν = compactRowCartanWeight e i - compactRowCartanWeight e j} =
        compactRowCoordinateRoots E e := by
  ext ν
  constructor
  · rintro ⟨i, j, hop, hν, he⟩
    refine ⟨hν, ?_⟩
    rcases i with i | i | i <;> rcases j with j | j | j
    · exact (hν (by simpa [compactRowCartanWeight] using he)).elim
    · exact Or.inl ⟨⟨i⟩, j, Or.inr (by simpa [compactRowCartanWeight] using he)⟩
    · exact Or.inl ⟨⟨i⟩, j, Or.inl (by simpa [compactRowCartanWeight] using he)⟩
    · exact Or.inl ⟨⟨j⟩, i, Or.inl (by simpa [compactRowCartanWeight] using he)⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hν (by simpa [compactRowCartanWeight] using he)
      exact Or.inr ⟨i, j, hij, Or.inl (by simpa [compactRowCartanWeight] using he)⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hop rfl
      exact Or.inr ⟨i, j, hij, Or.inr (Or.inl (by simpa [compactRowCartanWeight] using he))⟩
    · exact Or.inl ⟨⟨j⟩, i, Or.inr (by simpa [compactRowCartanWeight] using he)⟩
    · have hij : i ≠ j := by
        rintro rfl
        exact hop rfl
      exact Or.inr ⟨i, j, hij, Or.inr (Or.inr (by
        simpa [compactRowCartanWeight, sub_eq_add_neg, add_comm] using he))⟩
    · have hij : j ≠ i := by
        rintro rfl
        exact hν (by simpa [compactRowCartanWeight] using he)
      exact Or.inr ⟨j, i, hij, Or.inl (by
        simpa [compactRowCartanWeight, sub_eq_add_neg, add_comm] using he)⟩
  · rintro ⟨hν, (⟨⟨a⟩, i, he | he⟩ | ⟨i, j, hij, he | he | he⟩)⟩
    · exact ⟨.inr (.inl i), .inl a, by simp [compactRowOpposite], hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inl a, .inr (.inl i), by simp [compactRowOpposite], hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inr (.inl i), .inr (.inl j), by simp [compactRowOpposite], hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inr (.inl i), .inr (.inr j), by simpa [compactRowOpposite] using hij, hν,
        by simpa [compactRowCartanWeight] using he⟩
    · exact ⟨.inr (.inr i), .inr (.inl j), by simpa [compactRowOpposite] using hij, hν,
        by simpa [compactRowCartanWeight, sub_eq_add_neg, add_comm] using he⟩

theorem compactRowCoordinateRoots_empty {E I V : Type*} [AddCommGroup V]
    [IsEmpty E] [Subsingleton I] (e : I → V) : compactRowCoordinateRoots E e = ∅ := by
  ext ν
  simp only [compactRowCoordinateRoots, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, (⟨hE, _⟩ | ⟨i, j, hij, _⟩)⟩
  · exact not_nonempty_iff.mpr inferInstance hE
  · exact hij (Subsingleton.elim i j)

theorem compactRowCoordinateRoots_reindex {E I J V : Type*} [AddCommGroup V]
    (f : I ≃ J) (v : J → V) :
    compactRowCoordinateRoots E (v ∘ f) = compactRowCoordinateRoots E v := by
  rw [← compactRow_matrix_root_differences (v ∘ f), ← compactRow_matrix_root_differences v]
  exact pairedWeightDifferences_reindex (compactRowOpposite E I) (compactRowOpposite E J)
    ((Equiv.refl E).sumCongr (f.sumCongr f))
    (by rintro (e | i | i) <;> rfl) (compactRowCartanWeight (v ∘ f)) (compactRowCartanWeight v)
    (by rintro (e | i | i) <;> rfl)

end ClassicalFPP.SectionSix

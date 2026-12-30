import ClassicalFPP.SectionSixExtremalRestriction

/-! The maximal grading eigenspace is an irreducible representation
of the degree-zero Levi algebra. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

def gradingCentralizer (H : L) : LieSubalgebra ℂ L where
  carrier := {X | ⁅H, X⁆ = 0}
  zero_mem' := lie_zero H
  add_mem' := by
    intro X Y hX hY
    change ⁅H, X + Y⁆ = 0
    change ⁅H, X⁆ = 0 at hX
    change ⁅H, Y⁆ = 0 at hY
    rw [lie_add, hX, hY, add_zero]
  smul_mem' := by
    intro c X hX
    change ⁅H, c • X⁆ = 0
    change ⁅H, X⁆ = 0 at hX
    rw [lie_smul, hX, smul_zero]
  lie_mem' := by
    intro X Y hX hY
    change ⁅H, ⁅X, Y⁆⁆ = 0
    change ⁅H, X⁆ = 0 at hX
    change ⁅H, Y⁆ = 0 at hY
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

def gradingEigenspace (l : LieSubalgebra ℂ L) (H : L) (z : ℂ)
    (hzero : ∀ X ∈ l, ⁅H, X⁆ = 0) : LieSubmodule ℂ l V :=
  { (LieModule.toEnd ℂ L V H).eigenspace z with
    lie_mem := by
      intro X w hw
      have he := Module.End.mem_eigenspace_iff.mp hw
      change ⁅H, w⁆ = z • w at he
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅H, ⁅(X : L), w⁆⁆ = z • ⁅(X : L), w⁆
      rw [leibniz_lie, hzero X X.property, zero_lie, zero_add, he, lie_smul] }

theorem positive_grading_annihilates_maximal_eigenspace
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re) (z : ℂ)
    (hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L V H).eigenspace t = ⊥)
    (X : L) (hX : X ∈ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (α j))
    (w : V) (hw : w ∈ (LieModule.toEnd ℂ L V H).eigenspace z) : ⁅X, w⁆ = 0 := by
  let f : L →ₗ[ℂ] V :=
    { toFun Y := ⁅Y, w⁆
      map_add' Y Z := add_lie Y Z w
      map_smul' c Y := smul_lie c Y w }
  have hle : (⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (α j)) ≤ LinearMap.ker f := by
    refine iSup_le fun j Y hY ↦ LinearMap.mem_ker.mpr ?_
    have hYH := Module.End.mem_eigenspace_iff.mp hY
    have hwH := Module.End.mem_eigenspace_iff.mp hw
    change ⁅H, Y⁆ = α j • Y at hYH
    change ⁅H, w⁆ = z • w at hwH
    have he : ⁅Y, w⁆ ∈ (LieModule.toEnd ℂ L V H).eigenspace (z + α j) := by
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅H, ⁅Y, w⁆⁆ = (z + α j) • ⁅Y, w⁆
      rw [leibniz_lie, hYH, hwH, smul_lie, lie_smul]
      module
    rw [hmax (z + α j) (by simp only [Complex.add_re]; linarith [hpos j])] at he
    exact he
  exact LinearMap.mem_ker.mp (hle hX)

/-- The Levi representation on a nonzero maximal grading eigenspace
is irreducible. The positive grading directions annihilate that eigenspace. -/
theorem maximal_eigenspace_levi_irreducible [LieModule.IsIrreducible ℂ L V]
    (n b l : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J P : Type*} (α : J → ℂ) (β : P → ℂ)
    (hneg : ∀ j, 0 < (α j).re) (hpos : ∀ p, 0 < (β p).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (hb : b.toSubmodule ≤ l.toSubmodule ⊔ ⨆ p, (LieModule.toEnd ℂ L L H).eigenspace (β p))
    (hzero : ∀ X ∈ l, ⁅H, X⁆ = 0) (z : ℂ)
    (hmax : ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ L V H).eigenspace t = ⊥)
    (hne : (LieModule.toEnd ℂ L V H).eigenspace z ≠ ⊥) :
    LieModule.IsIrreducible ℂ l (gradingEigenspace (V := V) l H z hzero) := by
  let W := gradingEigenspace (V := V) l H z hzero
  have hWne : W ≠ ⊥ := fun h ↦ hne (congrArg LieSubmodule.toSubmodule h)
  letI : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot ℂ l V).mpr hWne
  apply LieModule.IsIrreducible.mk
  intro N hN
  let A := N.map W.incl
  have hN' : N.toSubmodule ≠ ⊥ := fun h ↦ hN (LieSubmodule.toSubmodule_injective h)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN'
  have huA : (u : V) ∈ A := ⟨u, hu, rfl⟩
  have huval : (u : V) ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have hAne : A.toSubmodule ≠ ⊥ := by
    intro h
    have hz : (u : V) ∈ (⊥ : Submodule ℂ V) := h ▸ huA
    exact huval hz
  have hAWle : A ≤ W := LieSubmodule.map_incl_le
  have hAE : A.toSubmodule ≤ (LieModule.toEnd ℂ L V H).eigenspace z := fun _ h ↦ hAWle h
  have hbA : ∀ Y ∈ b, ∀ w ∈ A.toSubmodule, ⁅Y, w⁆ ∈ A.toSubmodule := by
    intro Y hY w hw
    obtain ⟨Yzero, hYzero, Ypos, hYpos, hsum⟩ := Submodule.mem_sup.mp (hb hY)
    rw [← hsum, add_lie,
      positive_grading_annihilates_maximal_eigenspace H β hpos z hmax Ypos hYpos w (hAE hw), add_zero]
    exact A.lie_mem (x := (⟨Yzero, hYzero⟩ : l)) hw
  have hEq := invariant_subspace_eq_extremal_eigenspace n b hspan H α hneg hn z A.toSubmodule hAne hAE hbA
  have hAW : A = W := LieSubmodule.toSubmodule_injective hEq
  apply LieSubmodule.map_injective_of_injective (f := W.incl) Subtype.coe_injective
  exact hAW.trans (LieSubmodule.map_incl_top W).symm

/-- A central element with a nonzero eigenvector has a single eigenvalue
on an irreducible Lie module. No finite-dimensionality assumption is needed. -/
theorem central_eigenspace_eq_top [LieModule.IsIrreducible ℂ L V]
    (C : L) (hC : ∀ X : L, ⁅C, X⁆ = 0) (c : ℂ)
    (v : V) (hv : v ≠ 0) (he : ⁅C, v⁆ = c • v) :
    (LieModule.toEnd ℂ L V C).eigenspace c = ⊤ := by
  let N : LieSubmodule ℂ L V :=
    { (LieModule.toEnd ℂ L V C).eigenspace c with
      lie_mem := by
        intro X w hw
        have hw' := Module.End.mem_eigenspace_iff.mp hw
        change ⁅C, w⁆ = c • w at hw'
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅C, ⁅X, w⁆⁆ = c • ⁅X, w⁆
        rw [leibniz_lie, hC, zero_lie, zero_add, hw', lie_smul] }
  have hvN : v ∈ N := Module.End.mem_eigenspace_iff.mpr he
  have hN : N ≠ ⊥ := by
    intro h
    exact hv (show v ∈ (⊥ : LieSubmodule ℂ L V) from h ▸ hvN)
  exact congrArg LieSubmodule.toSubmodule ((eq_bot_or_eq_top N).resolve_left hN)

/-- A central Levi direction has the same eigenvalue on the entire
irreducible grading eigenspace as on any of its nonzero eigenvectors. -/
theorem central_action_on_grading_eigenspace
    (l : LieSubalgebra ℂ L) (H : L) (z : ℂ)
    (hzero : ∀ X ∈ l, ⁅H, X⁆ = 0)
    (hirr : LieModule.IsIrreducible ℂ l (gradingEigenspace (V := V) l H z hzero))
    (C : L) (hCl : C ∈ l) (hC : ∀ X ∈ l, ⁅C, X⁆ = 0)
    (c : ℂ) (v : V) (hv : v ≠ 0)
    (hvH : v ∈ (LieModule.toEnd ℂ L V H).eigenspace z)
    (hvC : ⁅C, v⁆ = c • v) :
    ∀ w ∈ (LieModule.toEnd ℂ L V H).eigenspace z, ⁅C, w⁆ = c • w := by
  let W := gradingEigenspace (V := V) l H z hzero
  letI : LieModule.IsIrreducible ℂ l W := hirr
  let C' : l := ⟨C, hCl⟩
  have hcentral : ∀ X : l, ⁅C', X⁆ = 0 := by
    intro X
    exact Subtype.ext (hC X X.property)
  have hv' : (⟨v, hvH⟩ : W) ≠ 0 := by
    intro h
    exact hv (congrArg Subtype.val h)
  have he : ⁅C', (⟨v, hvH⟩ : W)⁆ = c • (⟨v, hvH⟩ : W) := Subtype.ext hvC
  have htop := central_eigenspace_eq_top C' hcentral c (⟨v, hvH⟩ : W) hv' he
  intro w hw
  have hw' : (⟨w, hw⟩ : W) ∈ (LieModule.toEnd ℂ l W C').eigenspace c := by
    rw [htop]
    exact Submodule.mem_top
  exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw')

end ClassicalFPP.SectionSix

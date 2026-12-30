import ClassicalFPP.FilteredExactness
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

namespace ClassicalFPP

variable {k ι V : Type*} [Field k] [AddCommGroup V] [Module k V] (d : ι → ℕ)

/-- The functions supported on indices of degree at most the given bound. -/
def finsuppDegreeBound (p : ℕ) : Submodule k (ι →₀ V) :=
  Finsupp.supported V k {i | d i ≤ p}

/-- The functions supported on indices of the prescribed degree. -/
def finsuppDegreePiece (p : ℕ) : Submodule k (ι →₀ V) :=
  Finsupp.supported V k {i | d i = p}

/-- Projection to a fixed degree, retaining its original indices. -/
def finsuppDegreeProjection (p : ℕ) : (ι →₀ V) →ₗ[k] (ι →₀ V) := by
  classical
  refine { toFun := Finsupp.filter (fun i ↦ d i = p), map_add' := ?_, map_smul' := ?_ }
  · intro f g
    ext i
    by_cases h : d i = p <;> simp [h]
  · intro r f
    ext i
    by_cases h : d i = p <;> simp [h]

@[simp] theorem finsuppDegreeProjection_apply (p : ℕ) (f : ι →₀ V) (i : ι) :
    finsuppDegreeProjection (k := k) d p f i = (if d i = p then f i else 0) := by
  classical
  exact Finsupp.filter_apply _ _ _

private def degreeQuotientMap (p : ℕ) :
    finsuppDegreeBound (k := k) (V := V) d (p + 1) →ₗ[k] finsuppDegreePiece (k := k) (V := V) d (p + 1) :=
  ((finsuppDegreeProjection d (p + 1)).comp (finsuppDegreeBound (k := k) (V := V) d (p + 1)).subtype).codRestrict _
    (fun f ↦ (Finsupp.mem_supported' k _).mpr (fun i hi ↦ by
      change d i ≠ p + 1 at hi
      simp only [LinearMap.comp_apply, finsuppDegreeProjection_apply, if_neg hi]))

private theorem degreeQuotientMap_ker (p : ℕ) :
    LinearMap.ker (degreeQuotientMap (k := k) (V := V) d p) =
      (finsuppDegreeBound (k := k) (V := V) d p).comap (finsuppDegreeBound (k := k) (V := V) d (p + 1)).subtype := by
  classical
  ext f
  change degreeQuotientMap (k := k) (V := V) d p f = 0 ↔ (f : ι →₀ V) ∈ finsuppDegreeBound (k := k) (V := V) d p
  change _ ↔ (f : ι →₀ V) ∈ Finsupp.supported V k {i | d i ≤ p}
  rw [Finsupp.mem_supported']
  constructor
  · intro hf i hi
    change ¬ d i ≤ p at hi
    by_cases h : d i = p + 1
    · have he := congrArg (fun y : finsuppDegreePiece (k := k) (V := V) d (p + 1) ↦ (y : ι →₀ V) i) hf
      change finsuppDegreeProjection (k := k) d (p + 1) (f : ι →₀ V) i = 0 at he
      simpa only [finsuppDegreeProjection_apply, if_pos h] using he
    · exact (Finsupp.mem_supported' k (f : ι →₀ V)).mp f.property i (by change ¬ d i ≤ p + 1; omega)
  · intro hf
    apply Subtype.ext
    ext i
    change finsuppDegreeProjection (k := k) d (p + 1) (f : ι →₀ V) i = 0
    by_cases h : d i = p + 1
    · rw [finsuppDegreeProjection_apply, if_pos h]
      exact hf i (by change ¬ d i ≤ p; omega)
    · exact by rw [finsuppDegreeProjection_apply, if_neg h]

private theorem degreeQuotientMap_surjective (p : ℕ) :
    Function.Surjective (degreeQuotientMap (k := k) (V := V) d p) := by
  classical
  intro y
  have hy := (Finsupp.mem_supported' k (y : ι →₀ V)).mp y.property
  have h : (y : ι →₀ V) ∈ finsuppDegreeBound (k := k) (V := V) d (p + 1) := by
    apply (Finsupp.mem_supported' k _).mpr
    intro i hi
    exact hy i (by change d i ≠ p + 1; exact fun he ↦ hi (le_of_eq he))
  refine ⟨⟨y, h⟩, Subtype.ext ?_⟩
  ext i
  change finsuppDegreeProjection (k := k) d (p + 1) (y : ι →₀ V) i = (y : ι →₀ V) i
  by_cases he : d i = p + 1
  · rw [finsuppDegreeProjection_apply, if_pos he]
  · rw [finsuppDegreeProjection_apply, if_neg he, hy i he]

/-- A successive quotient of the degree filtration is the corresponding homogeneous piece. -/
def finsuppDegreeQuotientEquiv (p : ℕ) :
    FiltrationSuccessor (finsuppDegreeBound (k := k) (V := V) d) p ≃ₗ[k] finsuppDegreePiece (k := k) (V := V) d (p + 1) :=
  (Submodule.quotEquivOfEq _ _ (degreeQuotientMap_ker (k := k) (V := V) d p).symm).trans
    ((degreeQuotientMap (k := k) (V := V) d p).quotKerEquivOfSurjective (degreeQuotientMap_surjective d p))

@[simp] theorem finsuppDegreeQuotientEquiv_mk (p : ℕ) (f : finsuppDegreeBound (k := k) (V := V) d (p + 1)) :
    (finsuppDegreeQuotientEquiv (k := k) (V := V) d p (Submodule.Quotient.mk f) : ι →₀ V) =
      finsuppDegreeProjection (k := k) d (p + 1) (f : ι →₀ V) := rfl



theorem finsuppDegreeProjection_of_mem_piece {p : ℕ} {f : ι →₀ V}
    (hf : f ∈ finsuppDegreePiece (k := k) d p) :
    finsuppDegreeProjection (k := k) d p f = f := by
  classical
  ext i
  by_cases h : d i = p
  · rw [finsuppDegreeProjection_apply, if_pos h]
  · rw [finsuppDegreeProjection_apply, if_neg h, (Finsupp.mem_supported' k f).mp hf i h]

theorem finsuppDegreeProjection_eq_zero_of_mem_bound {p : ℕ} {f : ι →₀ V}
    (hf : f ∈ finsuppDegreeBound (k := k) d p) :
    finsuppDegreeProjection (k := k) d (p + 1) f = 0 := by
  classical
  ext i
  by_cases h : d i = p + 1
  · rw [finsuppDegreeProjection_apply, if_pos h, Finsupp.zero_apply]
    exact (Finsupp.mem_supported' k f).mp hf i (by change ¬ d i ≤ p; omega)
  · rw [finsuppDegreeProjection_apply, if_neg h, Finsupp.zero_apply]

section Congruence

variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A linear isomorphism preserving a filtration induces isomorphisms of its successive quotients. -/
def filtrationSuccessorCongr (E : X ≃ₗ[k] Y) (F : ℕ → Submodule k X) (G : ℕ → Submodule k Y)
    (h : ∀ p, (F p).map E.toLinearMap = G p) (p : ℕ) :
    FiltrationSuccessor F p ≃ₗ[k] FiltrationSuccessor G p := by
  let T := E.ofSubmodules (F (p + 1)) (G (p + 1)) (h _)
  have hT : ((F p).comap (F (p + 1)).subtype).map T.toLinearMap =
      (G p).comap (G (p + 1)).subtype := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change E (y : X) ∈ G p
      rw [← h p]
      exact Submodule.mem_map_of_mem hy
    · intro hx
      change (x : Y) ∈ G p at hx
      rw [← h p] at hx
      obtain ⟨z, hz, hz'⟩ := hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      change (T.symm x : X) ∈ F p
      have e : E (T.symm x : X) = E z :=
        (congrArg Subtype.val (T.apply_symm_apply x)).trans hz'.symm
      rw [E.injective e]
      exact hz
  exact Submodule.Quotient.equiv _ _ T hT

@[simp] theorem filtrationSuccessorCongr_mk (E : X ≃ₗ[k] Y) (F : ℕ → Submodule k X) (G : ℕ → Submodule k Y)
    (h : ∀ p, (F p).map E.toLinearMap = G p) (p : ℕ) (z : F (p + 1)) :
    filtrationSuccessorCongr E F G h p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (E.ofSubmodules (F (p + 1)) (G (p + 1)) (h _) z) := rfl

end Congruence

end ClassicalFPP

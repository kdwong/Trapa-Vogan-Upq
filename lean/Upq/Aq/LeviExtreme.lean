import Upq.Aq.LeviSimple
import Upq.Aq.BoundedInduction

/-! # A highest coefficient of any simple finite-dimensional Levi representation -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : P.levi →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ι : Type} (b : Module.Basis ι ℂ V) (w : ι → Fin (p+q) → ℤ)
  (hw : ∀ i j, ρ (P.diagonal i) (b j) = (w j i:ℂ) • b j)

include hw in
theorem score_orthogonal (k j : ι) (a d : Fin (p+q))
    (hh : score (w k) - score (w j) - ((a.val:ℤ) - d.val) ≠ 0) :
    b.coord k (ρ (P.matrixUnit a d) (b j)) = 0 := by
  let E := ρ (P.matrixUnit a d)
  let D := ρ (scoring P)
  have he := ρ.map_lie (scoring P) (P.matrixUnit a d)
  rw [scoring,diagonal_root,map_smul,LieRing.of_associative_ring_bracket] at he
  have h := congrArg (b.coord k) (DFunLike.congr_fun he (b j))
  change b.coord k (((a.val:ℂ) - d.val) • E (b j)) =
    b.coord k (D (E (b j)) - E (D (b j))) at h
  have hD : ∀ i, D (b i) = (score (w i):ℂ) • b i := scoring_apply b w hw
  rw [map_sub,coordinate_dual b _ _ hD,hD,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at h
  apply (mul_eq_zero.mp (show ((score (w k):ℂ) - score (w j) - (a.val - (d.val:ℂ))) *
    b.coord k (E (b j)) = 0 by linear_combination -h)).resolve_left
  exact_mod_cast hh

include hw in
theorem extreme_annihilates (k : ι) (hk : ∀ j, score (w j) ≤ score (w k))
    (a d : Fin (p+q)) (had : a < d) (v : V) :
    b.coord k (ρ (P.matrixUnit a d) v) = 0 := by
  let E := ρ (P.matrixUnit a d)
  suffices (b.coord k).comp E = 0 from LinearMap.congr_fun this v
  apply b.ext
  intro j
  exact score_orthogonal b w hw k j a d (by have := hk j; omega)

include hw in
theorem extreme_vector (k : ι) (hk : ∀ j, score (w j) ≤ score (w k))
    (a d : Fin (p+q)) (had : d < a) :
    ρ (P.matrixUnit a d) (b k) = 0 := by
  apply b.repr.injective
  ext j
  rw [map_zero,Finsupp.zero_apply]
  exact score_orthogonal b w hw j k a d (by have := hk j; omega)

include hw in
theorem NoProper.top [FiniteDimensional ℂ V] [Nontrivial V]
    (h : NoProper P ρ) (k : ι) (hk : ∀ j, score (w j) ≤ score (w k)) :
    TopFor P (Equiv.refl _) (fun i ↦ (i.val:ℤ)) (w k) ρ := by
  have hc : b.coord k (b k) = 1 := by simp
  refine ⟨b k,b.coord k,⟨hc,?_⟩,?_,?_⟩
  · intro A hA v
    obtain ⟨s,hs⟩ := h.scalar A (fun i j ↦ hA (i,j))
    rw [hs,hs,map_smul,hc,smul_eq_mul,mul_one]
  · intro i j hij
    exact extreme_annihilates b w hw k hk i j (Fin.mk_lt_mk.mpr (Int.ofNat_lt.mp hij))
  intro i v
  have he : P.matrixUnit i i = P.diagonal i := by rw [Parabolic.matrixUnit,dif_pos rfl]; rfl
  rw [Equiv.refl_apply,he]
  exact coordinate_dual b _ _ (hw i) k v

theorem euler_of_simple (Z : Representations.{0} P.pair) [FiniteDimensional ℂ Z.V]
    [Nontrivial Z.V] (h : NoProper P (P.normalized Z)) : ∃ A, HasEuler P Z A := by
  obtain ⟨s,b,w,hw⟩ := normalized_basis P Z
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  have : Nonempty s := b.index_nonempty
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j ↦ score (w j)) univ_nonempty
  obtain ⟨a,ha⟩ := h.grade
  let e := Equiv.refl (Fin (p+q))
  let r := fun i : Fin (p+q) ↦ (i.val:ℤ)
  let c := labels (blockAt P e)
  have hr : chamber c r r := by
    refine ⟨fun i j he ↦ Fin.ext ?_,fun _ _ _ h ↦ h⟩
    have : (i.val:ℤ) = j.val := congrArg Prod.snd he
    exact_mod_cast this
  refine has_euler_of_spectrum P Z inferInstance a ha (enum (w k + chamberShift c r))
    (normalized_spectrum P e hr Z ?_)
  rw [show c = labels (blockAt P e) from rfl,add_sub_cancel_right]
  exact h.top b w hw k (fun j ↦ hk j (mem_univ _))

end Upq.Aq.Pf.WeylTensor
end

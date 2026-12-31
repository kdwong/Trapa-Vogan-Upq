import Upq.CompactReciprocity
import Upq.OppositionForm
import Upq.NormalizedFlag

/-! # Normalized real induction on a common compact representation -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Upq.Picture
open Angular Angular.Order
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n}

def ordered (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Signed n :=
  (List.finRange n).map (fun k ↦ (σ k,ν (σ k)))

theorem index_perm (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (indices (ordered ν σ)).Perm (List.finRange n) := by
  have he : indices (ordered ν σ) = (List.finRange n).map σ := by
    rw [indices,ordered,List.map_map]
    rfl
  rw [he]
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)).mpr
  intro i
  exact ⟨fun _ ↦ List.mem_finRange i,fun _ ↦ List.mem_map.mpr
    ⟨σ.symm i,List.mem_finRange _,Equiv.apply_symm_apply _ _⟩⟩

/-- The Lie actions at the different parameters have the same restriction
to the compact group. Only lists with each label occurring once are used. -/
structure InductionSpace (G : UnitaryPair p n) (T : Representations.{0} G.pair) where
  lie : Signed n → G.g →ₗ⁅ℂ⁆ Module.End ℂ T.V
  compatible : ∀ s, G.pair.Compatible T.coaction (lie s)

namespace InductionSpace
variable (P : InductionSpace G T)

abbrev actions : Actions G T := fun s Z ↦ P.lie s Z

abbrev member (s : Signed n) : Representations.{0} G.pair :=
  Representations.ofCoefficients (ModuleCat.of ℂ T.V) (P.lie s) T.coaction (P.compatible s)

theorem coaction (s : Signed n) : (P.member s).coaction = T.coaction :=
  Representations.coaction_ofCoefficients _ _ _ _

theorem diagonal (s : Signed n) (i j : Index p n) (h : sign i = sign j) :
    G.units (P.member s) i j = G.units T i j := by
  rw [G.agreement _ _ _ h,G.agreement T _ _ h,P.coaction]
  rfl

theorem lower (s : Signed n) {L : Space n} {S : L.V →ₗ[ℂ] T.V} :
    LowerMap L (G.units (P.member s)) S ↔ LowerMap L (G.units T) S := by
  have he : Compact.diagonalUnits (G.units (P.member s)) = Compact.diagonalUnits (G.units T) :=
    funext fun ⟨⟨i,j⟩,h⟩ ↦ P.diagonal s i j h
  unfold LowerMap Compact.Intertwines
  rw [he]
  rfl

theorem compact (s : Signed n) {a : Axes p n} {ev : T.V →ₗ[ℂ] ℂ}
    (h : a.CompactInduction (G.units T) γ ev) :
    a.CompactInduction (G.units (P.member s)) γ ev := by
  refine ⟨⟨fun i v ↦ ?_,fun k l v ↦ ?_⟩,?_⟩
  · unfold Axes.H Axes.D
    rw [P.diagonal _ _ _ rfl,P.diagonal _ _ _ rfl]
    exact h.1.1 i v
  · rw [P.diagonal s (.inl (a.extra k)) (.inl (a.extra l)) rfl]
    exact h.1.2 k l v
  · have he : Compact.diagonalUnits (G.units (P.member s)) = Compact.diagonalUnits (G.units T) :=
      funext fun ⟨⟨i,j⟩,h⟩ ↦ P.diagonal s i j h
    unfold Compact.Intertwines
    rw [he]
    exact h.2

def picture (s : Signed n) (C : Picture G T γ) : Picture G (P.member s) γ :=
  ⟨C.ev,C.metric,C.positive⟩

theorem averaged (s : Signed n) {C : Picture G T γ} (h : C.Averaged) :
    (P.picture s C).Averaged := by
  have he : (P.picture s C).value = C.value := by
    funext v k
    unfold value
    rw [P.coaction]
    rfl
  obtain ⟨μ,hμ,h⟩ := h
  refine ⟨μ,hμ,fun x y ↦ ?_⟩
  rw [he]
  exact h x y

theorem carries (s t : Signed n) {J : Module.End ℂ T.V}
    (h : ∀ Z x, J (P.lie s Z x) = P.lie t Z (J x)) :
    Carries G T P.actions s t J := by
  have hu : Compact.Intertwines (G.units T) (G.units T) J := by
    rintro ⟨⟨i,j⟩,e⟩ v
    change J (G.units T i j v) = G.units T i j (J v)
    have hl : J (G.units (P.member s) i j v) = G.units (P.member t) i j (J v) := h _ _
    rwa [P.diagonal s i j e,P.diagonal t i j e] at hl
  refine ⟨h,fun k x ↦ ?_,hu⟩
  symm
  apply atPoint_natural
  apply G.colinear
  intro ij v
  simpa only [Compact.diagonalUnits,← G.agreement T _ _ ij.property] using hu ij v

end InductionSpace
end Upq.Picture
end

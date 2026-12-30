import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalComoduleProduct
import SharedGK.Subquotients.FiniteSources

noncomputable section

open Representation WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule

namespace ClassicalFPP

universe u

variable {C M K : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup M] [Module ℂ M] [Group K]
  (c : TauCeti.Comodule ℂ C M) (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k => (ε k).ofConv)
  (h : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (d : TauCeti.Comodule ℂ C T), letI := d; letI := c;
      Module.Finite ℂ (Hom ℂ C T M))

set_option quotPrecheck false in
local notation "ρ" => (pointRepresentation c).comp ε

include hε h in
private theorem finite_pointHom_of_irreducible
    (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ K T) [IsIrreducible τ] :
    Module.Finite ℂ (IntertwiningMap τ ρ) := by
  classical
  rcases subsingleton_or_nontrivial (IntertwiningMap τ ρ) with hs | hs
  · let := hs
    infer_instance
  obtain ⟨f, hf₀⟩ := exists_ne (0 : IntertwiningMap τ ρ)
  have hf : Function.Injective f := by
    rcases (IntertwiningMap.equivLinearMapAsModule τ ρ f).injective_or_eq_zero with hi | hz
    · exact hi
    · apply False.elim
      apply hf₀
      apply IntertwiningMap.ext
      exact LinearMap.ext fun v => LinearMap.congr_fun hz (τ.asModuleEquiv.symm v)
  let S := subcomoduleOfSeparatingPoints (fun k => (ε k).ofConv) hε c f.toLinearMap.range
    (fun k v hv => by
      obtain ⟨t, rfl⟩ := hv
      exact ⟨τ k t, f.isIntertwining _ _ k t⟩)
  let E : T ≃ₗ[ℂ] S := LinearEquiv.ofInjective f.toLinearMap hf
  let d := transport S.instComodule E
  let _ := c
  let _ := d
  let F : Hom ℂ C T M := S.subtype.comp (transportHom S.instComodule E)
  have he : (pointRepresentation d).comp ε = τ := by
    apply MonoidHom.ext
    intro k
    apply LinearMap.ext
    intro t
    apply hf
    change F (atPoint (ε k).ofConv d t) = f (τ k t)
    exact (atPoint_natural (ε k).ofConv F.toLinearMap F.map_coact t).symm.trans
      (f.isIntertwining _ _ k t).symm
  let : Module.Finite ℂ (Hom ℂ C T M) := h T d
  rw [← he]
  exact Module.Finite.equiv (restrictionHomEquiv ε hε d c)

include hε h in
/-- Rational finite multiplicities bound intertwiners from every finite-dimensional
representation on separating points, without presupposing a coaction on the source. -/
theorem finite_pointHom_of_rational_finiteMultiplicity
    (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ K T) : Module.Finite ℂ (IntertwiningMap τ ρ) := by
  classical
  suffices H : ∀ n (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T],
      Module.finrank ℂ T = n → ∀ τ : Representation ℂ K T,
        Module.Finite ℂ (IntertwiningMap τ ρ) from H _ T rfl τ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ _ hn τ
    rcases subsingleton_or_nontrivial T with hT | hT
    · let : Subsingleton (IntertwiningMap τ ρ) := ⟨fun f g => by
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        rw [Subsingleton.elim v 0]
        simp⟩
      infer_instance
    by_cases hirr : IsIrreducible τ
    · let := hirr
      exact finite_pointHom_of_irreducible c ε hε h T τ
    obtain ⟨T₀, hTb, hTt⟩ : ∃ S : Subrepresentation τ, S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! h'
      let : Nontrivial (Subrepresentation τ) := ⟨⟨⊤, ⊥,
        fun e => top_ne_bot (congrArg Subrepresentation.toSubmodule e)⟩⟩
      exact hirr (IsSimpleOrder.of_forall_eq_top h')
    let S := T₀.toSubmodule
    have hSb : S ≠ ⊥ := fun e => hTb (Subrepresentation.toSubmodule_injective e)
    have hSt : S ≠ ⊤ := fun e => hTt (Subrepresentation.toSubmodule_injective e)
    let τS := T₀.toRepresentation
    let τQ := τ.quotient S (fun k _ hv => T₀.apply_mem_toSubmodule k hv)
    let j : IntertwiningMap τS τ := ⟨S.subtype, fun _ => by ext; rfl⟩
    let q : IntertwiningMap τ τQ := ⟨S.mkQ, fun _ => by ext; rfl⟩
    have hsdim : Module.finrank ℂ S < n := hn ▸ Submodule.finrank_lt hSt
    have hqdim : Module.finrank ℂ (T ⧸ S) < n := by
      have hspos : 0 < Module.finrank ℂ S :=
        (Module.finrank_pos_iff_of_free (R := ℂ) (M := S)).mpr
          (S.nontrivial_iff_ne_bot.mpr hSb)
      have hsum := S.finrank_quotient_add_finrank
      omega
    let : Module.Finite ℂ (IntertwiningMap τS ρ) := ih _ hsdim S rfl τS
    let : Module.Finite ℂ (IntertwiningMap τQ ρ) := ih _ hqdim (T ⧸ S) rfl τQ
    let res : IntertwiningMap τ ρ →ₗ[ℂ] IntertwiningMap τS ρ :=
      (IntertwiningMap.llcomp τS τ ρ).flip j
    let pull : IntertwiningMap τQ ρ →ₗ[ℂ] IntertwiningMap τ ρ :=
      (IntertwiningMap.llcomp τ τQ ρ).flip q
    apply Module.Finite.of_exact (f := pull) (g := res.rangeRestrict)
      ?_ res.surjective_rangeRestrict
    apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    · ext f s
      change f (S.mkQ s.val) = 0
      rw [show S.mkQ s.val = 0 from (Submodule.Quotient.mk_eq_zero S).mpr s.property, map_zero]
    · intro f hf
      have hfs : S ≤ f.toLinearMap.ker := by
        intro v hv
        exact DFunLike.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hf)) ⟨v, hv⟩
      let g : IntertwiningMap τQ ρ :=
        ⟨S.liftQ f.toLinearMap hfs, fun k => by
          apply S.quot_hom_ext
          intro v
          exact f.isIntertwining τ ρ k v⟩
      exact ⟨g, by ext v; rfl⟩

end ClassicalFPP

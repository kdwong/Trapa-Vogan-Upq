import ClassicalFPP.IsotypicRestriction
import ClassicalFPP.LanglandsImageSigns
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open Representation
open scoped TensorProduct InnerProductSpace MonoidAlgebra ComplexConjugate

namespace ClassicalFPP

variable {K F V : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F] [AddCommGroup V] [Module ℂ V]

/-- One equivariant projection onto the full isotypic space is self-adjoint
for every invariant sesquilinear form. -/
theorem exists_sesquilinear_isotypic_projection
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (b₀ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (h₀ : b₀.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < (b₀ x x).re)
    (hinv₀ : ∀ k x y, b₀ (τ k x) (τ k y) = b₀ x y) :
    ∃ p : ρ.IntertwiningMap (isotypicSubrepresentation τ ρ).toRepresentation,
      (∀ x : isotypic τ ρ, p x = x) ∧
      ∀ (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ),
        (∀ k x y, b (ρ k x) (ρ k y) = b x y) →
        ∀ x y, b (p x) y = b x (p y) := by
  let W := isotypicSubrepresentation τ ρ
  obtain ⟨C, hC⟩ := exists_isCompl W
  have htop : isotypic τ ρ ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have hc : IsCompl (isotypic τ ρ) C.toSubmodule :=
    ⟨by rw [disjoint_iff]; exact congrArg Subrepresentation.toSubmodule (disjoint_iff.mp hC.disjoint),
      codisjoint_iff.mpr htop⟩
  let r := (isotypic τ ρ).projectionOnto C.toSubmodule hc
  have hleft (x : V) (hx : x ∈ isotypic τ ρ) : (r x : V) = x := by
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hc hx)
  have hright (x : V) (hx : x ∈ C.toSubmodule) : r x = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr hx
  let p : ρ.IntertwiningMap W.toRepresentation :=
    ⟨r, fun k ↦ LinearMap.ext fun x ↦ by
      have hmem : x ∈ isotypic τ ρ ⊔ C.toSubmodule := htop ▸ Submodule.mem_top
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
      apply Subtype.ext
      change (r (ρ k (x + y)) : V) = ρ k (r (x + y) : V)
      simp only [map_add, hright y hy, hright (ρ k y) (C.apply_mem_toSubmodule k hy),
        add_zero, hleft x hx, hleft (ρ k x) (W.apply_mem_toSubmodule k hx)]⟩
  refine ⟨p, Submodule.projectionOnto_apply_left hc, ?_⟩
  intro b hb x y
  change b (r x) y = b x (r y)
  have hz (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ k v w, B (ρ k v) (ρ k w) = B v w)
      (v w : V) : B (v - (r v : V)) (r w) = 0 :=
    disjoint_isotypic_pairing_zero τ ρ b₀ h₀ hpos hinv₀ B hB C hC.disjoint.symm
      ⟨v - (r v : V), Submodule.sub_projection_mem hc v⟩ (r w) (r w).property
  have h₁ : b x (r y) = b (r x) (r y) :=
    sub_eq_zero.mp (by simpa only [map_sub, LinearMap.sub_apply] using hz b hb x y)
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ conj (b w v))
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (b w (c • v)) = conj c * conj (b w v)
        rw [map_smul, smul_eq_mul, map_mul])
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (b (c • w) v) = c * conj (b w v)
        rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj])
  have hB (k : K) (v w : V) : B (ρ k v) (ρ k w) = B v w :=
    congrArg (starRingEnd ℂ) (hb k w v)
  have h₂ : b (r x) y = b (r x) (r y) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (starRingEnd ℂ).injective
    change B (y - (r y : V)) (r x) = (starRingEnd ℂ) 0
    rw [map_zero]
    exact hz B hB y x
  exact h₂.trans h₁.symm

/-- One equivariant projection onto the full isotypic space is self-adjoint
for every invariant Hermitian form, including a degenerate pullback. -/
theorem exists_hermitian_isotypic_projection
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (b₀ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (h₀ : b₀.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < (b₀ x x).re)
    (hinv₀ : ∀ k x y, b₀ (τ k x) (τ k y) = b₀ x y) :
    ∃ p : ρ.IntertwiningMap (isotypicSubrepresentation τ ρ).toRepresentation,
      (∀ x : isotypic τ ρ, p x = x) ∧
      ∀ (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ), b.IsSymm →
        (∀ k x y, b (ρ k x) (ρ k y) = b x y) →
        ∀ x y, b (p x) y = b x (p y) := by
  obtain ⟨p, hp, h⟩ := exists_sesquilinear_isotypic_projection τ ρ b₀ h₀ hpos hinv₀
  exact ⟨p, hp, fun b _ hb ↦ h b hb⟩

/-- An equivariant retraction onto a full isotypic space commutes with
intertwiners into a space with a separating invariant Hermitian form and its
self-adjoint isotypic projection. In particular this applies to inclusions
of subrepresentations and to the selected quotient map. -/
theorem hermitian_isotypic_projection_natural
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (η : Representation ℂ K X)
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (b₀ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (h₀ : b₀.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < (b₀ x x).re)
    (hinv₀ : ∀ k x y, b₀ (τ k x) (τ k y) = b₀ x y)
    (p : ρ.IntertwiningMap (isotypicSubrepresentation τ ρ).toRepresentation)
    (hp : ∀ x : isotypic τ ρ, p x = x)
    (q : ρ.IntertwiningMap η) (r : X →ₗ[ℂ] isotypic τ η)
    (hr : ∀ y : isotypic τ η, r y = y)
    (H : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ) (hl : H.SeparatingLeft)
    (hH : ∀ k x y, H (η k x) (η k y) = H x y)
    (ho : ∀ x y, H (r x) y = H x (r y)) (x : V) :
    (r (q x) : X) = q (p x) := by
  let C := p.ker
  have hC : Disjoint C (isotypicSubrepresentation τ ρ) := by
    rw [disjoint_iff]
    apply le_bot_iff.mp
    intro v hv
    have hz : p v = 0 := hv.1
    have he := hp ⟨v, hv.2⟩
    rw [hz] at he
    exact (congrArg Subtype.val he).symm
  let : Subsingleton (C.toRepresentation.IntertwiningMap τ) :=
    ⟨fun f g ↦ (intertwiner_eq_zero_of_disjoint_isotypic τ ρ C hC f).trans
      (intertwiner_eq_zero_of_disjoint_isotypic τ ρ C hC g).symm⟩
  have hz (v : C.toSubmodule) (y : isotypic τ η) : H (q v) y = 0 := by
    obtain ⟨s, hh⟩ := y.property
    rw [← hh]
    clear hh y
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, add_zero]
    | tmul f u =>
      let B : C.toSubmodule →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ :=
        (H.compl₂ f.toLinearMap).comp (q.toLinearMap.comp C.toSubmodule.subtype)
      apply invariant_pairing_zero_of_positive_reference C.toRepresentation τ b₀ h₀ hpos hinv₀ B
        (fun k v u ↦ ?_) v u
      change H (q (ρ k v.val)) (f (τ k u)) = H (q v.val) (f u)
      rw [q.isIntertwining, f.isIntertwining, hH]
  have hker : p (x - (p x : V)) = 0 := by rw [map_sub, hp (p x), sub_self]
  have hv : r (q (x - (p x : V))) = 0 := by
    apply Subtype.ext
    apply hl
    intro y
    rw [ho]
    exact hz ⟨x - (p x : V), hker⟩ (r y)
  have he : r (q x) = r (q (p x)) := sub_eq_zero.mp (by simpa only [map_sub] using hv)
  have hm : q (p x) ∈ isotypic τ η := intertwiner_mem_isotypic τ q (p x).property
  exact (congrArg Subtype.val he).trans (congrArg Subtype.val (hr ⟨_, hm⟩))


private theorem semisimple_subrepresentation
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ] (S : Subrepresentation ρ) :
    IsSemisimpleRepresentation S.toRepresentation := by
  let j : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  have : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mpr
    (IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ j) Subtype.val_injective)

/-- One orthogonal projection on the fixed compact representation restricts
to every subrepresentation in the family and induces the Hermitian projection
on its quotient. -/
theorem exists_compatible_hermitian_isotypic_projections
    {I V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {X : I → Type*} [∀ t, AddCommGroup (X t)] [∀ t, Module ℂ (X t)]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    [IsIrreducible τ] [IsSemisimpleRepresentation ρ]
    (b₀ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ) (h₀ : b₀.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < (b₀ x x).re)
    (hinv₀ : ∀ k x y, b₀ (τ k x) (τ k y) = b₀ x y)
    (hρ : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (S : I → Subrepresentation ρ) (η : ∀ t, Representation ℂ K (X t))
    [∀ t, IsSemisimpleRepresentation (η t)]
    (q : ∀ t, (S t).toRepresentation.IntertwiningMap (η t))
    (H : ∀ t, X t →ₗ⋆[ℂ] X t →ₗ[ℂ] ℂ)
    (hs : ∀ t, (H t).IsSymm) (hl : ∀ t, (H t).SeparatingLeft)
    (hH : ∀ t k x y, H t (η t k x) (η t k y) = H t x y) :
    ∃ P : Module.End ℂ V, (∀ x, P (P x) = P x) ∧
      (∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ) ∧
      (∀ x, P x ∈ isotypic τ ρ) ∧ (∀ x : isotypic τ ρ, P x = x.val) ∧
      ∃ (hP : ∀ t x, x ∈ (S t).toSubmodule → P x ∈ (S t).toSubmodule)
        (p : ∀ t, X t →ₗ[ℂ] isotypic τ (η t)),
        (∀ t (x : isotypic τ (η t)), p t x = x) ∧
        (∀ t x y, H t (p t x) y = H t x (p t y)) ∧
        ∀ t (x : (S t).toSubmodule), (p t (q t x) : X t) = q t ⟨P x, hP t x x.property⟩ := by
  let b := innerₛₗ (𝕜 := ℂ) (E := V)
  have hb : b.IsSymm := ⟨fun x y ↦ inner_conj_symm (𝕜 := ℂ) y x⟩
  have hbl : b.SeparatingLeft := fun x hx ↦ inner_self_eq_zero.mp (hx x)
  obtain ⟨R, hR, horth⟩ := exists_hermitian_isotypic_projection τ ρ b₀ h₀ hpos hinv₀
  choose p hp hpo using fun t ↦ exists_hermitian_isotypic_projection τ (η t) b₀ h₀ hpos hinv₀
  let j (t : I) : (S t).toRepresentation.IntertwiningMap ρ :=
    ⟨(S t).toSubmodule.subtype, fun _ ↦ rfl⟩
  have hsem (t : I) := semisimple_subrepresentation ρ (S t)
  choose r hr using fun t ↦
    letI := hsem t
    Exists.imp (fun _ h ↦ h.1) (exists_hermitian_isotypic_projection τ (S t).toRepresentation b₀ h₀ hpos hinv₀)
  have ho := horth b hb hρ
  have hi (t : I) (x : (S t).toSubmodule) :
      (R x : V) = ((r t x : (S t).toSubmodule) : V) := by
    have := hsem t
    exact hermitian_isotypic_projection_natural τ (S t).toRepresentation ρ b₀ h₀ hpos hinv₀
      (r t) (hr t) (j t) R.toLinearMap hR b hbl hρ ho x
  let P := (isotypic τ ρ).subtype.comp R.toLinearMap
  have hP (t : I) (x : V) (hx : x ∈ (S t).toSubmodule) : P x ∈ (S t).toSubmodule := by
    change (R x : V) ∈ (S t).toSubmodule
    rw [hi t ⟨x, hx⟩]
    exact (r t ⟨x, hx⟩ : (S t).toSubmodule).property
  refine ⟨P, fun x ↦ congrArg Subtype.val (hR (R x)), ho, fun x ↦ (R x).property,
    fun x ↦ congrArg Subtype.val (hR x), hP, fun t ↦ (p t).toLinearMap, hp,
    fun t ↦ hpo t (H t) (hs t) (hH t), ?_⟩
  intro t x
  have := hsem t
  exact (hermitian_isotypic_projection_natural τ (S t).toRepresentation (η t) b₀ h₀ hpos hinv₀
    (r t) (hr t) (q t) (p t).toLinearMap (hp t) (H t) (hl t) (hH t) (hpo t _ (hs t) (hH t)) x).trans
      (congrArg (fun z : (S t).toSubmodule ↦ q t z) (Subtype.ext (hi t x).symm))

omit [FiniteDimensional ℂ F] in
/-- A nonzero compact occurrence is the whole isotypic space when its
multiplicity is one. -/
theorem isotypic_eq_range_of_multiplicity_one
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (j : τ.IntertwiningMap ρ) (hj : j ≠ 0)
    (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1) :
    isotypic τ ρ = j.toLinearMap.range := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using j.toLinearMap.range.zero_mem
    | add a b ha hb => simpa only [map_add] using j.toLinearMap.range.add_mem ha hb
    | tmul f u =>
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp hm f
      exact ⟨c • u, map_smul j c u⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨j ⊗ₜ[ℂ] u, rfl⟩

omit [FiniteDimensional ℂ F] in
/-- If a compact type has multiplicity one in the ambient representation
and occurs in a quotient of a subrepresentation, the entire ambient copy
lies in the subrepresentation and maps injectively into that quotient. -/
theorem isotypic_in_subquotient_of_multiplicity_one
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ K F) [IsIrreducible τ]
    (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ] (η : Representation ℂ K X)
    (S : Subrepresentation ρ) (q : S.toRepresentation.IntertwiningMap η)
    (hq : Function.Surjective q) (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (f : τ.IntertwiningMap η) (hf : f ≠ 0) :
    ∃ h : isotypic τ ρ ≤ S.toSubmodule,
      (∃ u : isotypic τ ρ, u ≠ 0) ∧
      Function.Injective (fun u : isotypic τ ρ ↦ q ⟨u, h u.property⟩) := by
  have : IsSemisimpleModule ℂ[K] S.toRepresentation.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp (semisimple_subrepresentation ρ S)
  let Q := IntertwiningMap.equivLinearMapAsModule _ _ q
  let F₀ := IntertwiningMap.equivLinearMapAsModule _ _ f
  obtain ⟨g₀, hg₀⟩ := IsSemisimpleModule.lifting_property Q hq F₀
  let g := (IntertwiningMap.equivLinearMapAsModule τ S.toRepresentation).symm g₀
  have hg (u : F) : q (g u) = f u := LinearMap.congr_fun hg₀ u
  let incl : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  let j := incl.comp g
  have hj : j ≠ 0 := by
    intro h
    apply hf
    ext u
    have hu : g u = 0 := Subtype.ext (DFunLike.congr_fun h u)
    change f u = 0
    rw [← hg, hu, map_zero]
  have hle : isotypic τ ρ ≤ j.toLinearMap.range :=
    (isotypic_eq_range_of_multiplicity_one τ ρ j hj hm).le
  have hS : isotypic τ ρ ≤ S.toSubmodule := fun x hx ↦ by
    obtain ⟨u, rfl⟩ := hle hx
    exact (g u).property
  have hU : ∃ u : isotypic τ ρ, u ≠ 0 := by
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hj
    exact ⟨⟨j u, ⟨j ⊗ₜ[ℂ] u, rfl⟩⟩, fun he ↦ hu (congrArg Subtype.val he)⟩
  refine ⟨hS, hU, ?_⟩
  intro x y hxy
  obtain ⟨u, hu⟩ := hle x.property
  obtain ⟨v, hv⟩ := hle y.property
  have he (w : F) (z : isotypic τ ρ) (hw : j w = z.val) : q ⟨z, hS z.property⟩ = f w :=
    (congrArg q (Subtype.ext hw.symm)).trans (hg w)
  have huv := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
    ((he u x hu).symm.trans (hxy.trans (he v y hv)))
  exact Subtype.ext (hu.symm.trans (huv ▸ hv))
end ClassicalFPP

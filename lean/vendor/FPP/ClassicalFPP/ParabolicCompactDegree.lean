import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.ParabolicComparison
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.CompactlyGenerated.Basic

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

private def compactProjectorReal : Module.End ℝ g₀ :=
  (2 : ℝ)⁻¹ • (LinearMap.id + P.theta.toLinearMap)

private abbrev compactProjector : Module.End ℂ 𝔤 :=
  (compactProjectorReal (P := P)).baseChange ℂ

local notation "pK" => compactProjector (P := P)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compactProjectorReal_range (x : g₀) : compactProjectorReal (P := P) x ∈ P.kReal := by
  apply (mem_fixedLieSubalgebra P.theta _).mpr
  change P.theta ((2 : ℝ)⁻¹ • (x + P.theta x)) = (2 : ℝ)⁻¹ • (x + P.theta x)
  rw [map_smul, map_add, P.isCartan.1 x, add_comm (P.theta x) x]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compactProjectorReal_fixed {x : g₀} (hx : x ∈ P.kReal) :
    compactProjectorReal (P := P) x = x := by
  change (2 : ℝ)⁻¹ • (x + P.theta x) = x
  rw [(mem_fixedLieSubalgebra P.theta x).mp hx, ← two_smul ℝ x, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compactProjector_range (x : 𝔤) : pK x ∈ P.k := by
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using P.k.zero_mem
  | add x y hx hy => rw [map_add]; exact P.k.add_mem hx hy
  | tmul c x =>
    change pK (c ⊗ₜ[ℝ] x) ∈ P.kReal.toSubmodule.baseChange ℂ
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem c (compactProjectorReal_range x)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compactProjector_fixed {x : 𝔤} (hx : x ∈ P.k) : pK x = x := by
  change x ∈ P.kReal.toSubmodule.baseChange ℂ at hx
  rw [Submodule.baseChange_eq_span] at hx
  refine Submodule.span_induction (p := fun x _ ↦ pK x = x) ?_ (map_zero _) ?_ ?_ hx
  · rintro _ ⟨x, hx, rfl⟩
    change pK (1 ⊗ₜ[ℝ] x) = 1 ⊗ₜ[ℝ] x
    rw [LinearMap.baseChange_tmul, compactProjectorReal_fixed hx]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro c x _ hx
    rw [map_smul, hx]

private theorem compactProjector_grading (x : 𝔤) :
    pK (Q.gradingAction x) = Q.gradingAction (pK x) := by
  obtain ⟨T, hT⟩ := Q.imaginary_compact
  have hθ : P.theta (T : g₀) = T := (mem_fixedLieSubalgebra P.theta _).mp T.property
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    have h (y : g₀) : compactProjectorReal (P := P) ⁅(T : g₀), y⁆ =
        ⁅(T : g₀), compactProjectorReal (P := P) y⁆ := by
      change (2 : ℝ)⁻¹ • (⁅(T : g₀), y⁆ + P.theta ⁅(T : g₀), y⁆) =
        ⁅(T : g₀), (2 : ℝ)⁻¹ • (y + P.theta y)⁆
      rw [LieEquiv.map_lie, hθ, lie_smul, lie_add]
    change pK ⁅(Q.grading : 𝔤), c ⊗ₜ[ℝ] x⁆ = ⁅(Q.grading : 𝔤), pK (c ⊗ₜ[ℝ] x)⁆
    rw [hT, LinearMap.baseChange_tmul]
    change (Complex.I * c) ⊗ₜ[ℝ] (compactProjectorReal (P := P) ⁅(T : g₀), x⁆) =
      (Complex.I * c) ⊗ₜ[ℝ] ⁅(T : g₀), compactProjectorReal (P := P) x⁆
    rw [h]

private theorem compactProjector_mem_gradingPart {S : Set ℂ} {x : 𝔤}
    (hx : x ∈ Q.gradingPart S) : pK x ∈ Q.gradingPart S := by
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem z x hx =>
    by_cases hz : z ∈ S
    · have he : x ∈ Q.gradingAction.eigenspace z := by simpa only [iSup_pos hz] using hx
      refine Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz ?_)
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← Q.compactProjector_grading, Module.End.mem_eigenspace_iff.mp he, map_smul]
    · have he : x = 0 := by simpa only [iSup_neg hz, Submodule.mem_bot] using hx
      simp only [he, map_zero]
      exact Submodule.zero_mem _

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compact_conjugation_mem {x : 𝔤} (hx : x ∈ P.k) :
    complexificationConjugation g₀ x ∈ P.k := by
  change x ∈ P.kReal.toSubmodule.baseChange ℂ at hx
  change complexificationConjugation g₀ x ∈ P.kReal.toSubmodule.baseChange ℂ
  rw [Submodule.baseChange_eq_span] at hx ⊢
  refine Submodule.span_induction (p := fun x _ ↦ complexificationConjugation g₀ x ∈ _) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    change complexificationConjugation g₀ (1 ⊗ₜ[ℝ] y) ∈ _
    rw [complexificationConjugation_tmul, map_one (starRingEnd ℂ)]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [complexificationConjugation_smul]
    exact Submodule.smul_mem _ _ hx

/-- Real conjugation identifies the two compact nilradicals over the real field. -/
def compactRadicalConjugation :
    (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤) ≃ₗ[ℝ] (Q.oppositeRadical ⊓ P.k : LieSubalgebra ℂ 𝔤) where
  toFun x := ⟨complexificationConjugation g₀ (x : 𝔤),
    Q.conjugation_mem_oppositeRadical x.property.1, compact_conjugation_mem x.property.2⟩
  invFun x := ⟨complexificationConjugation g₀ (x : 𝔤),
    Q.conjugation_mem_radical x.property.1, compact_conjugation_mem x.property.2⟩
  left_inv x := Subtype.ext (complexificationConjugation_involutive g₀ x)
  right_inv x := Subtype.ext (complexificationConjugation_involutive g₀ x)
  map_add' x y := Subtype.ext (map_add (complexificationConjugation g₀) (x : 𝔤) (y : 𝔤))
  map_smul' r x := Subtype.ext (map_smul (complexificationConjugation g₀) r (x : 𝔤))

theorem finrank_compact_oppositeRadical :
    Module.finrank ℂ (Q.oppositeRadical ⊓ P.k : LieSubalgebra ℂ 𝔤) = Q.degree := by
  have e := (Q.compactRadicalConjugation).finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤),
    ← Module.finrank_mul_finrank ℝ ℂ (Q.oppositeRadical ⊓ P.k : LieSubalgebra ℂ 𝔤),
    Complex.finrank_real_complex] at e
  change _ = Module.finrank ℂ (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤)
  omega

/-- The compact Levi subalgebra, viewed as a subspace of the compact Lie algebra. -/
abbrev compactLeviSubspace : Submodule ℂ P.k.toSubmodule :=
  Q.l.toSubmodule.comap P.k.toSubmodule.subtype

/-- The zero, positive, and negative grading parts decompose the compact Lie algebra. -/
private theorem compactGradingDecomposition :
    let L := Q.l.toSubmodule ⊓ P.k.toSubmodule
    let U := Q.u.toSubmodule ⊓ P.k.toSubmodule
    let O := Q.oppositeRadical.toSubmodule ⊓ P.k.toSubmodule
    Disjoint U O ∧ Disjoint L (U ⊔ O) ∧ L ⊔ (U ⊔ O) = P.k.toSubmodule := by
  let L := Q.l.toSubmodule ⊓ P.k.toSubmodule
  let U := Q.u.toSubmodule ⊓ P.k.toSubmodule
  let O := Q.oppositeRadical.toSubmodule ⊓ P.k.toSubmodule
  let S : Set ℂ := {z | 0 < z.re}
  let T : Set ℂ := {z | z.re < 0}
  let R : Set ℂ := {z | z.re = 0}
  have hU : U = Q.gradingPart S ⊓ P.k.toSubmodule := congrArg (fun W ↦ W ⊓ P.k.toSubmodule) Q.radical_eq_gradingPart
  have hO : O = Q.gradingPart T ⊓ P.k.toSubmodule := congrArg (fun W ↦ W ⊓ P.k.toSubmodule) Q.oppositeRadical_eq_gradingPart
  have hL : L = Q.gradingPart R ⊓ P.k.toSubmodule := congrArg (fun W ↦ W ⊓ P.k.toSubmodule) Q.levi_eq_gradingPart
  have hUO : Disjoint U O := by
    rw [hU, hO]
    refine (Q.gradingAction.eigenspaces_iSupIndep.disjoint_biSup_biSup
      (s := S) (t := T) ?_).mono inf_le_left inf_le_left
    exact Set.disjoint_left.mpr fun z h₁ h₂ ↦ lt_asymm (show 0 < z.re from h₁) (show z.re < 0 from h₂)
  have hLO : Disjoint L (U ⊔ O) := by
    rw [hL, hU, hO]
    refine (Q.gradingAction.eigenspaces_iSupIndep.disjoint_biSup_biSup
      (s := R) (t := S ∪ T) ?_).mono inf_le_left ?_
    · exact Set.disjoint_left.mpr fun z hz h ↦ h.elim (fun e ↦ (ne_of_gt e) hz)
        (fun e ↦ (ne_of_lt e) hz)
    · change (_ ⊓ _) ⊔ (_ ⊓ _) ≤ ⨆ z ∈ (S ∪ T), Q.gradingAction.eigenspace z
      rw [iSup_union]
      exact sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
  have hspan : L ⊔ (U ⊔ O) = P.k.toSubmodule := by
    apply le_antisymm (sup_le inf_le_right (sup_le inf_le_right inf_le_right))
    intro x hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp
      (show x ∈ Q.q.toSubmodule ⊔ Q.oppositeRadical.toSubmodule by
        rw [Q.isCompl_parabolic_oppositeRadical.sup_eq_top]; trivial)
    let Y : Q.q := ⟨y, hy⟩
    let A := Q.projection Y
    let N := Y - LieSubalgebra.inclusion Q.levi_le_parabolic A
    have hN : (N : 𝔤) ∈ Q.u := (Q.projection_kernel N).mp (by
      change Q.projection (Y - LieSubalgebra.inclusion Q.levi_le_parabolic A) = 0
      rw [map_sub, Q.projection_levis]
      exact sub_self A)
    have hY : (A : 𝔤) + (N : 𝔤) = y := by
      change (A : 𝔤) + (y - A) = y
      abel
    have hpA : pK (A : 𝔤) ∈ L := by
      refine ⟨?_, compactProjector_range _⟩
      rw [Q.levi_eq_gradingPart]
      exact Q.compactProjector_mem_gradingPart (Q.levi_eq_gradingPart ▸ A.property)
    have hpN : pK (N : 𝔤) ∈ U := by
      refine ⟨?_, compactProjector_range _⟩
      rw [Q.radical_eq_gradingPart]
      exact Q.compactProjector_mem_gradingPart (Q.radical_eq_gradingPart ▸ hN)
    have hpZ : pK z ∈ O := by
      refine ⟨?_, compactProjector_range _⟩
      rw [Q.oppositeRadical_eq_gradingPart]
      exact Q.compactProjector_mem_gradingPart (Q.oppositeRadical_eq_gradingPart ▸ hz)
    refine Submodule.mem_sup.mpr ⟨_, hpA, pK (N : 𝔤) + pK z,
      Submodule.mem_sup.mpr ⟨_, hpN, _, hpZ, rfl⟩, ?_⟩
    rw [← add_assoc, ← map_add, ← map_add, hY, hyz, compactProjector_fixed hx]
  exact ⟨hUO, hLO, hspan⟩

/-- The positive part of the grading inside the compact Lie algebra. -/
abbrev compactRadicalSubspace : Submodule ℂ P.k :=
  Q.u.toSubmodule.comap P.k.toSubmodule.subtype

/-- The negative part of the grading inside the compact Lie algebra. -/
abbrev compactOppositeRadicalSubspace : Submodule ℂ P.k :=
  Q.oppositeRadical.toSubmodule.comap P.k.toSubmodule.subtype

/-- The positive and negative compact radical spaces are disjoint and their sum
is a complement to the compact Levi algebra. -/
theorem compactLeviRadicalDecomposition :
    Disjoint Q.compactRadicalSubspace Q.compactOppositeRadicalSubspace ∧
      IsCompl Q.compactLeviSubspace (Q.compactRadicalSubspace ⊔ Q.compactOppositeRadicalSubspace) := by
  obtain ⟨hUO, hLO, hspan⟩ := Q.compactGradingDecomposition
  let i := P.k.toSubmodule.subtype
  have hi : Function.Injective i := Subtype.val_injective
  have hm (S : Submodule ℂ 𝔤) : (S.comap i).map i = S ⊓ P.k.toSubmodule :=
    (Submodule.map_comap_subtype P.k.toSubmodule S).trans (inf_comm _ _)
  have hmL : Q.compactLeviSubspace.map i = Q.l.toSubmodule ⊓ P.k.toSubmodule := hm _
  have hmU : Q.compactRadicalSubspace.map i = Q.u.toSubmodule ⊓ P.k.toSubmodule := hm _
  have hmO : Q.compactOppositeRadicalSubspace.map i = Q.oppositeRadical.toSubmodule ⊓ P.k.toSubmodule := hm _
  refine ⟨?_, ⟨?_, codisjoint_iff.mpr ?_⟩⟩
  · rw [disjoint_iff]
    apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_inf _ hi, hmU, hmO, hUO.eq_bot, Submodule.map_bot]
  · rw [disjoint_iff]
    apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_inf _ hi, Submodule.map_sup, hmL, hmU, hmO, hLO.eq_bot, Submodule.map_bot]
  · apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_sup, Submodule.map_sup, hmL, hmU, hmO, hspan, Submodule.map_top]
    exact (Submodule.range_subtype _).symm

/-- The compact relative degree is twice the dimension of the compact positive nilradical. -/
theorem finrank_compactLeviQuotient :
    Module.finrank ℂ (P.k.toSubmodule ⧸ Q.compactLeviSubspace) = 2 * Q.degree := by
  let L := Q.l.toSubmodule ⊓ P.k.toSubmodule
  let U := Q.u.toSubmodule ⊓ P.k.toSubmodule
  let O := Q.oppositeRadical.toSubmodule ⊓ P.k.toSubmodule
  obtain ⟨hUO, hLO, hspan⟩ := Q.compactGradingDecomposition
  have hRank := Submodule.finrank_sup_add_finrank_inf_eq L (U ⊔ O)
  rw [hspan, hLO.eq_bot, finrank_bot, add_zero] at hRank
  have hRank' := Submodule.finrank_sup_add_finrank_inf_eq U O
  rw [hUO.eq_bot, finrank_bot, add_zero] at hRank'
  have h₀ : Module.finrank ℂ Q.compactLeviSubspace = Module.finrank ℂ L := by
    have hle : L ≤ P.k.toSubmodule := inf_le_right
    have he : L.comap P.k.toSubmodule.subtype = Q.compactLeviSubspace := by
      ext x
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
    rw [← he]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hplus : Module.finrank ℂ U = Q.degree := rfl
  have hminus : Module.finrank ℂ O = Q.degree := Q.finrank_compact_oppositeRadical
  have hQuot := Q.compactLeviSubspace.finrank_quotient_add_finrank
  omega

private abbrev compactParabolic := Q.q.comap P.k.incl
private abbrev compactLevi := Q.l.comap P.k.incl
private abbrev compactOppositeRadical := Q.oppositeRadical.comap P.k.incl

/-- The inclusion of the intersection with the compact Lie algebra into the ambient subalgebra. -/
def compactIntersectionIncl (A : LieSubalgebra ℂ 𝔤) :
    A.comap P.k.incl →ₗ⁅ℂ⁆ A where
  toFun x := ⟨x.val.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} ↦ rfl

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem parabolicProjection_mem_compact (y : Q.q) (hy : (y : 𝔤) ∈ P.k) :
    (Q.projection y : 𝔤) ∈ P.k := by
  let A := Q.projection y
  let N := y - LieSubalgebra.inclusion Q.levi_le_parabolic A
  have hN : (N : 𝔤) ∈ Q.u := (Q.projection_kernel N).mp (by
    change Q.projection (y - LieSubalgebra.inclusion Q.levi_le_parabolic A) = 0
    rw [map_sub, Q.projection_levis]
    exact sub_self A)
  have hA' : pK (A : 𝔤) ∈ Q.l := by
    change pK (A : 𝔤) ∈ Q.l.toSubmodule
    rw [Q.levi_eq_gradingPart]
    exact Q.compactProjector_mem_gradingPart (Q.levi_eq_gradingPart ▸ A.property)
  have hN' : pK (N : 𝔤) ∈ Q.u := by
    change pK (N : 𝔤) ∈ Q.u.toSubmodule
    rw [Q.radical_eq_gradingPart]
    exact Q.compactProjector_mem_gradingPart (Q.radical_eq_gradingPart ▸ hN)
  let L : Q.l := ⟨pK (A : 𝔤), hA'⟩
  let R : Q.q := ⟨pK (N : 𝔤), Q.radical_le_parabolic hN'⟩
  have hs : (A : 𝔤) + (N : 𝔤) = y := by
    change (A : 𝔤) + ((y : 𝔤) - A) = y
    abel
  have he : LieSubalgebra.inclusion Q.levi_le_parabolic L + R = y := by
    apply Subtype.ext
    change pK (A : 𝔤) + pK (N : 𝔤) = y
    rw [← map_add, hs, compactProjector_fixed hy]
  have hR : Q.projection R = 0 := (Q.projection_kernel R).mpr hN'
  have k := congrArg Q.projection he
  rw [map_add, Q.projection_levis, hR, add_zero] at k
  exact k ▸ compactProjector_range (A : 𝔤)

/-- The opposite Levi retraction also preserves the compact Lie algebra. -/
theorem oppositeLeviProjection_mem_compact (y : Q.oppositeParabolic) (hy : (y : 𝔤) ∈ P.k) :
    (Q.oppositeLeviProjection y : 𝔤) ∈ P.k := by
  let y' : Q.q := ⟨complexificationConjugation g₀ (y : 𝔤), Q.conjugation_mem_parabolic y.property⟩
  have h := Q.parabolicProjection_mem_compact y' (compact_conjugation_mem hy)
  have he : Q.projection y' = Q.leviConjugation (Q.oppositeLeviProjection y) := Q.projection_conjugation y
  rw [he] at h
  have hk := compact_conjugation_mem h
  change complexificationConjugation g₀
    (complexificationConjugation g₀ (Q.oppositeLeviProjection y : 𝔤)) ∈ P.k at hk
  simpa only [complexificationConjugation_involutive] using hk

/-- The parabolic Levi retraction restricts to the corresponding compact Lie subalgebras. -/
def compactParabolicProjection : Q.compactParabolic →ₗ⁅ℂ⁆ Q.compactLevi := by
  let f := Q.projection.comp (compactIntersectionIncl (P := P) Q.q)
  let g := Q.l.incl.comp f
  refine
    { toFun := fun x ↦ ⟨⟨g x,
        Q.parabolicProjection_mem_compact (compactIntersectionIncl (P := P) Q.q x) (by
          change (x.val : 𝔤) ∈ P.k
          exact x.val.property)⟩,
        (f x).property⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (g.map_add x y))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (g.map_smul c x))
      map_lie' := fun {x y} ↦ Subtype.ext (Subtype.ext (g.map_lie x y)) }

private theorem isCompl_compactParabolic_oppositeRadical :
    IsCompl Q.compactParabolic.toSubmodule Q.compactOppositeRadical.toSubmodule := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · refine le_antisymm ?_ bot_le
    intro x hx
    have he : (x : 𝔤) ∈ Q.q.toSubmodule ⊓ Q.oppositeRadical.toSubmodule := hx
    rw [Q.isCompl_parabolic_oppositeRadical.disjoint.eq_bot] at he
    have hzero : (x : 𝔤) = 0 := by simpa only [Submodule.mem_bot] using he
    simpa only [Submodule.mem_bot] using (Subtype.ext hzero : x = (0 : P.k))
  · have h := Q.compactLeviRadicalDecomposition.2.sup_eq_top
    apply top_unique
    rw [← h, ← sup_assoc]
    have hL : Q.compactLeviSubspace ≤ Q.compactParabolic.toSubmodule :=
      fun _ hx ↦ Q.levi_le_parabolic hx
    have hU : Q.compactRadicalSubspace ≤ Q.compactParabolic.toSubmodule :=
      fun _ hx ↦ Q.radical_le_parabolic hx
    exact sup_le_sup (sup_le hL hU) le_rfl

/-- The relative enveloping projection for the compact Lie algebra and its parabolic. -/
def compactEnvelopingProjection : UniversalEnvelopingAlgebra ℂ P.k →ₗ[ℂ]
    UniversalEnvelopingAlgebra ℂ Q.compactLevi :=
  ParabolicPBW.projection Q.isCompl_compactParabolic_oppositeRadical Q.compactParabolicProjection

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the ambient parabolic enveloping projection to the compact
Lie algebra gives the compact parabolic projection. -/
theorem envelopingProjection_compact :
    Q.envelopingProjection.comp (TauCeti.UniversalEnvelopingAlgebra.map ℂ P.k.incl).toLinearMap =
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ (compactIntersectionIncl (P := P) Q.l)).toLinearMap.comp
        Q.compactEnvelopingProjection := by
  refine ParabolicPBW.projection_natural Q.isCompl_parabolic_oppositeRadical Q.projection
    Q.isCompl_compactParabolic_oppositeRadical Q.compactParabolicProjection P.k.incl
    (compactIntersectionIncl (P := P) Q.q) (compactIntersectionIncl (P := P) Q.oppositeRadical)
    (compactIntersectionIncl (P := P) Q.l)
    (LieHom.ext fun _ ↦ rfl) (LieHom.ext fun _ ↦ rfl) ?_
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rfl

omit [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
/-- Hermitian adjunction on the ambient enveloping algebra preserves the
image of the compact enveloping algebra. -/
theorem exists_compactEnvelopingAdjoint_preimage (u : UniversalEnvelopingAlgebra ℂ P.k) :
    ∃ v : UniversalEnvelopingAlgebra ℂ P.k,
      TauCeti.UniversalEnvelopingAlgebra.map ℂ P.k.incl v =
        complexEnvelopingAdjoint g₀ (TauCeti.UniversalEnvelopingAlgebra.map ℂ P.k.incl u) := by
  let j := TauCeti.UniversalEnvelopingAlgebra.map ℂ P.k.incl
  change ∃ v : UniversalEnvelopingAlgebra ℂ P.k, j v = complexEnvelopingAdjoint g₀ (j u)
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    let y : P.k := ⟨-complexificationConjugation g₀ (x : 𝔤),
      P.k.neg_mem (compact_conjugation_mem x.property)⟩
    refine ⟨UniversalEnvelopingAlgebra.ι ℂ y, ?_⟩
    dsimp only [j]
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      complexEnvelopingAdjoint_ι, ← map_neg]
    rfl
  | algebraMap c =>
    refine ⟨algebraMap ℂ (UniversalEnvelopingAlgebra ℂ P.k) (star c), ?_⟩
    rw [j.commutes, j.commutes, complexEnvelopingAdjoint_algebraMap]
    rfl
  | add a b ha hb =>
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨v + w, by rw [map_add, map_add, complexEnvelopingAdjoint_add, hv, hw]⟩
  | mul a b ha hb =>
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨w * v, by rw [map_mul, map_mul, complexEnvelopingAdjoint_mul, hv, hw]⟩

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compactProjector_noncompact_zero {x : 𝔤} (hx : x ∈ P.p) : pK x = 0 := by
  change x ∈ P.pReal.baseChange ℂ at hx
  rw [Submodule.baseChange_eq_span] at hx
  refine Submodule.span_induction (p := fun z _ ↦ pK z = 0) ?_ (map_zero _) ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    change (compactProjectorReal (P := P)).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] y) = 0
    rw [LinearMap.baseChange_tmul]
    have hy' : P.theta.toLinearMap y = -y := by
      exact (Module.End.mem_eigenspace_iff.mp hy).trans (neg_one_smul ℝ y)
    change (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ)⁻¹ • (y + P.theta y)) = 0
    change (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ)⁻¹ • (y + P.theta.toLinearMap y)) = 0
    rw [hy', add_neg_cancel, smul_zero, TensorProduct.tmul_zero]
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, ha, smul_zero]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem compactProjector_remainder_mem (x : 𝔤) : x - pK x ∈ P.p := by
  have hsum : x ∈ P.k.toSubmodule ⊔ P.p := by
    rw [P.isCompl_k_p.sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hsum
  simpa only [map_add, compactProjector_fixed ha, compactProjector_noncompact_zero hb,
    add_zero, add_sub_cancel_left] using hb

/-- The actual noncompact summand of the nilradical. -/
abbrev noncompactRadicalSubspace : Submodule ℂ Q.u := P.p.comap Q.u.incl.toLinearMap

/-- Projection of the actual nilradical to its compact Cartan summand. -/
def radicalCompactProjection : Q.u →ₗ[ℂ] (P.k.comap Q.u.incl) where
  toFun x := ⟨⟨pK (x : 𝔤), by
    change pK (x : 𝔤) ∈ Q.u.toSubmodule
    rw [Q.radical_eq_gradingPart]
    exact Q.compactProjector_mem_gradingPart (Q.radical_eq_gradingPart ▸ x.property)⟩,
    compactProjector_range _⟩
  map_add' x y := Subtype.ext (Subtype.ext ((pK).map_add (x : 𝔤) (y : 𝔤)))
  map_smul' r x := Subtype.ext (Subtype.ext ((pK).map_smul r (x : 𝔤)))

@[simp] theorem radicalCompactProjection_left (x : P.k.comap Q.u.incl) :
    Q.radicalCompactProjection (x : Q.u) = x :=
  Subtype.ext (Subtype.ext (compactProjector_fixed x.property))

theorem radicalCompactProjection_remainder_mem (x : Q.u) :
    (x : 𝔤) - (Q.radicalCompactProjection x : 𝔤) ∈ P.p :=
  compactProjector_remainder_mem (x : 𝔤)

/-- The compact and noncompact parts are complementary inside the actual nilradical. -/
theorem isCompl_radical_compact_noncompact :
    IsCompl (P.k.comap Q.u.incl).toSubmodule Q.noncompactRadicalSubspace := by
  refine ⟨?_, codisjoint_iff.mpr ?_⟩
  · rw [disjoint_iff]
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change (x : 𝔤) = 0
    have h : (x : 𝔤) ∈ P.k.toSubmodule ⊓ P.p := ⟨hx.1, hx.2⟩
    have hbot : (x : 𝔤) ∈ (⊥ : Submodule ℂ 𝔤) := by
      rw [← P.isCompl_k_p.disjoint.eq_bot]
      exact h
    simpa only [Submodule.mem_bot] using hbot
  · apply top_unique
    intro x _
    let k := Q.radicalCompactProjection x
    let v : Q.u := x - (k : Q.u)
    have hv : v ∈ Q.noncompactRadicalSubspace := Q.radicalCompactProjection_remainder_mem x
    refine Submodule.mem_sup.mpr ⟨k, k.property, v, hv, ?_⟩
    dsimp only [v]
    abel

/-- Addition identifies the compact and noncompact radical summands with the actual nilradical. -/
def radicalCartanEquiv :
    ((P.k.comap Q.u.incl) × Q.noncompactRadicalSubspace) ≃ₗ[ℂ] Q.u :=
  Submodule.prodEquivOfIsCompl _ _ Q.isCompl_radical_compact_noncompact

@[simp] theorem radicalCartanEquiv_apply (x : P.k.comap Q.u.incl) (y : Q.noncompactRadicalSubspace) :
    Q.radicalCartanEquiv (x, y) = (x : Q.u) + (y : Q.u) := rfl

/-- The original compact projector is a retraction preserving every grading
eigenspace. This exposes the already proved projector identities. -/
theorem exists_compactGradingRetraction :
    ∃ r : 𝔤 →ₗ[ℂ] P.k,
      (∀ x : P.k, r (x : 𝔤) = x) ∧
      ∀ (z : ℂ) (x : 𝔤), x ∈ Q.gradingAction.eigenspace z →
        (r x : 𝔤) ∈ Q.gradingAction.eigenspace z := by
  let r : 𝔤 →ₗ[ℂ] P.k := (pK).codRestrict P.k.toSubmodule (fun x ↦ compactProjector_range x)
  refine ⟨r, fun x ↦ Subtype.ext (compactProjector_fixed x.property), ?_⟩
  intro z x hx
  apply Module.End.mem_eigenspace_iff.mpr
  change Q.gradingAction (pK x) = z • pK x
  rw [← Q.compactProjector_grading, Module.End.mem_eigenspace_iff.mp hx, map_smul]

end ClassicalFPP.ProperThetaStableParabolic

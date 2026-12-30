import ClassicalFPP.RelativeLieCohomology
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

noncomputable section

namespace ClassicalFPP.LieCochain

open AlternatingMap

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {H : Submodule ℂ W} {n : ℕ}

theorem horizontal_apply_eq_zero {f : Cochain W V n} (hf : f ∈ horizontal H n)
    (v : Fin n → W) (i : Fin n) (hi : v i ∈ H) : f v = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h : f (Matrix.vecCons (v i) (i.removeNth v)) = 0 :=
      congrArg (fun g : Cochain W V n ↦ g (i.removeNth v)) (mem_horizontal_succ_iff.mp hf ⟨v i, hi⟩)
    rw [← Fin.insertNth_self_removeNth i v, f.map_insertNth]
    simp only [h, smul_zero]

private theorem horizontal_apply_eq_of_sub_mem {f : Cochain W V n} (hf : f ∈ horizontal H n)
    (u v : Fin n → W) (h : ∀ i, u i - v i ∈ H) : f u = f v := by
  classical
  have e : f u = ∑ s : Finset (Fin n), f (s.piecewise (u - v) v) := by
    have e := f.toMultilinearMap.map_add_univ (u - v) v
    rw [sub_add_cancel] at e
    exact e
  rw [e, Finset.sum_eq_single (∅ : Finset (Fin n)) _ (by simp), Finset.piecewise_empty]
  intro s _ hs
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  apply horizontal_apply_eq_zero hf _ i
  simpa only [Finset.piecewise, hi, if_pos, Pi.sub_apply] using h i

variable (H) (n)

/-- Pulling back cochains from the quotient by a subspace gives horizontal cochains. -/
def quotientCochainPullback : Cochain (W ⧸ H) V n →ₗ[ℂ] horizontal (V := V) H n where
  toFun f := ⟨f.compLinearMap H.mkQ, by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      apply mem_horizontal_succ_iff.mpr
      intro x
      have hx : H.mkQ (x : W) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ]
        exact x.property
      rw [insert_apply, curryLeft_compLinearMap, hx, map_zero f.curryLeft, zero_compLinearMap]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Horizontal cochains are canonically the alternating cochains of the quotient vector space. -/
def horizontalQuotientEquiv : Cochain (W ⧸ H) V n ≃ₗ[ℂ] horizontal (V := V) H n :=
  LinearEquiv.ofBijective (quotientCochainPullback (V := V) H n) (by
    constructor
    · intro f g e
      apply compLinearMap_injective H.mkQ (LinearMap.range_eq_top.mp H.range_mkQ)
      exact congrArg Subtype.val e
    · intro f
      obtain ⟨s, hs⟩ := H.mkQ.exists_rightInverse_of_surjective H.range_mkQ
      refine ⟨f.val.compLinearMap s, Subtype.ext ?_⟩
      apply AlternatingMap.ext
      intro v
      change f.val (fun i ↦ s (H.mkQ (v i))) = f.val v
      apply horizontal_apply_eq_of_sub_mem f.property
      intro i
      apply H.ker_mkQ.le
      apply LinearMap.mem_ker.mpr
      rw [map_sub, show H.mkQ (s (H.mkQ (v i))) = H.mkQ (v i) from
        LinearMap.congr_fun hs (H.mkQ (v i)), sub_self])

@[simp] theorem horizontalQuotientEquiv_apply (f : Cochain (W ⧸ H) V n) :
    (horizontalQuotientEquiv H n f).val = f.compLinearMap H.mkQ := rfl

variable {H n}

/-- The bracket projected to the quotient after choosing a linear section. -/
def quotientBracket (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (s : (W ⧸ H) →ₗ[ℂ] W) :
    (W ⧸ H) →ₗ[ℂ] (W ⧸ H) →ₗ[ℂ] (W ⧸ H) :=
  (b.compl₁₂ s s).compr₂ H.mkQ

@[simp] theorem quotientBracket_apply (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (s : (W ⧸ H) →ₗ[ℂ] W)
    (x y : W ⧸ H) : quotientBracket b s x y = H.mkQ (b (s x) (s y)) := rfl

/-- On quotient representatives the relative formula uses the projected bracket and the lifted action. -/
theorem quotientDifferential_apply (ρ : W →ₗ[ℂ] Module.End ℂ V)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (hb : ∀ x y, b y x = -b x y)
    (s : (W ⧸ H) →ₗ[ℂ] W) (hs : H.mkQ.comp s = LinearMap.id)
    (f : Cochain (W ⧸ H) V n) (v : Fin (n + 1) → W ⧸ H) :
    differential ρ b n (f.compLinearMap H.mkQ) (fun i ↦ s (v i)) =
      differential (ρ.comp s) (quotientBracket b s) n f v := by
  have h (x : W ⧸ H) : H.mkQ (s x) = x := LinearMap.congr_fun hs x
  have ha : actionDifferential ρ (f.compLinearMap H.mkQ) (fun i ↦ s (v i)) =
      actionDifferential (ρ.comp s) f v := by
    simp only [actionDifferential_apply, LinearMap.comp_apply, compLinearMap_apply, Fin.removeNth, h]
    rfl
  cases n with
  | zero => exact ha
  | succ n =>
    change actionDifferential ρ (f.compLinearMap H.mkQ) _ -
      bracketDifferential b (f.compLinearMap H.mkQ) _ =
      actionDifferential (ρ.comp s) f v - bracketDifferential (quotientBracket b s) f v
    rw [ha]
    have hsk (x y : W ⧸ H) : quotientBracket b s y x = -quotientBracket b s x y := by
      simp only [quotientBracket_apply, hb (s x) (s y), map_neg]
    have hcons (x : W) (w : Fin n → W) :
        (fun i ↦ H.mkQ (Matrix.vecCons x w i)) =
          Matrix.vecCons (H.mkQ x) (fun i ↦ H.mkQ (w i)) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simp only [bracketDifferential_apply b hb, bracketDifferential_apply _ hsk,
      compLinearMap_apply, hcons, quotientBracket_apply, Fin.removeNth, h]
    rfl


end ClassicalFPP.LieCochain

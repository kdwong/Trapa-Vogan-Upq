import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.NormNum

noncomputable section

namespace ClassicalFPP.LieCochain

open AlternatingMap

/-- Alternating cochains of degree `n` on a vector space with values in a coefficient space. -/
abbrev Cochain (W V : Type*) [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (n : ℕ) := W [⋀^Fin n]→ₗ[ℂ] V

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {n : ℕ}

/-- Insertion in the first argument of an alternating cochain. -/
def insert (x : W) : Cochain W V (n + 1) →ₗ[ℂ] Cochain W V n :=
  (LinearMap.applyₗ (R := ℂ) x).comp AlternatingMap.curryLeftLinearMap

@[simp] theorem insert_apply (x : W) (f : Cochain W V (n + 1)) :
    insert x f = f.curryLeft x := rfl

private abbrev alt : (W →ₗ[ℂ] Cochain W V n) →ₗ[ℂ] Cochain W V (n + 1) :=
  AlternatingMap.alternatizeUncurryFinLM

/-- The unnormalized alternation in the first two arguments. -/
private abbrev alt₂ : (W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V n) →ₗ[ℂ] Cochain W V (n + 2) :=
  alt.comp (alt.compRight ℂ)

private def actionInput (ρ : W →ₗ[ℂ] Module.End ℂ V) (f : Cochain W V n) :
    W →ₗ[ℂ] Cochain W V n where
  toFun x := (ρ x).compAlternatingMap f
  map_add' x y := by rw [map_add, LinearMap.add_compAlternatingMap]
  map_smul' r x := by
    rw [map_smul, LinearMap.smul_compAlternatingMap]
    rfl

/-- The alternating sum of the coefficient actions. -/
def actionDifferential (ρ : W →ₗ[ℂ] Module.End ℂ V) :
    Cochain W V n →ₗ[ℂ] Cochain W V (n + 1) where
  toFun f := alt (actionInput ρ f)
  map_add' f g := by
    rw [show actionInput ρ (f + g) = actionInput ρ f + actionInput ρ g
      from LinearMap.ext fun x ↦ LinearMap.compAlternatingMap_add (ρ x) f g, map_add]
  map_smul' r f := by
    rw [show actionInput ρ (r • f) = r • actionInput ρ f
      from LinearMap.ext fun x ↦ LinearMap.compAlternatingMap_smul (ρ x) r f, map_smul]
    rfl


private def bracketInput (b : W →ₗ[ℂ] W →ₗ[ℂ] W) :
    Cochain W V (n + 1) →ₗ[ℂ] (W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V n) where
  toFun f := b.compr₂ f.curryLeft
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The alternating bracket sum in positive cochain degree, before its subtraction. -/
def bracketDifferential (b : W →ₗ[ℂ] W →ₗ[ℂ] W) :
    Cochain W V (n + 1) →ₗ[ℂ] Cochain W V (n + 2) :=
  (1 / 2 : ℂ) • alt₂.comp (bracketInput b)

/-- The Chevalley–Eilenberg formula with a prescribed bracket and coefficient action. -/
def differential (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W) :
    (n : ℕ) → Cochain W V n →ₗ[ℂ] Cochain W V (n + 1)
  | 0 => actionDifferential ρ
  | _ + 1 => actionDifferential ρ - bracketDifferential b

theorem actionDifferential_apply (ρ : W →ₗ[ℂ] Module.End ℂ V)
    (f : Cochain W V n) (v : Fin (n + 1) → W) :
    actionDifferential ρ f v = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      ρ (v i) (f (i.removeNth v)) := by
  change alternatizeUncurryFin (actionInput ρ f) v = _
  rw [alternatizeUncurryFin_apply]
  rfl

omit [AddCommGroup W] [Module ℂ W] in
private theorem removeNth_succ_cons (i : Fin (n + 1)) (x : W) (v : Fin (n + 1) → W) :
    i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Fin.removeNth_apply, Fin.succ_succAbove_zero, Matrix.cons_val_zero]
  · simp only [Fin.removeNth_apply, Fin.succ_succAbove_succ, Matrix.cons_val_succ]

private theorem insert_alt_zero (g : W →ₗ[ℂ] Cochain W V 0) (x : W) :
    insert x (alt g) = g x := by
  apply AlternatingMap.ext
  intro v
  change alternatizeUncurryFin g (Matrix.vecCons x v) = g x v
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp [Fin.tail_vecCons]

private theorem insert_alt (g : W →ₗ[ℂ] Cochain W V (n + 1)) (x : W) :
    insert x (alt g) = g x - alt ((insert x).comp g) := by
  apply AlternatingMap.ext
  intro v
  change alternatizeUncurryFin g (Matrix.vecCons x v) =
    g x v - alternatizeUncurryFin ((insert x).comp g) v
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_succ, alternatizeUncurryFin_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero, Fin.tail_vecCons,
    Fin.val_succ, Matrix.cons_val_succ, removeNth_succ_cons, LinearMap.comp_apply,
    insert_apply, curryLeft_apply_apply, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]


private theorem insert_alt₂_zero (g : W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V 0) (x : W) :
    insert x (alt₂ g) = alt (g x - g.flip x) := by
  change insert x (alt (alt.comp g)) = _
  rw [insert_alt, show (insert x).comp (alt.comp g) = g.flip x from
    LinearMap.ext fun y ↦ insert_alt_zero (g y) x, map_sub]
  rfl

private theorem insert_alt₂ (g : W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V (n + 1)) (x : W) :
    insert x (alt₂ g) = alt (g x - g.flip x) + alt₂ (g.compr₂ (insert x)) := by
  change insert x (alt (alt.comp g)) = _
  have h : (insert x).comp (alt.comp g) = g.flip x - alt.comp (g.compr₂ (insert x)) :=
    LinearMap.ext fun y ↦ insert_alt (g y) x
  rw [insert_alt, h, map_sub, map_sub]
  change alt (g x) - (alt (g.flip x) - alt₂ (g.compr₂ (insert x))) = _
  abel

private theorem insert_swap (f : Cochain W V (n + 2)) (x y : W) :
    insert x (insert y f) = -insert y (insert x f) := by
  apply AlternatingMap.ext
  intro v
  simp only [insert_apply, curryLeft_apply_apply, AlternatingMap.neg_apply]
  rw [← Matrix.cons_cons_comp_swap_zero_one x y v]
  exact f.map_swap _ Fin.zero_ne_one

private theorem half_two_smul {E : Type*} [AddCommGroup E] [Module ℂ E] (z : E) :
    (1 / 2 : ℂ) • (2 : ℂ) • z = z := by
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]


/-- The bracket sum in the usual order of the two removed arguments. -/
theorem bracketDifferential_apply (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h : ∀ x y, b y x = -b x y) (f : Cochain W V (n + 1)) (v : Fin (n + 2) → W) :
    bracketDifferential b f v = ∑ i : Fin (n + 1), ∑ j ≥ i,
      (-1 : ℤ) ^ (i + j : ℕ) •
        f (Matrix.vecCons (b (v i.castSucc) (v j.succ)) (j.removeNth (i.castSucc.removeNth v))) := by
  classical
  change (1 / 2 : ℂ) • alternatizeUncurryFin
    (alternatizeUncurryFinLM.comp (b.compr₂ f.curryLeft)) v = _
  rw [alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply]
  simp only [Finset.smul_sum, LinearMap.compr₂_apply, h (v (Fin.castSucc _)), map_neg,
    AlternatingMap.neg_apply, sub_neg_eq_add, curryLeft_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← two_smul ℂ, smul_comm ((-1 : ℤ) ^ (i + j : ℕ)) (2 : ℂ), half_two_smul]

private theorem insert_action (ρ : W →ₗ[ℂ] Module.End ℂ V)
    (f : Cochain W V (n + 1)) (x : W) :
    insert x (actionDifferential ρ f) =
      (ρ x).compAlternatingMap f - actionDifferential ρ (insert x f) := by
  change insert x (alt (actionInput ρ f)) = _
  rw [insert_alt]
  rfl

private theorem bracketInput_skew_part (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h : ∀ x y, b y x = -b x y) (f : Cochain W V (n + 1)) (x : W) :
    bracketInput b f x - (bracketInput b f).flip x = (2 : ℂ) • (f.curryLeft.comp (b x)) := by
  apply LinearMap.ext
  intro y
  change f.curryLeft (b x y) - f.curryLeft (b y x) = (2 : ℂ) • f.curryLeft (b x y)
  rw [h x y, map_neg, sub_neg_eq_add, two_smul]

private theorem insert_bracket_zero (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h : ∀ x y, b y x = -b x y) (f : Cochain W V 1) (x : W) :
    insert x (bracketDifferential b f) = alt (f.curryLeft.comp (b x)) := by
  change insert x ((1 / 2 : ℂ) • alt₂ (bracketInput b f)) = _
  rw [map_smul, insert_alt₂_zero, bracketInput_skew_part b h, map_smul, half_two_smul]

private theorem insert_bracket (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h : ∀ x y, b y x = -b x y) (f : Cochain W V (n + 2)) (x : W) :
    insert x (bracketDifferential b f) =
      alt (f.curryLeft.comp (b x)) - bracketDifferential b (insert x f) := by
  have e : (bracketInput b f).compr₂ (insert x) = -(bracketInput b (insert x f)) := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    exact insert_swap f x (b y z)
  change insert x ((1 / 2 : ℂ) • alt₂ (bracketInput b f)) = _
  rw [map_smul, insert_alt₂, bracketInput_skew_part b h, e, map_smul, smul_add, half_two_smul]
  let T : (W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V n) →ₗ[ℂ] Cochain W V (n + 2) := alt₂
  let g : W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V n := bracketInput b (insert x f)
  let a : Cochain W V (n + 2) := alt (f.curryLeft.comp (b x))
  change a + (1 / 2 : ℂ) • T (-g) = a - (1 / 2 : ℂ) • T g
  calc
    _ = a + (1 / 2 : ℂ) • (-(T g)) := congrArg (fun y ↦ a + (1 / 2 : ℂ) • y) (T.map_neg g)
    _ = _ := by rw [smul_neg, sub_eq_add_neg]

/-- The action on arguments induced by an endomorphism of the domain. -/
def argumentAction (E : Module.End ℂ W) : (n : ℕ) → Cochain W V n →ₗ[ℂ] Cochain W V n
  | 0 => 0
  | n + 1 => alt.comp (((LinearMap.llcomp ℂ W W (Cochain W V n)).flip E).comp
      AlternatingMap.curryLeftLinearMap)

theorem argumentAction_apply (E : Module.End ℂ W) (f : Cochain W V n) (v : Fin n → W) :
    argumentAction E n f v = ∑ i, f (Function.update v i (E (v i))) := by
  cases n with
  | zero => simp [argumentAction]
  | succ n =>
    change alternatizeUncurryFin (f.curryLeft.comp E) v = _
    rw [alternatizeUncurryFin_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (-1 : ℤ) ^ (i : ℕ) • f (Matrix.vecCons (E (v i)) (i.removeNth v)) = _
    rw [← f.map_insertNth, Fin.insertNth_removeNth]

/-- The induced action on cochains of endomorphisms of the domain and the coefficient space. -/
def cochainAction (E : Module.End ℂ V) (D : Module.End ℂ W) (n : ℕ) :
    Module.End ℂ (Cochain W V n) :=
  E.compAlternatingMapₗ ℂ - argumentAction D n


/-- The infinitesimal action on cochains, with the dual action on their arguments. -/
def lieDerivative (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (x : W) (n : ℕ) : Module.End ℂ (Cochain W V n) :=
  cochainAction (ρ x) (b x) n

theorem cartan_zero (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (x : W) (f : Cochain W V 0) :
    insert x (differential ρ b 0 f) = lieDerivative ρ b x 0 f := by
  change insert x (alt (actionInput ρ f)) =
    ((ρ x).compAlternatingMapₗ ℂ - 0) f
  rw [insert_alt_zero, sub_zero]
  rfl

/-- The algebraic Cartan formula, valid for every skew bilinear bracket. -/
theorem cartan (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (h : ∀ x y, b y x = -b x y) (x : W) (f : Cochain W V (n + 1)) :
    insert x (differential ρ b (n + 1) f) + differential ρ b n (insert x f) =
      lieDerivative ρ b x (n + 1) f := by
  cases n with
  | zero =>
    change insert x (actionDifferential ρ f - bracketDifferential b f) +
      actionDifferential ρ (insert x f) =
      (ρ x).compAlternatingMap f - alt (f.curryLeft.comp (b x))
    rw [map_sub, insert_action, insert_bracket_zero b h]
    abel
  | succ n =>
    change insert x (actionDifferential ρ f - bracketDifferential b f) +
      (actionDifferential ρ (insert x f) - bracketDifferential b (insert x f)) =
      (ρ x).compAlternatingMap f - alt (f.curryLeft.comp (b x))
    rw [map_sub, insert_action, insert_bracket b h]
    abel


private theorem argumentAction_alt (D : Module.End ℂ W) (g : W →ₗ[ℂ] Cochain W V n) :
    argumentAction D (n + 1) (alt g) =
      alt ((argumentAction D n).comp g + g.comp D) := by
  apply AlternatingMap.ext
  intro v
  rw [argumentAction_apply]
  simp only [alternatizeUncurryFinLM_apply, alternatizeUncurryFin_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Function.update_self, Fin.removeNth_update, Fin.removeNth_update_succAbove,
    Function.update_of_ne (Fin.succAbove_ne _ _).symm, argumentAction_apply,
    LinearMap.add_apply, LinearMap.comp_apply, AlternatingMap.add_apply, ← Finset.smul_sum,
    ← smul_add, add_comm]
  rfl

private theorem postcompose_alt (E : Module.End ℂ V) (g : W →ₗ[ℂ] Cochain W V n) :
    E.compAlternatingMap (alt g) = alt ((E.compAlternatingMapₗ ℂ).comp g) := by
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, alternatizeUncurryFinLM_apply,
    alternatizeUncurryFin_apply, map_sum, map_zsmul, LinearMap.comp_apply,
    LinearMap.compAlternatingMapₗ_apply]

private theorem action_alt (E : Module.End ℂ V) (D : Module.End ℂ W)
    (g : W →ₗ[ℂ] Cochain W V n) :
    cochainAction E D (n + 1) (alt g) =
      alt ((cochainAction E D n).comp g - g.comp D) := by
  rw [show cochainAction E D (n + 1) (alt g) =
      E.compAlternatingMap (alt g) - argumentAction D (n + 1) (alt g) from rfl]
  rw [postcompose_alt, argumentAction_alt, ← map_sub]
  congr 1
  apply LinearMap.ext
  intro x
  change E.compAlternatingMap (g x) - (argumentAction D n (g x) + g (D x)) =
    (E.compAlternatingMap (g x) - argumentAction D n (g x)) - g (D x)
  abel

private theorem argumentAction_insert (D : Module.End ℂ W) (x : W) (f : Cochain W V (n + 1)) :
    insert x (argumentAction D (n + 1) f) =
      insert (D x) f + argumentAction D n (insert x f) := by
  apply AlternatingMap.ext
  intro v
  simp only [insert_apply, curryLeft_apply_apply, argumentAction_apply, AlternatingMap.add_apply]
  rw [Fin.sum_univ_succ]
  simp only [Matrix.vecCons, Fin.cons_zero, Fin.cons_succ, Fin.cons_update,
    Fin.update_cons_zero]

private theorem action_insert (E : Module.End ℂ V) (D : Module.End ℂ W) (x : W)
    (f : Cochain W V (n + 1)) :
    cochainAction E D n (insert x f) =
      insert x (cochainAction E D (n + 1) f) + insert (D x) f := by
  change E.compAlternatingMap (insert x f) - argumentAction D n (insert x f) =
    insert x (E.compAlternatingMap f - argumentAction D (n + 1) f) + insert (D x) f
  rw [map_sub, argumentAction_insert]
  change _ = E.compAlternatingMap (insert x f) -
    (insert (D x) f + argumentAction D n (insert x f)) + insert (D x) f
  abel


private theorem argumentAction_postcompose (E : Module.End ℂ V) (D : Module.End ℂ W)
    (f : Cochain W V n) :
    argumentAction D n (E.compAlternatingMap f) = E.compAlternatingMap (argumentAction D n f) := by
  apply AlternatingMap.ext
  intro v
  simp only [argumentAction_apply, LinearMap.compAlternatingMap_apply, map_sum]

private theorem action_actionDifferential (ρ : W →ₗ[ℂ] Module.End ℂ V)
    (E : Module.End ℂ V) (D : Module.End ℂ W)
    (hρ : ∀ y v, E (ρ y v) = ρ (D y) v + ρ y (E v)) (f : Cochain W V n) :
    cochainAction E D (n + 1) (actionDifferential ρ f) =
      actionDifferential ρ (cochainAction E D n f) := by
  change cochainAction E D (n + 1) (alt (actionInput ρ f)) =
    alt (actionInput ρ (cochainAction E D n f))
  rw [action_alt]
  apply congrArg alt
  apply LinearMap.ext
  intro y
  apply AlternatingMap.ext
  intro v
  change E (ρ y (f v)) - argumentAction D n ((ρ y).compAlternatingMap f) v - ρ (D y) (f v) =
    ρ y (E (f v) - argumentAction D n f v)
  rw [argumentAction_postcompose, LinearMap.compAlternatingMap_apply, hρ, map_sub]
  abel

private theorem action_alt₂ (E : Module.End ℂ V) (D : Module.End ℂ W)
    (g : W →ₗ[ℂ] W →ₗ[ℂ] Cochain W V n) :
    cochainAction E D (n + 2) (alt₂ g) =
      alt₂ (g.compr₂ (cochainAction E D n) - g.comp D - g.compl₂ D) := by
  change cochainAction E D (n + 2) (alt (alt.comp g)) = alt (alt.comp _)
  rw [action_alt]
  apply congrArg alt
  apply LinearMap.ext
  intro y
  change cochainAction E D (n + 1) (alt (g y)) - alt (g (D y)) =
    alt ((g.compr₂ (cochainAction E D n) - g.comp D - g.compl₂ D) y)
  rw [action_alt, ← map_sub]
  apply congrArg alt
  apply LinearMap.ext
  intro z
  change cochainAction E D n (g y z) - g y (D z) - g (D y) z =
    cochainAction E D n (g y z) - g (D y) z - g y (D z)
  abel

private theorem action_bracketDifferential (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
    (E : Module.End ℂ V) (D : Module.End ℂ W)
    (hb : ∀ y z, D (b y z) = b (D y) z + b y (D z)) (f : Cochain W V (n + 1)) :
    cochainAction E D (n + 2) (bracketDifferential b f) =
      bracketDifferential b (cochainAction E D (n + 1) f) := by
  change cochainAction E D (n + 2) ((1 / 2 : ℂ) • alt₂ (bracketInput b f)) =
    (1 / 2 : ℂ) • alt₂ (bracketInput b (cochainAction E D (n + 1) f))
  rw [map_smul, action_alt₂]
  apply congrArg (fun g ↦ (1 / 2 : ℂ) • alt₂ g)
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  change cochainAction E D n (insert (b y z) f) - insert (b (D y) z) f - insert (b y (D z)) f =
    insert (b y z) (cochainAction E D (n + 1) f)
  rw [action_insert, hb, show insert (b (D y) z + b y (D z)) f =
    insert (b (D y) z) f + insert (b y (D z)) f from map_add f.curryLeft _ _]
  abel

/-- The differential commutes with compatible infinitesimal actions. -/
theorem action_differential (ρ : W →ₗ[ℂ] Module.End ℂ V)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (E : Module.End ℂ V) (D : Module.End ℂ W)
    (hρ : ∀ y v, E (ρ y v) = ρ (D y) v + ρ y (E v))
    (hb : ∀ y z, D (b y z) = b (D y) z + b y (D z)) (f : Cochain W V n) :
    cochainAction E D (n + 1) (differential ρ b n f) =
      differential ρ b n (cochainAction E D n f) := by
  cases n with
  | zero => exact action_actionDifferential ρ E D hρ f
  | succ n =>
    change cochainAction E D (n + 2) (actionDifferential ρ f - bracketDifferential b f) =
      actionDifferential ρ (cochainAction E D (n + 1) f) -
        bracketDifferential b (cochainAction E D (n + 1) f)
    rw [map_sub, action_actionDifferential ρ E D hρ, action_bracketDifferential b E D hb]


end ClassicalFPP.LieCochain

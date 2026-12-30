import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Transfer between the two edges of an augmented double complex -/

noncomputable section
open CategoryTheory
namespace Upq.Aq

/-- Rows and columns are exact away from the two edges. -/
structure Grid where
  V : ℕ → ℕ → ModuleCat.{0} ℂ
  r : ∀ {i j}, V i j →ₗ[ℂ] V (i+1) j
  u : ∀ {i j}, V i j →ₗ[ℂ] V i (j+1)
  rr : ∀ {i j} (x : V i j), r (r x) = 0
  uu : ∀ {i j} (x : V i j), u (u x) = 0
  ru : ∀ {i j} (x : V i j), r (u x) = u (r x)
  ri : ∀ {j}, Function.Injective (r (i := 0) (j := j+1))
  ui : ∀ {i}, Function.Injective (u (i := i+1) (j := 0))
  re : ∀ {i j} (x : V (i+1) (j+1)), r x = 0 → ∃ v, r v = x
  ue : ∀ {i j} (x : V (i+1) (j+1)), u x = 0 → ∃ v, u v = x

namespace Grid

section
variable (G : Grid) {i j n : ℕ}

def Closed (x : G.V i j) := G.r x = 0 ∧ G.u x = 0

def Boundary (x : G.V (i+1) (j+1)) := ∃ v, G.r (G.u v) = x

theorem shift (v : G.V (i+1) (j+1)) :
    G.Boundary (G.r v) ↔ G.Boundary (G.u v) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha⟩ := G.re (v - G.u w) (by rw [map_sub,hw,sub_self])
    exact ⟨a,by rw [G.ru,ha,map_sub,G.uu,sub_zero]⟩
  rintro ⟨w,hw⟩
  rw [G.ru] at hw
  obtain ⟨a,ha⟩ := G.ue (v - G.r w) (by rw [map_sub,hw,sub_self])
  exact ⟨a,by rw [ha,map_sub,G.rr,sub_zero]⟩

/-- A sequence of successive lifts across the two differentials. -/
inductive Path : (i j n : ℕ) → G.V (i+1) (j+1) → G.V 1 (n+1) → Prop
  | refl (j : ℕ) (v : G.V 1 (j+1)) : Path 0 j j v v
  | step {i j n : ℕ} (v : G.V (i+1) (j+1)) {w : G.V 1 (n+1)}
      (h : Path i (j+1) n (G.u v) w) : Path (i+1) j n (G.r v) w

variable {G} {x x' : G.V (i+1) (j+1)} {y y' : G.V 1 (n+1)}

theorem Path.boundary (h : G.Path i j n x y) : G.Boundary x ↔ G.Boundary y := by
  induction h with
  | refl => rfl
  | step v _ ih => exact (G.shift v).trans ih

theorem Path.add (h : G.Path i j n x y) (k : G.Path i j n x' y') :
    G.Path i j n (x+x') (y+y') := by
  induction h with
  | refl =>
    cases k
    exact .refl _ _
  | step v _ ih =>
    cases k with
    | step w hw =>
      rw [← map_add]
      exact .step _ (by rw [map_add]; exact ih hw)

theorem Path.smul (h : G.Path i j n x y) (c : ℂ) :
    G.Path i j n (c • x) (c • y) := by
  induction h with
  | refl => exact .refl _ _
  | step v _ ih =>
    rw [← map_smul]
    exact .step _ (by rw [map_smul]; exact ih)
end

section
variable {G : Grid} {i j n : ℕ}

section
/-! ## Existence of the comparison in both directions -/

theorem path_from (x : G.V (i+1) (j+1)) (hx : G.Closed x) (e : i+j = n) :
    ∃ y, G.Path i j n x y ∧ G.Closed y := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at e
    subst n
    exact ⟨x,.refl _ _,hx⟩
  | succ i ih =>
    obtain ⟨v,rfl⟩ := G.re x hx.1
    have hv : G.Closed (G.u v) := ⟨(G.ru v).trans hx.2,G.uu v⟩
    obtain ⟨y,h,hy⟩ := ih _ hv (by omega)
    exact ⟨y,.step v h,hy⟩

theorem path_to (y : G.V 1 (n+1)) (hy : G.Closed y) (e : i+j = n) :
    ∃ x, G.Path i j n x y ∧ G.Closed x := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at e
    subst n
    exact ⟨y,.refl _ _,hy⟩
  | succ i ih =>
    obtain ⟨x,h,hx⟩ := ih (j := j+1) (by omega)
    obtain ⟨v,rfl⟩ := G.ue x hx.2
    exact ⟨_,.step v h,G.rr v,(G.ru v).symm.trans hx.1⟩

def Edge (x : G.V (n+1) 0) (y : G.V 0 (n+1)) :=
  G.r x = 0 ∧ G.u y = 0 ∧ G.Path n 0 n (G.u x) (G.r y)

variable {x x' : G.V (n+1) 0} {y y' : G.V 0 (n+1)}

theorem edge_from (hx : G.r x = 0) : ∃ y, G.Edge x y := by
  obtain ⟨a,ha,hc⟩ := path_from (G.u x) ⟨by rw [G.ru,hx,map_zero],G.uu _⟩ rfl
  obtain ⟨v,rfl⟩ := G.re a hc.1
  exact ⟨v,hx,G.ri (by rw [G.ru,hc.2,map_zero]),ha⟩

theorem edge_to (hy : G.u y = 0) : ∃ x, G.Edge x y := by
  obtain ⟨a,ha,hc⟩ := path_to (G.r y) ⟨G.rr _,by rw [← G.ru,hy,map_zero]⟩ (Nat.add_zero n)
  obtain ⟨v,rfl⟩ := G.ue a hc.2
  exact ⟨v,G.ui (by rw [← G.ru,hc.1,map_zero]),hy,ha⟩

theorem Edge.boundary (h : G.Edge x y) : (∃ f, G.r f = x) ↔ (∃ f, G.u f = y) := by
  have ht := h.2.2.boundary
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨w,hw⟩ := ht.mp ⟨f,G.ru f⟩
    exact ⟨w,G.ri hw⟩
  rintro ⟨f,rfl⟩
  obtain ⟨w,hw⟩ := ht.mpr ⟨f,rfl⟩
  exact ⟨w,G.ui (by rw [← G.ru,hw])⟩

theorem Edge.add (h : G.Edge x y) (k : G.Edge x' y') : G.Edge (x+x') (y+y') :=
  ⟨by rw [map_add,h.1,k.1,add_zero],by rw [map_add,h.2.1,k.2.1,add_zero],
    by rw [map_add,map_add]; exact h.2.2.add k.2.2⟩

theorem Edge.smul (h : G.Edge x y) (c : ℂ) : G.Edge (c • x) (c • y) :=
  ⟨by rw [map_smul,h.1,smul_zero],by rw [map_smul,h.2.1,smul_zero],
    by rw [map_smul,map_smul]; exact h.2.2.smul c⟩
end

section
/-! ## Transgression of a cohomology quotient -/

variable {W : Type} [AddCommGroup W] [Module ℂ W]


structure Result (G : Grid) (n : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] where
  q : G.V 0 (n+1) →ₗ[ℂ] W
  onto : ∀ w, ∃ y, G.u y = 0 ∧ q y = w
  exact : ∀ y : G.V 0 (n+1), G.u y = 0 → (q y = 0 ↔ ∃ t, G.u t = y)

namespace Result
variable (A : Result G n W) {x : G.V (n+1) 0} {y y' : G.V 0 (n+1)}

theorem unique (h : G.Edge x y) (k : G.Edge x y') : A.q y = A.q y' := by
  have hh : G.Edge 0 (y-y') := by
    simpa only [neg_one_smul,← sub_eq_add_neg,sub_self] using h.add (k.smul (-1))
  rw [← sub_eq_zero,← map_sub]
  exact (A.exact _ hh.2.1).mpr (hh.boundary.mp ⟨0,map_zero _⟩)

abbrev cycles (G : Grid) (n : ℕ) := LinearMap.ker (G.r (i := n+1) (j := 0))

def choose (x : cycles G n) : G.V 0 (n+1) :=
  (edge_from (G := G) (x := x.val) x.property).choose

theorem chosen (x : cycles G n) : G.Edge x.val (choose x) :=
  (edge_from (G := G) (x := x.val) x.property).choose_spec

def quotient : cycles G n →ₗ[ℂ] W where
  toFun x := A.q (choose x)
  map_add' x y := (A.unique (chosen (x+y)) ((chosen x).add (chosen y))).trans (map_add _ _ _)
  map_smul' c x := (A.unique (chosen (c • x)) ((chosen x).smul c)).trans (map_smul _ _ _)

def π : G.V (n+1) 0 →ₗ[ℂ] W := A.quotient.exists_extend.choose

theorem compare (h : G.Edge x y) : A.π x = A.q y :=
  (LinearMap.congr_fun A.quotient.exists_extend.choose_spec ⟨x,h.1⟩).trans
    (A.unique (chosen ⟨x,h.1⟩) h)

theorem surj (w : W) : ∃ x, G.r x = 0 ∧ A.π x = w := by
  obtain ⟨y,hy,rfl⟩ := A.onto w
  obtain ⟨v,hv⟩ := edge_to hy
  exact ⟨v,hv.1,A.compare hv⟩

theorem kernel (hx : G.r x = 0) : A.π x = 0 ↔ ∃ f, G.r f = x := by
  obtain ⟨y,h⟩ := edge_from hx
  rw [A.compare h,A.exact _ h.2.1,h.boundary]

end Result

structure Operator (G : Grid) where
  f : ∀ {i j}, Module.End ℂ (G.V i j)
  r : ∀ {i j} (x : G.V i j), f (G.r x) = G.r (f x)
  u : ∀ {i j} (x : G.V i j), f (G.u x) = G.u (f x)

namespace Operator
variable (T : Operator G)

theorem path {x : G.V (i+1) (j+1)} {y : G.V 1 (n+1)}
    (h : G.Path i j n x y) : G.Path i j n (T.f x) (T.f y) := by
  induction h with
  | refl => exact .refl _ _
  | step v _ ih =>
    rw [T.r]
    exact .step _ (by rw [← T.u]; exact ih)

theorem edge {x : G.V (n+1) 0} {y : G.V 0 (n+1)} (h : G.Edge x y) :
    G.Edge (T.f x) (T.f y) :=
  ⟨by rw [← T.r,h.1,map_zero],by rw [← T.u,h.2.1,map_zero],
    by rw [← T.u,← T.r]; exact T.path h.2.2⟩

theorem natural (A : Result G n W) (L : W → W)
    (h : ∀ y : G.V 0 (n+1), G.u y = 0 → A.q (T.f y) = L (A.q y))
    (x : G.V (n+1) 0) (hx : G.r x = 0) : A.π (T.f x) = L (A.π x) := by
  obtain ⟨y,hy⟩ := edge_from hx
  rw [A.compare (T.edge hy),h y hy.2.1,A.compare hy]

end Operator
end
end

end Grid

end Upq.Aq

end

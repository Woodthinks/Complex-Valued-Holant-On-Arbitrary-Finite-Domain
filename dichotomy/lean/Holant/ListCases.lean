import Holant.ListSum

/-! Projections and case analysis on records of a listed type. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open Encoding
variable {X : Type} {enc : X → Word} {U V : X → Type}
  {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)} {t : ∀ x, U x ⊕ V x}

theorem inl {v : ∀ x, U x} (h : Read enc a v) (b : ∀ x, Book (V x)) :
    Read enc (fun x => union (a x) (b x)) (fun x => Sum.inl (v x)) :=
  (Builds.const _ [false]).append h.build

theorem inr {v : ∀ x, V x} (a : ∀ x, Book (U x)) (h : Read enc b v) :
    Read enc (fun x => union (a x) (b x)) (fun x => Sum.inr (v x)) :=
  (Builds.const _ [true]).append h.build

theorem elim (h : Read enc (fun x => union (a x) (b x)) t) {out : X → Word}
    (hl : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) v →
      (∀ y, t (r y) = Sum.inl (v y)) → Computes code (fun y => out (r y)))
    (hr : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, V (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => b (r y)) v →
      (∀ y, t (r y) = Sum.inr (v y)) → Computes code (fun y => out (r y))) :
    Computes enc out := by
  let p := fun x => ∃ i, t x = Sum.inl i
  have k : Tests enc p := (h.build.head.map (· = some false)).iff fun x => by
    unfold p
    cases t x <;> simp [union]
  apply Builds.cases p k
  · let v := fun y : {x // p x} => Classical.choose y.property
    have e (y : {x // p x}) : t y.val = Sum.inl (v y) := Classical.choose_spec y.property
    apply hl Subtype.val v (Builds.identity _) _ e
    apply ((h.build.drop (.const _ 1)).pullback (fun y => Subtype.val y)).congr
    intro y
    rw [e]; rfl
  have he (y : {x // ¬ p x}) : ∃ i, t y.val = Sum.inr i := by
    cases hy : t y.val with
    | inl i => exact (y.property ⟨i,hy⟩).elim
    | inr i => exact ⟨i,rfl⟩
  choose v e using he
  apply hr Subtype.val v (Builds.identity _) _ e
  apply ((h.build.drop (.const _ 1)).pullback (fun y => Subtype.val y)).congr
  intro y
  rw [e]; rfl

variable {P : ∀ x, U x → Type} {l : ∀ x i, Book (P x i)}
  {z : ∀ x, Σ i, P x i}

theorem first (h : Read enc (fun x => sigma (a x) (l x)) z) :
    Read enc a (fun x => (z x).1) := h.build.fst

theorem second (h : Read enc (fun x => sigma (a x) (l x)) z) :
    Read enc (fun x => l x (z x).1) (fun x => (z x).2) := h.build.snd

theorem bind {i : ∀ x, U x} {j : ∀ x, P x (i x)} (h : Read enc a i)
    (k : Read enc (fun x => l x (i x)) j) :
    Read enc (fun x => sigma (a x) (l x)) (fun x => ⟨i x,j x⟩) := h.build.field k.build

theorem pair {z : ∀ x, U x × V x} (h : Read enc a (fun x => (z x).1))
    (g : Read enc b (fun x => (z x).2)) :
    Read enc (fun x => (a x).prod (b x)) z := h.build.field g.build

theorem left {z : ∀ x, U x × V x} (h : Read enc (fun x => (a x).prod (b x)) z) :
    Read enc a (fun x => (z x).1) := h.build.fst

theorem right {z : ∀ x, U x × V x} (h : Read enc (fun x => (a x).prod (b x)) z) :
    Read enc b (fun x => (z x).2) := h.build.snd

end Holant.Oracle.Book

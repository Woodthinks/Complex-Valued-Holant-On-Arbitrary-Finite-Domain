import Framework.ContextReplacement

/-! Many simultaneous occurrences in the same boundary context. The empty edge set is the unit on an empty boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed
open Spaces

variable {D B C I : Type} [Fintype D] [DecidableEq D]
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] {F : Alphabet D}
variable {f g : Table D B}

def joint {A : Type} (p : Table D A) (q : Table D C) : Table D (A ⊕ C) :=
  fun x => p (x ∘ Sum.inl)*q (x ∘ Sum.inr)

omit [Fintype B] [DecidableEq B] in
theorem Context.jointly {A : Type} [Fintype A] [DecidableEq A]
    {p q : Table D A} {x y : Table D C} (h : Context F f g p q)
    (s : Context F f g x y) : Context F f g (joint p x) (joint q y) := by
  let e (L : Type) := (Equiv.emptySum Empty L).symm
  have k := Context.join (Context.change (e A) h) (Context.change (e C) s)
  unfold pair at k
  unfold joint
  simpa only [Fintype.sum_unique,e,Equiv.emptySum_symm_apply,Function.comp_def,
    Sum.elim_inr] using k

def repeatOn (I : Type) [Fintype I] (x : Table D B) : Table D (I × B) :=
  fun y => ∏ i, x (fun b => y (i,b))

def optionPort (I B : Type) : B ⊕ (I × B) ≃ Option I × B where
  toFun := Sum.elim (fun b => (none,b)) (fun p => (some p.1,p.2))
  invFun p := match p.1 with
    | none => .inl p.2
    | some i => .inr (i,p.2)
  left_inv := by rintro (b|⟨i,b⟩) <;> rfl
  right_inv := by rintro ⟨_|i,b⟩ <;> rfl

omit [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] in
theorem step [Fintype I] (x : Table D B) :
    (fun y => joint x (repeatOn I x) (y ∘ optionPort I B))=repeatOn (Option I) x := by
  funext y
  unfold repeatOn
  rw [Fintype.prod_option];rfl

end Holant.Framework.Observed

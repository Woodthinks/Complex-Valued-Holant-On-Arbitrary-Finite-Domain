import Holant.ClassicalGates

/-!
# A single pass through the equality stages

Each intermediate oracle is rebuilt from its sample by width descent.
Feedback carries the index of the failed stage and the original failed
row. A successful stage uses its direct membership test for all later
queries, independent of calls made by lower-width training.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε : Type} {D : ι → Type} {S : Set (Row D)} {m : Malcev D}
  {Q : Oracle ε D} {B : ε → Prop} {gs : List (Gate D)}
  {lower : Solver} {d : ℕ}

abbrev Message (ε : Type) (D : ι → Type) := ε ⊕ (ℕ × Row D)
abbrev Samples (D : ι → Type) := ℕ → List (Row D)

def stage (S : Set (Row D)) (gs : List (Gate D)) (k : ℕ) :=
  joined S (gs.take k)

theorem stage_zero (S : Set (Row D)) (gs : List (Gate D)) : stage S gs 0 = S := by
  ext
  simp [stage,joined]

theorem stage_stable (hs : Stable m S) (hg : ∀ g ∈ gs, Gate.Good m g)
    (k : ℕ) : Stable m (stage S gs k) := by
  rintro _ _ _ ⟨hx,hx'⟩ ⟨hy,hy'⟩ ⟨hz,hz'⟩
  exact ⟨hs hx hy hz,fun g h => (hg g (List.mem_of_mem_take h)).stable
    (hx' _ h) (hy' _ h) (hz' _ h)⟩

theorem stage_next (S : Set (Row D)) (gs : List (Gate D)) {k : ℕ} (hk : k < gs.length) :
    stage S gs (k+1) = (gs[k]).applyTo (stage S gs k) := by
  ext
  simp only [stage,joined,Gate.applyTo,Set.mem_ofPred_eq,List.take_succ_eq_append_getElem hk,
    List.mem_append,List.mem_singleton]
  simp [or_imp,forall_and,and_assoc]

def Tracked (S : Set (Row D)) (gs : List (Gate D)) (X : Samples D) :=
  ∀ k < gs.length, ∀ x ∈ X k, x ∈ stage S gs (k+1)

def Feedback (B : ε → Prop) (S : Set (Row D)) (gs : List (Gate D)) (X : Samples D) :
    Message ε D → Prop
  | .inl e => B e
  | .inr (k,x) => k < gs.length ∧ Failed (stage S gs (k+1)) (X k) x

def initial (Q : Oracle ε D) : Oracle (Message ε D) D where
  test := Q.test
  ask p := (Q.ask p).mapError Sum.inl

theorem initial_correct (h : Correct B S Q) (gs : List (Gate D)) (X : Samples D) :
    Correct (Feedback B S gs X) (stage S gs 0) (initial Q) := by
  rw [stage_zero]
  refine ⟨h.test,fun p => ?_⟩
  have hh := h.ask p
  dsimp only [initial]
  cases he : Q.ask p <;> rw [he] at hh <;> exact hh

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (L : Catalog D)

def pipeline (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (gs : List (Gate D))
    (X : Samples D) : ℕ → Except (Message ε D) (Oracle (Message ε D) D)
  | 0 => .ok (initial Q)
  | k+1 =>
    (pipeline lower L Q gs X k).bind fun prev =>
      if hk : k < gs.length then
        let temp := (gs[k]).attach prev
        (train lower L temp (X k)).bind fun c =>
          .ok (accelerated L temp.test (fun x => Sum.inr (k,x)) c)
      else .ok prev

variable {X : Samples D}

theorem pipeline_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (hg : ∀ g ∈ gs, Gate.Good m g)
    (hx : Tracked S gs X) {k : ℕ} (hk : k ≤ gs.length) :
    Holds (Feedback B S gs X) (Correct (Feedback B S gs X) (stage S gs k))
      (pipeline lower L Q gs X k) := by
  induction k with
  | zero => exact initial_correct h gs X
  | succ k ih =>
    rw [pipeline]
    apply (ih (Nat.le_of_succ_le hk)).bind
    intro prev hp
    have hlt : k < gs.length := hk
    rw [dite_eq_left hlt]
    have ht : Correct (Feedback B S gs X) (stage S gs (k+1)) ((gs[k]).attach prev) := by
      rw [stage_next _ _ hlt]
      exact (hg _ (List.getElem_mem _)).attach hp
    have hst := stage_stable hs hg (k+1)
    have hw : Narrow (stage S gs (k+1)) (d+2) := hn.subset (fun _ he => he.1)
    apply (train_correct hl ht hst hw L (hx k hlt)).bind
    intro c hc
    exact accelerated_correct hc.1 ht.test hst (fun x he => ⟨hlt,he⟩)

def attempt (lower : Solver) (L : Catalog D) (Q : Oracle ε D) (gs : List (Gate D))
    (X : Samples D) (p : Pins D) : Except (Message ε D) (Option (Row D)) :=
  (pipeline lower L Q gs X gs.length).bind fun q => q.ask p

theorem attempt_correct (hl : Solves (d+1) lower) (h : Correct B S Q)
    (hs : Stable m S) (hn : Narrow S (d+2)) (hg : ∀ g ∈ gs, Gate.Good m g)
    (hx : Tracked S gs X) (p : Pins D) :
    Holds (Feedback B S gs X) (Seed (restrictTo (joined S gs) p))
      (attempt lower L Q gs X p) := by
  apply (pipeline_correct L hl h hs hn hg hx le_rfl).bind
  intro q hq
  simpa only [stage,List.take_length] using hq.ask p

end Learning

end Holant.ClassicalSum


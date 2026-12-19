import Holant.ScalarNetwork
import Holant.ScalarSheets

/-! A common cover of any finite family of schedules. We keep all
starting sheets of each lift. At every fixed vertex of the common
cover these starts enumerate the required histogram exactly. This
avoids any connectivity assumption on the support graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {V E : Type} {L : E → Type} {A : V → Type}
    [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]
variable {B Ω Ω' T : Type} [Fintype B]
namespace Network
variable (P : Network L A) {n : T → Cell A → ℕ}

structure Cover (n : T → Cell A → ℕ) (B Ω : Type) [Fintype B] where
  edge : E → Equiv.Perm Ω
  word : T → B → Ω → ∀ v, A v
  counts : ∀ t q v, Reads (fun a => n t ⟨v,a⟩) (fun b => word t b q v)
  paired : ∀ t b q e,
    P.label e true (word t b (edge e q) (P.site e true)) =
      P.label e false (word t b q (P.site e false))

abbrev Sheets (T B : Type) := T → Equiv.Perm B

omit [Fintype V] [Fintype E] [∀ e,Fintype (L e)] in
theorem regular {d : ℕ} (h : ∀ t, P.Schedule d (n t)) :
    Nonempty (P.Cover n (Fin d) (Sheets T (Fin d))) := by
  choose f hf using fun t v => read_list (fun a => n t ⟨v,a⟩) ((h t).2.1 v)
  let l := fun (e : E) t b (i : Fin d) => P.label e b (f t (P.site e b) i)
  have hl (e : E) (t : T) (b : Bool) (j : L e) :
      Fintype.card {i // l e t b i = j} = P.mass (n t) e b j :=
    (hf t _).count (P.label e b) j
  choose σ hσ using fun e t => match_sheets (l e t false) (l e t true)
    (fun j => by rw [hl,hl,(h t).2.2 e j])
  refine ⟨⟨fun e => Equiv.mulLeft (σ e),fun t b q v => f t v (q t b),
    fun t q v => ?_,fun t b q e => hσ e t (q t b)⟩⟩
  intro x
  have g := Equiv.sum_comp (q t) (fun i => if f t v i = x then 1 else (0 : ℕ))
  simp only [sum_boole,Nat.cast_id] at g
  have a := hf t v x
  rw [Fintype.card_subtype] at a ⊢
  exact g.trans a

namespace Cover
variable {P} (F : P.Cover n B Ω)

def lift (π : Ω' → Ω) (s : E → Equiv.Perm Ω') (h : ∀ e q, π (s e q) = F.edge e (π q)) :
    P.Cover n B Ω' where
  edge := s
  word t b q := F.word t b (π q)
  counts t q := F.counts t (π q)
  paired t b q e := by rw [h]; exact F.paired t b _ e

def labels (t : T) (b : B) (x : Ω × E) :=
  P.label x.2 false (F.word t b x.1 (P.site x.2 false))

omit [Fintype V] [Fintype E] [∀ v,Fintype (A v)] [∀ e,Fintype (L e)] in
theorem full [Nonempty T] (hn : ∀ t x, 0 < n t x)
    (h : ∀ e, Function.Surjective (P.label e false))
    (q : Ω) (e : E) (j : L e) : ∃ t b, F.labels t b (q,e) = j := by
  obtain ⟨a,rfl⟩ := h e j
  obtain ⟨t⟩ := ‹Nonempty T›
  have ha := F.counts t q (P.site e false) a
  obtain ⟨b,hb⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_eq (hn t ⟨_,a⟩) ha.symm)
  refine ⟨t,b,?_⟩
  exact congrArg (P.label e false) hb

end Cover
end Network
end Holant.PhaseFlow
